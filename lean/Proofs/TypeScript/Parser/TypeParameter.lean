import Proofs.TypeScript.Parser.Identifier
import Proofs.TypeScript.Parser.TypeParameterEval
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript Spec.TypeScript.Initial

def NodePost (src : Source) (s : Parser) (r : core.result.Result Parsed error.ParseError)
    (out : Parser) (answer : Reply Node) : Prop :=
  out.mode = s.mode ∧ out.log.Valid ∧ s.arena.nodes.val <+: out.arena.nodes.val ∧
  s.log.tokens <+: out.log.tokens ∧
  match r with
  | .Err .Miss => out.log.tokens = s.log.tokens ∧ answer = .fail .miss
  | .Err (.Lexical e) => answer = .fail (.lexical (specLexError e))
  | .Err .Exhausted => answer = .fail .exhausted
  | .Err .TooLarge => U32.max < out.arena.nodes.val.length ∨ out.log.live.val = Usize.max
  | .Ok p => ∃ v tr, answer = .hit v p.span.stop.val tr ∧ v.span = specSpan p.span ∧
      Means src out.arena p.id v ∧
      out.log.tokens.map specToken = s.log.tokens.map specToken ++ tr.tokens

namespace types

private theorem after_name {src : Source} {s t : Parser} {p : Parsed} {answer : Reply Node}
    (pos : Nat) (h32 : U32.max < Usize.max)
    (h : Parser.IdentPost src s (.Ok p) t answer) :
    t.node p.span (.TypeParameter p.id) ⦃ r out =>
      NodePost src s r out (parameterReply pos answer) ⦄ := by
  obtain ⟨hm, hv, x, ht, hs, rfl, _, hn, hx⟩ := h
  have hp : s.arena.nodes.val <+: t.arena.nodes.val := by rw [hn]; exact List.prefix_append ..
  have hl : s.log.tokens <+: t.log.tokens := by rw [ht]; exact List.prefix_append ..
  apply WP.spec_mono (Parser.parser_node_spec _ _ _ h32)
  rintro ⟨r, out⟩ (⟨rfl, rfl, hb⟩ | ⟨id, rfl, hi, _, hm', ht', hn'⟩)
  · exact ⟨hm, hv, hp, hl, Or.inl hb⟩
  · refine ⟨hm'.trans hm, ht' ▸ hv, ?_, ht' ▸ hl, ?_⟩
    · rw [hn']
      exact hp.trans (List.prefix_append ..)
    · let leaf := Node.mk (specSpan p.span) .identifier
      refine ⟨.mk (specSpan p.span) (.typeParameter leaf),
        ⟨[specToken x], [⟨.type_parameter, "plain", pos, p.span.stop.val⟩]⟩,
        ?_, rfl, ?_, by simp [ht', ht]⟩
      · simp [Parser.identifier, parameterReply, specToken, hs, Node.span, leaf, specSpan]
      · obtain ⟨_, _, hd⟩ := hx.lookup
        have hb : p.span.start.val ≤ p.span.stop.val ∧ p.span.stop.val ≤ src.length :=
          (decodeNode_span hd).2
        unfold Means at hx ⊢
        rw [hn', resolve_push src _ hi]
        simp [decodeNode, hb, decodeKind, hx, leaf]

private theorem name_failure {src : Source} {s t : Parser} {e : error.ParseError}
    {answer : Reply Node} (pos : Nat) (h : Parser.IdentPost src s (.Err e) t answer) :
    NodePost src s (.Err e) t (parameterReply pos answer) := by
  obtain ⟨hm, hv, hr⟩ := h
  cases e with
  | Miss =>
    obtain ⟨rfl, rfl⟩ := hr
    simp [NodePost, hv, parameterReply]
  | Lexical e =>
    obtain ⟨rfl, rfl⟩ := hr
    simp [NodePost, hv, parameterReply]
  | Exhausted => exact False.elim hr
  | TooLarge =>
    rcases hr with ⟨rfl, hl, _⟩ | ⟨ha, hl, x, ht, _⟩
    · exact ⟨rfl, hv, by simp, by simp, Or.inr hl⟩
    · exact ⟨hm, hv, by rw [ha], by rw [ht]; exact List.prefix_append ..,
        Or.inl (by rw [ha]; exact hl)⟩

theorem parse_type_parameter_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_type_parameter src s pos depth ⦃ r out => NodePost (specSource src) s r out
      (run grammar (specSource src) depth.val .type_parameter ⟨specMode s.mode⟩ pos.val) ⦄ := by
  unfold parse_type_parameter
  split
  next hz =>
    subst depth
    simp [NodePost, run, h]
  next hz =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show depth.val ≠ 0 by scalar_tac)
    rw [hd, run_type_parameter]
    step with Parser.parser_ident_spec s src pos h h32 .type_parameter
      (run grammar (specSource src) d) as ⟨r, t, hp⟩
    cases r with
    | Ok p =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      exact after_name pos.val h32 hp
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact name_failure pos.val hp

end types

end seedbed_typescript.parser
