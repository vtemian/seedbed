import Proofs.TypeScript.Parser.State
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.Parser

open Spec.TypeScript Spec.TypeScript.Initial

def identifier (t : Token) : Reply Node :=
  .hit (.mk t.span .identifier) t.span.stop { tokens := [t] }

def IdentPost (src : Source) (s : Parser) (r : core.result.Result Parsed error.ParseError)
    (out : Parser) (answer : Reply Node) : Prop :=
  out.mode = s.mode ∧ out.log.Valid ∧
  match r with
  | .Err .Miss => out = s ∧ answer = .fail .miss
  | .Err (.SyntaxError _) => False
  | .Err .Exhausted => False
  | .Err (.Lexical e) => out = s ∧ answer = .fail (.lexical (specLexError e))
  | .Err .TooLarge =>
    (out = s ∧ s.log.live.val = Usize.max ∧ ∃ t, answer = identifier t) ∨
    (out.arena = s.arena ∧ U32.max < s.arena.nodes.val.length ∧
      ∃ x, out.log.tokens = s.log.tokens ++ [x] ∧ answer = identifier (specToken x))
  | .Ok p => ∃ x, out.log.tokens = s.log.tokens ++ [x] ∧ x.span = p.span ∧
      answer = identifier (specToken x) ∧ p.id.val = s.arena.nodes.val.length ∧
      out.arena.nodes.val = s.arena.nodes.val ++ [⟨p.span, .Identifier⟩] ∧
      Means src out.arena p.id (.mk (specSpan p.span) .identifier)

private theorem ident_hit {s : Parser} {src : Source} {t : trace.Trace} {x : token.Token}
    {call : Call Value} {owner : Rule} {ctx : Context} {pos : Nat} {kind : TokenKind}
    (h32 : U32.max < Usize.max) (hv : t.Valid) (ht : t.tokens = s.log.tokens ++ [x])
    (ha : eval src call ctx pos (.tok (owner := owner) .normal kind) =
      .hit (specToken x) x.span.stop.val { tokens := [specToken x] }) :
    node { s with log := t } x.span .Identifier ⦃ r out =>
      IdentPost src s r out (identifier (specToken x)) ⦄ := by
  have hb : x.span.start.val ≤ x.span.stop.val ∧ x.span.stop.val ≤ src.length := by
    rw [eval] at ha
    split at ha
    · contradiction
    next item hs =>
      split at ha
      next hk =>
        have hvalid := (scan_valid hs).1
        have hl : item.span.start < item.span.stop := by simpa [hk.2] using hvalid.2.2
        have hh := hvalid.1.bounds.2
        cases ha
        exact ⟨hl.le, hh⟩
      · contradiction
  apply WP.spec_mono (parser_node_spec _ _ _ h32)
  rintro ⟨r, out⟩ (⟨rfl, rfl, hl⟩ | ⟨id, rfl, hi, _, hm, ht', hn⟩)
  · exact ⟨rfl, hv, Or.inr ⟨rfl, hl, x, ht, rfl⟩⟩
  · refine ⟨hm, ht' ▸ hv, x, by rw [ht']; exact ht, rfl, rfl, hi, hn, ?_⟩
    rw [Means, hn, resolve_push src _ hi]
    simp [decodeNode, hb, decodeKind]

theorem parser_ident_spec (s : Parser) (src : Slice U8) (pos : Usize) (h : s.log.Valid)
    (h32 : U32.max < Usize.max) (owner : Rule) (call : Call Value) :
    ident s src pos ⦃ r out => IdentPost (specSource src) s r out
      (eval (specSource src) call ⟨specMode s.mode⟩ pos.val (Initial.ident (r := owner))) ⦄ := by
  unfold ident
  rw [Initial.ident, eval, eval, tok, tok]
  step with terminal_spec src s.log pos s.mode ⟨.Normal, .Identifier⟩ h owner call as ⟨r, t, hp⟩
  obtain ⟨hv, hr⟩ := hp
  simp only [specGoal, specTokenKind] at hr
  cases r with
  | Ok span =>
    obtain ⟨x, rfl, ht, ha⟩ := hr
    simp [ha, core.result.Result.Insts.CoreOpsTry.branch]
    exact ident_hit h32 hv ht ha
  | Err e =>
    cases e with
    | SyntaxError _ | Exhausted => exact False.elim hr
    | Lexical e =>
      obtain ⟨rfl, he⟩ := hr
      simp [he, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, IdentPost, h]
    | TooLarge =>
      obtain ⟨rfl, hl, x, he⟩ := hr
      simp [he, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, IdentPost, h, hl,
        identifier]
    | Miss =>
      obtain ⟨rfl, he⟩ := hr
      simp [he]
      step with terminal_spec src s.log pos s.mode ⟨.Normal, .KwNumber⟩ h owner call as ⟨pair, hp⟩
      obtain ⟨r, u⟩ := pair
      obtain ⟨hu, hr⟩ := hp
      simp only [specGoal, specTokenKind] at hr
      cases r with
      | Ok span =>
        obtain ⟨x, rfl, ht, ha⟩ := hr
        simp [ha, core.result.Result.Insts.CoreOpsTry.branch]
        exact ident_hit h32 hu ht ha
      | Err e =>
        cases e with
        | SyntaxError _ | Exhausted => exact False.elim hr
        | Miss =>
          obtain ⟨rfl, he⟩ := hr
          simp [he, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, IdentPost, h]
        | Lexical e =>
          obtain ⟨rfl, he⟩ := hr
          simp [he, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, IdentPost, h]
        | TooLarge =>
          obtain ⟨rfl, hl, x, he⟩ := hr
          simp [he, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, IdentPost, h,
            hl, identifier]

end seedbed_typescript.parser.Parser
