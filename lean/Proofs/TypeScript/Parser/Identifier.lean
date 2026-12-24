import Proofs.TypeScript.Parser.NameRole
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
    (h32 : U32.max < Usize.max) (hv : t.Valid) (ht : t.tokens = s.log.tokens ++ [x])
    (hb : x.span.start.val ≤ x.span.stop.val ∧ x.span.stop.val ≤ src.length) :
    node { s with log := t } x.span .Identifier ⦃ r out =>
      IdentPost src s r out (identifier (specToken x)) ⦄ := by
  apply WP.spec_mono (parser_node_spec _ _ _ h32)
  rintro ⟨r, out⟩ (⟨rfl, rfl, hl⟩ | ⟨id, rfl, hi, _, hm, ht', hn⟩)
  · exact ⟨rfl, hv, Or.inr ⟨rfl, hl, x, ht, rfl⟩⟩
  · refine ⟨hm, ht' ▸ hv, x, by rw [ht']; exact ht, rfl, rfl, hi, hn, ?_⟩
    rw [Means, hn, resolve_push src _ hi]
    simp [decodeNode, hb, decodeKind]

theorem parser_ident_as_spec (s : Parser) (src : Slice U8) (pos : Usize)
    (role : name_role.NameRole) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (owner : Rule) (call : Call Value) :
    ident_as s src pos role ⦃ r out => IdentPost (specSource src) s r out
      (eval (specSource src) call (.root (specMode s.mode)) pos.val
        (Initial.identAs (r := owner) (specNameRole role))) ⦄ := by
  unfold ident_as
  step as ⟨item, hi⟩
  simp only [specGoal] at hi
  rw [Initial.identAs, eval, eval, ← hi]
  cases item with
  | Err e => simp [specScan, IdentPost, h]
  | Ok x =>
    step with name_role.NameRole.accepts_spec role x.kind as ⟨allow, hk⟩
    change allow = (specNameRole role).accepts (specToken x).kind at hk
    subst allow
    by_cases ha : (specNameRole role).accepts (specToken x).kind = true
    · have he := NameRole.accepts_ne_eof ha
      simp only [specScan]
      rw [ite_eq_left ha, ite_eq_left ⟨ha, he⟩]
      simp only [jsxEscape, show (Goal.normal == .jsxTag) = false by rfl,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      step with trace.Trace.trace_push_spec s.log x h as ⟨r, log, hp⟩
      rcases hp with ⟨rfl, rfl, hl⟩ | ⟨rfl, hv, _, ht⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          IdentPost, h, hl, identifier]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      have hb := (scan_valid (t := specToken x) hi.symm).1
      have hlo : x.span.start.val < x.span.stop.val := by simpa [he] using! hb.2.2
      exact ident_hit h32 hv ht ⟨hlo.le, hb.1.bounds.2⟩
    · simp [specScan, ha, IdentPost, h]

theorem parser_ident_spec (s : Parser) (src : Slice U8) (pos : Usize) (h : s.log.Valid)
    (h32 : U32.max < Usize.max) (owner : Rule) (call : Call Value) :
    ident s src pos ⦃ r out => IdentPost (specSource src) s r out
      (eval (specSource src) call (.root (specMode s.mode)) pos.val (Initial.ident (r := owner))) ⦄ :=
  parser_ident_as_spec s src pos .Ordinary h h32 owner call

end seedbed_typescript.parser.Parser
