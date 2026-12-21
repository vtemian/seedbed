import Proofs.TypeScript.Parser.Build
import Proofs.TypeScript.Parser.NameRole
import Spec.TypeScript.Rules.Expressions
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.atom

open Spec.TypeScript Spec.TypeScript.Initial

private theorem property_kind_eq (tag : Bool) (k : token.TokenKind) :
    property_kind tag k =
      ok (if tag ∧ specTokenKind k = .kwThis then .ThisKeyword else .Identifier) := by
  cases tag <;> simp [property_kind, kind_eq, show specTokenKind .KwThis = .kwThis by rfl]
  split <;> rfl

private theorem jsx_escape_eq (goal : token.Goal) (flags : token.TokenFlags) :
    jsx_escape goal flags = ok (jsxEscape (specGoal goal) (specFlags flags)) := by
  obtain ⟨fixed, braced⟩ := flags
  cases goal <;> cases fixed <;> simp [jsx_escape, jsxEscape, specFlags, specGoal]

theorem property_word_spec (src : Slice U8) (s : Parser) (pos : Usize) (goal : token.Goal)
    (tag : Bool) (h : s.log.Valid) (h32 : U32.max < Usize.max) (owner : Rule) (call : Call Value) :
    property_word src s pos goal tag ⦃ r out => NodePost (specSource src) s r out
      (eval (specSource src) call (.root (specMode s.mode)) pos.val
        (Initial.propertyName (r := owner) (specGoal goal) tag)) ⦄ := by
  unfold property_word
  step as ⟨item, hi⟩
  rw [Initial.propertyName, eval, eval, ← hi]
  cases item with
  | Err e => simp [specScan, NodePost, Post, h]
  | Ok x =>
    step with name_role.NameRole.accepts_spec .Property x.kind as ⟨allow, hk⟩
    change allow = NameRole.property.accepts (specToken x).kind at hk
    subst allow
    by_cases ha : NameRole.property.accepts (specToken x).kind = true
    · have he := NameRole.accepts_ne_eof ha
      have hf : specFlags x.flags = (specToken x).flags := rfl
      simp only [specScan]
      rw [ite_eq_left ha, ite_eq_left ⟨ha, he⟩, jsx_escape_eq, Std.bind_ok, hf]
      by_cases hx : jsxEscape (specGoal goal) (specToken x).flags = true
      · simp only [ite_eq_left hx]
        simp [NodePost, Post, h, specToken, specSpan]
      simp only [ite_eq_right hx, property_kind_eq, Std.bind_ok]
      step with trace.Trace.trace_push_spec s.log x h as ⟨r, log, hp⟩
      rcases hp with ⟨rfl, rfl, hl⟩ | ⟨rfl, hv, _, ht⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          NodePost, Post, h, hl]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      apply Parser.parser_node_hit _ s { s with log } _ _ _ _ h32 rfl hv (by simp)
      · rw [ht]
        exact List.prefix_append ..
      · simp [ht]
      · have hb := (scan_valid (t := specToken x) hi.symm).1
        have hlo : x.span.start.val < x.span.stop.val := by simpa [he] using! hb.2.2
        have hhi : x.span.stop.val ≤ (specSource src).length := hb.1.bounds.2
        simp [decodeNode, hlo.le, hhi, specToken]
        by_cases hthis : tag ∧ specTokenKind x.kind = .kwThis <;> simp [hthis, decodeKind]
    · simp [specScan, ha, NodePost, Post, h]

theorem property_name_spec (src : Slice U8) (s : Parser) (pos : Usize) (goal : token.Goal)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (owner : Rule) (call : Call Value) :
    property_name src s pos goal ⦃ r out => NodePost (specSource src) s r out
      (eval (specSource src) call (.root (specMode s.mode)) pos.val
        (Initial.propertyName (r := owner) (specGoal goal))) ⦄ :=
  property_word_spec src s pos goal false h h32 owner call

end seedbed_typescript.parser.atom
