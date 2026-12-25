import Proofs.TypeScript.Parser.DriverTypeDocChild
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_doc

open Spec.TypeScript

private def goal (nullable : Bool) : token.Goal := if nullable then .TypeDelimiter else .Normal

private def kind (nullable : Bool) : token.TokenKind := if nullable then .Question else .Bang

private theorem opener_eq (nullable : Bool) :
    opener nullable = ok (goal nullable, kind nullable) := by cases nullable <;> rfl

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (nullable : Bool)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q nullable ⦃ next u => Delivers src (q.depth.val + 1)
      (cursorPost src q.pos.val s (Full.docPrefixReply src.spec ctx q.pos.val nullable (calls src q)))
      next u ⦄ := by
  have g : specGoal (goal nullable) = if nullable then .typeDelimiter else .normal := by
    cases nullable <;> rfl
  have k : specTokenKind (kind nullable) = if nullable then .question else .bang := by
    cases nullable <;> rfl
  simp only [start, opener_eq, Std.bind_ok, Full.docPrefixReply]
  apply WP.spec_bind (reader.scan_doc_spec src q.pos (goal nullable) s.mode)
  intro item hs
  rw [← hm] at hs
  rw [← g, ← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok x =>
    have bounds := reader.scanned_bounds (x := x) hs.symm
    simp only [specScan, kind_ne, Std.bind_ok, ← k,
      show (specToken x).kind = specTokenKind x.kind by rfl]
    by_cases hk : specTokenKind x.kind = specTokenKind (kind nullable)
    case neg =>
      simp only [ite_eq_right hk, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte, trace.Trace.checkpoint, Std.bind_ok]
    step with trace.Trace.push_entries s.log x h as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    have lower := (reader.scan_valid (t := specToken x) hs.symm).1.1.bounds.1
    have ready : type_operator.Prefix src s { s with log } q ctx x :=
      ⟨hm, hc, h, h32, ih, full.Extends.append_log hv ht, ht, lower, bounds⟩
    cases nullable
    · exact bang_spec ready
    · exact question_spec ready

end seedbed_typescript.parser.driver.type_doc
