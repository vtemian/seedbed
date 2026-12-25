import Proofs.TypeScript.Parser.DriverCursorRead
import Proofs.TypeScript.Parser.DriverTypeAhead
import Proofs.TypeScript.Parser.DriverYieldLex
import Spec.TypeScript.Full.TypeArgumentListRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.angle

open Spec.TypeScript

theorem argument_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    argument src s.mode q ⦃ k => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .type_argument ctx q.pos.val)) k s ⦄ := by
  rw [Full.run_incremental_type_argument q.depth.val rfl, Full.typeArgumentReply]
  unfold argument
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp only [failed, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok x =>
    have scan : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal = .ok (specToken x) := hs.symm
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .Comma = .comma by rfl]
    by_cases hk : specTokenKind x.kind = .comma
    · simp only [ite_eq_left hk, failed, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl⟩
    simp only [ite_eq_right hk]
    have ahead := type_ahead.ahead_spec src s.mode ctx x hm (reader.scan_valid scan).1.1.bounds.2
    rw [← hc] at ahead
    apply WP.spec_bind ahead
    rintro flag rfl
    cases Full.typeAheadAt src.spec ctx (specToken x) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, failed, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    | true =>
      simp only [↓reduceIte, WP.spec_ok]
      exact Delivers.forward (ih.cursorNode (q := q) .«Type» rfl hm hc h)

private theorem excludes_eq (k : token.TokenKind) :
    excludes k = ok (Full.excludesTypeArguments (specTokenKind k)) := by
  cases k <;> rfl

private theorem direct_eq (k : token.TokenKind) :
    direct k = ok (specTokenKind k == .leftParen ||
      (specTokenKind k == .templateHead || specTokenKind k == .noSubstitutionTemplateLiteral)) := by
  cases k <;> rfl

def followLabel (src : Full.Read.Input) (ctx : Initial.Context) (pos : Nat) : Option String :=
  match Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => none
  | .ok t => Full.typeFollowLabel src ctx t

private theorem allowed_result (x a b l k s : Bool) :
    (if x then ok false
      else if a || b then ok true
      else if l then ok true
      else if k then ok true
      else ok (!s)) =
      ok (if x then none else if a then some "call" else if b then some "template"
        else if l then some "line_break" else if k then some "binary"
        else if s then none else some "boundary").isSome := by
  cases x <;> cases a <;> cases b <;> cases l <;> cases k <;> cases s <;> rfl

theorem allowed_eq (src : reader.Input) [src.Fresh] (mode : token.Mode) (ctx : Initial.Context)
    (pos : Usize) (hm : ctx.mode = specMode mode) :
    allowed src mode ctx.flags.allowIn pos =
      ok (followLabel src.spec ctx pos.val).isSome := by
  obtain ⟨item, hi, hs⟩ := file.result_of_spec (reader.scan_doc_spec src pos .Normal mode)
  simp only [specGoal, ← hm] at hs
  simp only [allowed, followLabel, hi, Std.bind_ok, ← hs]
  cases item with
  | Err => rfl
  | Ok t =>
    simp only [specScan, Full.typeFollowLabel, excludes_eq, direct_eq,
      yield_expression.preceding_line_break_eq, yield_expression.binary_lead_eq ctx,
      yield_expression.expression_start_eq src mode ctx t hm, Std.bind_ok,
      show (specToken t).kind = specTokenKind t.kind by rfl]
    exact allowed_result _ _ _ _ _ _

end seedbed_typescript.parser.driver.angle
