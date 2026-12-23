import Proofs.TypeScript.Parser.DriverVariableAhead
import Proofs.TypeScript.Parser.DriverCursorRead
import Spec.TypeScript.Full.ForBindingRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.for_binding

open Spec.TypeScript


private theorem bool_eq (a b : TokenKind) : decide (a = b) = (a == b) :=
  Bool.eq_iff_iff.mpr ((decide_eq_true_iff _).trans beq_iff_eq.symm)

private theorem bound_of_spec (src : Slice U8) (mode : token.Mode) (pos : Usize)
    (ctx : Initial.Context) (hm : ctx.mode = specMode mode) :
    bound_of src mode pos ⦃ b => b = Full.forOfBinding (specSource src) ctx pos.val ⦄ := by
  rw [bound_of, Full.forOfBinding]
  apply WP.spec_bind (scanner.scan_correct src pos .Normal mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err => rw [WP.spec_ok] <;> rfl
  | Ok x =>
    simp only [specScan, kind_eq, Std.bind_ok, bool_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .Equal = .equal by rfl, show specTokenKind .Semicolon = .semicolon by rfl,
      show specTokenKind .Colon = .colon by rfl]
    cases (specTokenKind x.kind == .equal) <;> cases (specTokenKind x.kind == .semicolon) <;>
      simp only [Std.bind_ok, ↓reduceIte, Bool.false_eq_true, Bool.true_or, Bool.false_or,
        WP.spec_ok] <;> rfl

private theorem resource_spec (src : Slice U8) (mode : token.Mode) (pos : Usize)
    (ctx : Initial.Context) (hm : ctx.mode = specMode mode) :
    resource src mode pos ⦃ b => b = Full.forResource (specSource src) ctx pos.val ⦄ := by
  rw [resource, Full.forResource]
  apply WP.spec_bind (scanner.scan_correct src pos .Normal mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err => rw [WP.spec_ok] <;> rfl
  | Ok x =>
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl, show specTokenKind .KwOf = .kwOf by rfl]
    split
    · exact bound_of_spec src mode x.span.stop ctx hm
    simp only [yield_expression.preceding_line_break_eq, declarations.ordinary_eq, bool_eq,
      Std.bind_ok, show specTokenKind .LeftBrace = .leftBrace by rfl]
    cases (specToken x).precedingLineBreak <;>
      cases Initial.NameRole.ordinary.accepts (specTokenKind x.kind) <;>
        simp only [Std.bind_ok, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true,
          Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or, WP.spec_ok] <;> rfl

theorem lead_spec (src : Slice U8) (mode : token.Mode) (pos : Usize)
    (ctx : Initial.Context) (hm : ctx.mode = specMode mode) :
    lead src mode pos ⦃ b => b = Full.forAhead (specSource src) ctx pos.val ⦄ := by
  rw [lead, Full.forAhead]
  apply WP.spec_bind (scanner.scan_correct src pos .Normal mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err => rw [WP.spec_ok] <;> rfl
  | Ok x =>
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .KwVar = .kwVar by rfl, show specTokenKind .KwLet = .kwLet by rfl,
      show specTokenKind .KwConst = .kwConst by rfl, show specTokenKind .KwUsing = .kwUsing by rfl,
      show specTokenKind .KwAwait = .kwAwait by rfl]
    by_cases v : specTokenKind x.kind = .kwVar
    · simp [v, WP.spec_ok]
    by_cases l : specTokenKind x.kind = .kwLet
    · simp [v, l, WP.spec_ok]
    by_cases c : specTokenKind x.kind = .kwConst
    · simp [v, l, c, WP.spec_ok]
    simp only [show decide (specTokenKind x.kind = .kwVar) = false by simp [v],
      show decide (specTokenKind x.kind = .kwLet) = false by simp [l],
      show decide (specTokenKind x.kind = .kwConst) = false by simp [c],
      ite_eq_right v, ite_eq_right l, ite_eq_right c, ↓reduceIte, Bool.false_eq_true, Std.bind_ok,
      decide_eq_true_eq]
    split
    · exact resource_spec src mode x.span.stop ctx hm
    split
    · exact variable_statement.allowed_spec src mode x.span.stop ctx .AwaitUsing hm
    rw [WP.spec_ok]

end seedbed_typescript.parser.driver.for_binding
