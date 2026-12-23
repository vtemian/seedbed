import Proofs.TypeScript.Parser.DriverDeclarationContents
import Proofs.TypeScript.Parser.DriverYieldLex
import Spec.TypeScript.Full.VariableAhead
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.variable_statement

open Spec.TypeScript

private theorem keyword_spec (k : token.TokenKind) :
    keyword k ⦃ r => r.map full.DeclarationKind.spec = Full.variableKeyword (specTokenKind k) ⦄ := by
  simp only [keyword, kind_eq, Std.bind_ok, decide_eq_true_eq, Full.variableKeyword,
    show specTokenKind .KwVar = .kwVar by rfl, show specTokenKind .KwLet = .kwLet by rfl,
    show specTokenKind .KwConst = .kwConst by rfl, show specTokenKind .KwUsing = .kwUsing by rfl,
    show specTokenKind .KwAwait = .kwAwait by rfl]
  split <;> first | (rw [WP.spec_ok] <;> rfl) | skip
  split <;> first | (rw [WP.spec_ok] <;> rfl) | skip
  split <;> first | (rw [WP.spec_ok] <;> rfl) | skip
  split <;> first | (rw [WP.spec_ok] <;> rfl) | skip
  split <;> rw [WP.spec_ok] <;> rfl

private theorem test_eq (a b : TokenKind) : decide (a = b) = (a == b) :=
  Bool.eq_iff_iff.mpr ((decide_eq_true_iff _).trans beq_iff_eq.symm)

private theorem resource_spec (src : Slice U8) (mode : token.Mode) (pos : Usize)
    (ctx : Initial.Context) (hm : ctx.mode = specMode mode) :
    resource src mode pos ⦃ b => b = Full.resourceAhead (specSource src) ctx pos.val ⦄ := by
  rw [resource, Full.resourceAhead]
  apply WP.spec_bind (scanner.scan_correct src pos .Normal mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err => rw [WP.spec_ok] <;> rfl
  | Ok x =>
    simp only [specScan, yield_expression.preceding_line_break_eq, declarations.ordinary_eq,
      kind_eq, Std.bind_ok, test_eq, show (specToken x).kind = specTokenKind x.kind by rfl]
    cases (specToken x).precedingLineBreak <;>
      cases Initial.NameRole.ordinary.accepts (specTokenKind x.kind) <;>
        simp only [Std.bind_ok, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true,
          Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or, WP.spec_ok] <;> rfl

theorem allowed_spec (src : Slice U8) (mode : token.Mode) (pos : Usize)
    (ctx : Initial.Context) (kind : full.DeclarationKind) (hm : ctx.mode = specMode mode) :
    allowed src mode pos kind ⦃ b =>
      b = Full.variableAllowed (specSource src) ctx pos.val kind.spec ⦄ := by
  cases kind <;> rw [allowed, full.DeclarationKind.spec, Full.variableAllowed]
  case Var => rw [WP.spec_ok]
  case Using => exact resource_spec src mode pos ctx hm
  case Let =>
    apply WP.spec_bind (scanner.scan_correct src pos .Normal mode)
    intro item hs
    simp only [specGoal, ← hm] at hs
    rw [← hs]
    cases item with
    | Err => rw [WP.spec_ok] <;> rfl
    | Ok x =>
      simp only [specScan, show (specToken x).kind = specTokenKind x.kind by rfl]
      simp only [declarations.ordinary_eq, kind_eq, Std.bind_ok, test_eq,
        show specTokenKind .LeftBrace = .leftBrace by rfl,
        show specTokenKind .LeftBracket = .leftBracket by rfl]
      cases Initial.NameRole.ordinary.accepts (specTokenKind x.kind) <;>
        cases (specTokenKind x.kind == .leftBrace) <;>
          simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, Bool.true_or, Bool.false_or,
            WP.spec_ok] <;> rfl
  case Const =>
    apply WP.spec_bind (scanner.scan_correct src pos .Normal mode)
    intro item hs
    simp only [specGoal, ← hm] at hs
    rw [← hs]
    cases item with
    | Err => rw [WP.spec_ok] <;> rfl
    | Ok x =>
      simp only [specScan, show (specToken x).kind = specTokenKind x.kind by rfl]
      rw [kind_ne, WP.spec_ok]
      by_cases h : specTokenKind x.kind = .kwEnum <;> simp [h, show specTokenKind .KwEnum = .kwEnum by rfl]
  case AwaitUsing =>
    apply WP.spec_bind (scanner.scan_correct src pos .Normal mode)
    intro item hs
    simp only [specGoal, ← hm] at hs
    rw [← hs]
    cases item with
    | Err => rw [WP.spec_ok] <;> rfl
    | Ok x =>
      simp only [specScan, show (specToken x).kind = specTokenKind x.kind by rfl]
      simp only [kind_eq, Std.bind_ok, decide_eq_true_eq, show specTokenKind .KwUsing = .kwUsing by rfl]
      split
      · exact resource_spec src mode x.span.stop ctx hm
      · rw [WP.spec_ok]

theorem lead_spec (src : Slice U8) (mode : token.Mode) (pos : Usize)
    (ctx : Initial.Context) (hm : ctx.mode = specMode mode) :
    lead src mode pos ⦃ b => b = (Full.variableAhead (specSource src) ctx pos.val).isSome ⦄ := by
  rw [lead, Full.variableAhead]
  apply WP.spec_bind (scanner.scan_correct src pos .Normal mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err => rw [WP.spec_ok] <;> rfl
  | Ok x =>
    apply WP.spec_bind (keyword_spec x.kind)
    intro kind eq
    simp only [specScan, show (specToken x).kind = specTokenKind x.kind by rfl, ← eq]
    cases kind with
    | none => rw [WP.spec_ok] <;> rfl
    | some kind =>
      apply WP.spec_mono (allowed_spec src mode x.span.stop ctx kind hm)
      rintro b rfl
      simp only [Option.map_some, show (specToken x).span.stop = x.span.stop.val by rfl]
      cases Full.variableAllowed (specSource src) ctx x.span.stop.val kind.spec <;> rfl

end seedbed_typescript.parser.driver.variable_statement
