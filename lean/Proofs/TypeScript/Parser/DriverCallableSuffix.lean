import Proofs.TypeScript.Parser.DriverCallablePrefixed
import Proofs.TypeScript.Parser.Parse
import Spec.TypeScript.Full.FunctionTypeRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.callable

open Spec.TypeScript

private theorem is_arrow (k : token.TokenKind) :
    token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq k .Arrow =
      ok (specTokenKind k == .arrow) := by
  rw [kind_eq]
  apply congrArg (fun b : Bool => ok b)
  apply Bool.eq_iff_iff.mpr
  simp [show specTokenKind .Arrow = .arrow by rfl]

theorem suffix_eq (src : reader.Input) [src.Fresh] (mode : token.Mode) (ctx : Initial.Context)
    (pos : Usize) (hm : ctx.mode = specMode mode) :
    suffix src mode pos = ok (Full.functionSuffixAhead src.spec ctx pos.val) := by
  obtain ⟨item, eq, hs⟩ := file.result_of_spec (reader.scan_doc_spec src pos .Normal mode)
  simp only [specGoal, ← hm] at hs
  simp only [suffix, eq, Std.bind_ok, Full.functionSuffixAhead, ← hs]
  cases item with
  | Err => rfl
  | Ok x =>
    simp only [specScan, kind_eq x.kind, kind_ne, Std.bind_ok, decide_eq_true_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show (specToken x).span.stop = x.span.stop.val by rfl,
      show specTokenKind .Colon = .colon by rfl, show specTokenKind .Comma = .comma by rfl,
      show specTokenKind .Question = .question by rfl, show specTokenKind .Equal = .equal by rfl,
      show specTokenKind .RightParen = .rightParen by rfl,
      Full.functionSuffixKind, Bool.or_eq_true, beq_iff_eq]
    by_cases colon : specTokenKind x.kind = .colon
    · simp [colon]
    simp only [colon, false_or, ↓reduceIte]
    by_cases comma : specTokenKind x.kind = .comma
    · simp [comma]
    simp only [comma, false_or, ↓reduceIte]
    by_cases question : specTokenKind x.kind = .question
    · simp [question]
    simp only [question, false_or, ↓reduceIte]
    by_cases eq : specTokenKind x.kind = .equal
    · simp [eq]
    simp only [ite_eq_right eq]
    by_cases right : specTokenKind x.kind = .rightParen
    case neg => simp [right]
    obtain ⟨item, next, hs⟩ := file.result_of_spec
      (reader.scan_doc_spec src x.span.stop .Normal mode)
    simp only [specGoal, ← hm] at hs
    simp only [ite_eq_left right, Bool.false_eq_true, ↓reduceIte, next, Std.bind_ok, ← hs]
    cases item with
    | Err => rfl
    | Ok value => exact is_arrow value.kind

end seedbed_typescript.parser.driver.callable
