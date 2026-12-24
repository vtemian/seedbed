import Proofs.TypeScript.Parser.TokenEq
import Spec.TypeScript.Lexical.Punctuator
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.punctuator

open Spec.TypeScript

@[step]
theorem split_kind_spec (goal : token.Goal) (kind : token.TokenKind) :
    split_kind goal kind ⦃ r =>
      r.map specTokenKind = splitPunctuator (specGoal goal) (specTokenKind kind) ⦄ := by
  cases goal <;> simp [split_kind, parser.kind_eq, specGoal, splitPunctuator,
    show specTokenKind .GreaterEqual = .greaterEqual from rfl,
    show specTokenKind .RightShift = .rightShift from rfl,
    show specTokenKind .RightShiftAssign = .rightShiftAssign from rfl,
    show specTokenKind .UnsignedRightShift = .unsignedRightShift from rfl,
    show specTokenKind .UnsignedRightShiftAssign = .unsignedRightShiftAssign from rfl,
    show specTokenKind .LeftShift = .leftShift from rfl,
    show specTokenKind .StarAssign = .starAssign from rfl,
    show specTokenKind .Nullish = .nullish from rfl]
  all_goals repeat' split
  all_goals simp_all
  all_goals rfl

end seedbed_typescript.scanner.punctuator
