import Proofs.TypeScript.Parser.StatementEval
import Proofs.TypeScript.Parser.VariableEval

namespace seedbed_typescript.parser.statement

open Spec.TypeScript Spec.TypeScript.Initial

theorem statement_past_end {src : Source} {pos : Nat} (ctx : Context) (depth : Nat)
    (h : src.length < pos) :
    run grammar src depth .statement ctx pos = .fail .exhausted ∨
    run grammar src depth .statement ctx pos = .fail (.lexical ⟨.invalidPosition, pos⟩) := by
  match depth with
  | 0 | 1 => exact .inl rfl
  | d + 2 =>
    right
    rw [run_statement, «variable».run_variable, «variable».variableReply, tok, eval, scan,
      ite_eq_left h]
    rfl

end seedbed_typescript.parser.statement
