import Proofs.TypeScript.Parser.BinaryForms

namespace seedbed_typescript.parser.binary

open Spec.TypeScript Spec.TypeScript.Initial

private def operandForm : (l : Level) → Body l.rule Node
  | .Shift => .ref .multiplicative
  | .Multiplicative => .ref .left_hand_side

private theorem run_form (l : Level) (src : Source) (ctx : Context) (depth pos : Nat) :
    l.target (run grammar src (depth + 1)) ctx pos =
      eval (owner := l.rule) src (run grammar src depth) ctx pos
        (.map (fun (base, rest) => rest.foldl (binaryNode l) base)
          (.tag ⟨"operand", by cases l <;> decide⟩ (operandForm l) ⋄
            .many (.tag ⟨l.label, by cases l <;> decide⟩ (tok l.kind ⋄ .cut (operandForm l))))) := by
  cases l <;> rfl

theorem run_chain (l : Level) (src : Source) (ctx : Context) (depth pos : Nat) :
    l.target (run grammar src (depth + 1)) ctx pos = chainReply l src ctx depth pos := by
  rw [run_form]
  simp only [eval_map, eval_seq, eval_tag, eval_many, eval_cut, bindReply_assoc, bindReply_pure]
  cases l <;> rfl

end seedbed_typescript.parser.binary
