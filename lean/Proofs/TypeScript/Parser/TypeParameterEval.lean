import Spec.TypeScript.Grammar

namespace seedbed_typescript.parser.types

open Spec.TypeScript Spec.TypeScript.Initial

def parameterReply (pos : Nat) : Reply Node → Reply Node
  | .fail reason => .fail reason
  | .hit n next trace =>
    .hit (.mk n.span (.typeParameter n)) next
      { trace with marks := ⟨.type_parameter, "plain", pos, next⟩ :: trace.marks }

theorem run_type_parameter (src : Source) (ctx : Context) (depth pos : Nat) :
    run grammar src (depth + 1) .type_parameter ctx pos =
      parameterReply pos (eval src (run grammar src depth) ctx pos
        (Initial.ident (r := .type_parameter))) := by
  change eval (owner := .type_parameter) src (run grammar src depth) ctx pos
    (.tag ⟨"plain", by decide⟩
      (.map (fun n => Node.mk n.span (.typeParameter n)) Initial.ident)) = _
  rw [eval, eval]
  cases eval src (run grammar src depth) ctx pos (Initial.ident (r := .type_parameter)) <;> rfl

end seedbed_typescript.parser.types
