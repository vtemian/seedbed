import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

variable {extra : Rule → Bool} {src : Source} {ctx : Context} {pos : Nat}

theorem run_incremental_binding_name (d : Nat) (on : extra .binding_name = true) :
    run (incremental extra) src (d + 1) .binding_name ctx pos =
      let call := run (incremental extra) src d
      choiceReply (markReply .binding_name "identifier" pos (call .binding_identifier ctx pos)) <|
      choiceReply (markReply .binding_name "array" pos (call .array_binding_pattern ctx pos)) <|
      markReply .binding_name "object" pos (call .object_binding_pattern ctx pos) := by
  rw [run, incremental_step (body := bindingName) on rfl]
  simp only [jsdocEntry, Form.inJSDoc, bindingName, eval_choice, eval_tag, eval_ref]
  rfl

theorem run_incremental_statement (d : Nat) (on : extra .statement = true) :
    run (incremental extra) src (d + 1) .statement ctx pos =
      let call := run (incremental extra) src d
      choiceReply (markReply .statement "empty" pos (call .empty_statement ctx pos)) <|
      choiceReply (markReply .statement "block" pos (call .block ctx pos)) <|
      choiceReply (markReply .statement "variable" pos (call .variable_statement ctx pos)) <|
      choiceReply (markReply .statement "declaration" pos (call .declaration ctx pos)) <|
      choiceReply (markReply .statement "if" pos (call .if_statement ctx pos)) <|
      choiceReply (markReply .statement "label" pos (call .labelled_statement ctx pos)) <|
      choiceReply (markReply .statement "break" pos (call .break_statement ctx pos)) <|
      choiceReply (markReply .statement "continue" pos (call .continue_statement ctx pos)) <|
      choiceReply (markReply .statement "return" pos (call .return_statement ctx pos)) <|
      choiceReply (markReply .statement "throw" pos (call .throw_statement ctx pos)) <|
      choiceReply (markReply .statement "with" pos (call .with_statement ctx pos)) <|
      choiceReply (markReply .statement "debugger" pos (call .debugger_statement ctx pos)) <|
      choiceReply (markReply .statement "iteration" pos (call .iteration_statement ctx pos)) <|
      choiceReply (markReply .statement "switch" pos (call .switch_statement ctx pos)) <|
      choiceReply (markReply .statement "try" pos (call .try_statement ctx pos)) <|
      markReply .statement "expression" pos (call .expression_statement ctx pos) := by
  rw [run, incremental_step (body := statement) on rfl]
  simp only [jsdocEntry, Form.inJSDoc, statement, List.foldr_cons, List.foldr_nil, eval_choice, eval_tag, eval_ref]
  rfl

theorem run_incremental_function_body (d : Nat) (on : extra .function_body = true) :
    run (incremental extra) src (d + 1) .function_body ctx pos =
      let call := run (incremental extra) src d
      markReply .function_body "block" pos (call .block ctx pos) := by
  rw [run, incremental_step (body := functionBody) on rfl]
  simp only [jsdocEntry, Form.inJSDoc, functionBody, eval_tag, eval_ref]
  rfl

theorem run_incremental_auto_accessor (d : Nat) (on : extra .auto_accessor = true) :
    run (incremental extra) src (d + 1) .auto_accessor ctx pos =
      let call := run (incremental extra) src d
      markReply .auto_accessor "accessor" pos (call .property_declaration ctx pos) := by
  rw [run, incremental_step (body := autoAccessor) on rfl]
  simp only [jsdocEntry, Form.inJSDoc, autoAccessor, eval_tag, eval_ref]
  rfl

theorem run_incremental_iteration_statement (d : Nat) (on : extra .iteration_statement = true) :
    run (incremental extra) src (d + 1) .iteration_statement ctx pos =
      let call := run (incremental extra) src d
      choiceReply (markReply .iteration_statement "while" pos (call .while_statement ctx pos)) <|
      choiceReply (markReply .iteration_statement "do" pos (call .do_statement ctx pos)) <|
      markReply .iteration_statement "for" pos (call .for_statement ctx pos) := by
  rw [run, incremental_step (body := iterationStatement) on rfl]
  simp only [jsdocEntry, Form.inJSDoc, iterationStatement, eval_choice, eval_tag, eval_ref]
  rfl

theorem run_incremental_module_declaration (d : Nat) (on : extra .module_declaration = true) :
    run (incremental extra) src (d + 1) .module_declaration ctx pos =
      let call := run (incremental extra) src d
      choiceReply (markReply .module_declaration "named" pos (call .namespace_body ctx pos)) <|
      choiceReply (markReply .module_declaration "ambient" pos (call .ambient_module ctx pos)) <|
      markReply .module_declaration "global" pos (call .global_augmentation ctx pos) := by
  rw [run, incremental_step (body := moduleDeclaration) on rfl]
  simp only [jsdocEntry, Form.inJSDoc, moduleDeclaration, eval_choice, eval_tag, eval_ref]
  rfl

theorem run_incremental_tuple_element_type (d : Nat) (on : extra .tuple_element_type = true) :
    run (incremental extra) src (d + 1) .tuple_element_type ctx pos =
      let call := run (incremental extra) src d
      choiceReply (markReply .tuple_element_type "rest" pos (call .rest_type ctx pos)) <|
      markReply .tuple_element_type "element" pos (call .optional_type ctx pos) := by
  rw [run, incremental_step (body := tupleElementType) on rfl]
  simp only [jsdocEntry, Form.inJSDoc, tupleElementType, eval_choice, eval_tag, eval_ref]
  rfl

end Spec.TypeScript.Full
