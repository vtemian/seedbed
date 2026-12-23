import Spec.TypeScript.Full.NameEval
import Spec.TypeScript.GraphStable

namespace Spec.TypeScript.Full

open Initial (Context run)

def available : Rule → Bool
  | .binding_identifier | .property_identifier | .label_identifier | .identifier_reference => true
  | .private_name | .this_expression | .super_keyword | .literal
  | .super_expression | .import_head | .identifier_or_keyword | .meta_property => true
  | .empty_statement | .semicolon_element | .rest_binding | .rest_parameter
  | .definite_assignment | .jsdoc_all_type | .assignment_operator => true
  | .automatic_semicolon | .for_separator | .terminator
  | .do_while_terminator | .type_member_terminator => true
  | .module_export_name | .namespace_segment | .single_parameter | .property_access => true
  | .this_type | .async_arrow_head | .keyword_type | .namespace_import | .namespace_export => true
  | .readonly_modifier | .optional_modifier | .jsdoc_namepath_type => true
  | .literal_type => true
  | .jsx_opening_fragment | .jsx_closing_fragment | .jsx_namespaced_name | .jsx_attribute_name => true
  | .modifier | .qualified_name => true
  | .break_statement | .continue_statement | .debugger_statement | .namespace_export_declaration => true
  | .jsx_member_name | .jsx_tag_name | .jsx_closing_element => true
  | .entity_name => true
  | .import_specifier | .export_specifier => true
  | .named_imports | .named_exports => true
  | .named_bindings | .export_clause | .import_clause => true
  | .modifier_list => true
  | _ => false

def stage : Initial.Grammar Value := Initial.Graph.restrict grammar available

theorem stage_closed : Initial.Graph.closed grammar available = true := by decide +kernel

theorem run_stage_available (src : Source) (depth : Nat) (r : Rule) (h : available r = true) :
    run stage src depth r = run grammar src depth r :=
  Initial.Graph.run_restrict stage_closed depth h

theorem run_stage (src : Source) (depth : Nat) (r : Rule) (ctx : Context) (pos : Nat) :
    run stage src depth r ctx pos =
      if available r then run grammar src depth r ctx pos
      else if depth = 0 then .fail .exhausted else .fail (.pending r) := by
  by_cases h : available r = true
  · rw [ite_eq_left h, run_stage_available src depth r h]
  · have off : stage r = none := by rw [stage, Initial.Graph.restrict, ite_eq_right h]
    rw [ite_eq_right h]
    cases depth with
    | zero => rfl
    | succ d => simp only [run, Initial.runFrom, off, Nat.succ_ne_zero, ↓reduceIte]

private def stageProbe (a : Body .expression Unit) (depth : Nat := 1) : Initial.Reply (Option Unit) :=
  let src := Initial.ascii "class"
  Initial.eval src (run stage src depth) (.root .tsx) 0 (Initial.opt a)

example : stageProbe (.look (.ref .binding_identifier)) = .hit none 0 {} := by decide +kernel
example : stageProbe (.choice (.look (.ref .label_identifier)) (.look (.ref .property_identifier))) =
    .hit (some ()) 0 {} := by decide +kernel
example : stageProbe (.choice (.negative (.ref .class_declaration)) (.look (.ref .property_identifier))) =
    .fail (.pending .class_declaration) := by decide +kernel
example : stageProbe (.negative (.ref .class_declaration)) 0 = .fail .exhausted := by decide +kernel

end Spec.TypeScript.Full
