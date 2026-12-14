import Proofs.Parser.StubsNoMatch
open Aeneas Aeneas.Std Result
open seedbed_python seedbed_python.parser

namespace seedbed_python.parser

structure StubsAgree (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) : Prop where
  import_stmt : ∀ b, RuleSpec st toks src .import_stmt statement.parse_import_stmt b
  type_params : ∀ b, ListSpec st toks src .type_params type_param.parse_type_params b
  compound_stmt : ∀ b, StmtSpec st toks src .compound_stmt statement.parse_compound_stmt b

theorem stubsAgree_noMatch (toks : alloc.vec.Vec token.Token) (src : Slice U8) :
    StubsAgree Spec.noMatchStubs toks src where
  import_stmt := stub_rule_spec toks src .import_stmt rfl statement.parse_import_stmt
    (fun _ _ _ _ => by simp [statement.parse_import_stmt, not_yet, no_match])
  type_params := stub_list_spec toks src .type_params rfl type_param.parse_type_params
    (fun _ _ _ _ => by simp [type_param.parse_type_params, not_yet, no_match])
  compound_stmt := stub_stmt_spec toks src .compound_stmt rfl statement.parse_compound_stmt
    (fun _ _ _ _ => by simp [statement.parse_compound_stmt, not_yet, no_match])

end seedbed_python.parser
