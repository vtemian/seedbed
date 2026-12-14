import Proofs.Parser.StubsNoMatch
open Aeneas Aeneas.Std Result
open seedbed_python seedbed_python.parser

namespace seedbed_python.parser

structure StubsAgree (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) : Prop where
  type_params : ∀ b, ListSpec st toks src .type_params type_param.parse_type_params b
  function_def : ∀ b, StmtSpec st toks src .function_def definition.parse_function_def b
  class_def : ∀ b, StmtSpec st toks src .class_def definition.parse_class_def b
  with_stmt : ∀ b, StmtSpec st toks src .with_stmt compound.parse_with_stmt b
  for_stmt : ∀ b, StmtSpec st toks src .for_stmt compound.parse_for_stmt b
  try_stmt : ∀ b, StmtSpec st toks src .try_stmt compound.parse_try_stmt b
  match_stmt : ∀ b, StmtSpec st toks src .match_stmt pattern.parse_match_stmt b

theorem stubsAgree_noMatch (toks : alloc.vec.Vec token.Token) (src : Slice U8) :
    StubsAgree Spec.noMatchStubs toks src where
  type_params := stub_list_spec toks src .type_params rfl type_param.parse_type_params
    (fun _ _ _ _ => by simp [type_param.parse_type_params, not_yet, no_match])
  function_def := stub_stmt_spec toks src .function_def rfl definition.parse_function_def
    (fun _ _ _ _ => by simp [definition.parse_function_def, not_yet, no_match])
  class_def := stub_stmt_spec toks src .class_def rfl definition.parse_class_def
    (fun _ _ _ _ => by simp [definition.parse_class_def, not_yet, no_match])
  with_stmt := stub_stmt_spec toks src .with_stmt rfl compound.parse_with_stmt
    (fun _ _ _ _ => by simp [compound.parse_with_stmt, not_yet, no_match])
  for_stmt := stub_stmt_spec toks src .for_stmt rfl compound.parse_for_stmt
    (fun _ _ _ _ => by simp [compound.parse_for_stmt, not_yet, no_match])
  try_stmt := stub_stmt_spec toks src .try_stmt rfl compound.parse_try_stmt
    (fun _ _ _ _ => by simp [compound.parse_try_stmt, not_yet, no_match])
  match_stmt := stub_stmt_spec toks src .match_stmt rfl pattern.parse_match_stmt
    (fun _ _ _ _ => by simp [pattern.parse_match_stmt, not_yet, no_match])

end seedbed_python.parser
