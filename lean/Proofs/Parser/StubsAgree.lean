import Proofs.Parser.StubsNoMatch
open Aeneas Aeneas.Std Result
open seedbed_python seedbed_python.parser

namespace seedbed_python.parser

structure StubsAgree (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) : Prop where
  mapping_pattern : ∀ b, RuleSpec st toks src .mapping_pattern pattern.parse_mapping_pattern b
  class_pattern : ∀ b, RuleSpec st toks src .class_pattern pattern.parse_class_pattern b

theorem stubsAgree_noMatch (toks : alloc.vec.Vec token.Token) (src : Slice U8) :
    StubsAgree Spec.noMatchStubs toks src where
  mapping_pattern := stub_rule_spec toks src .mapping_pattern rfl pattern.parse_mapping_pattern
    (fun _ _ _ _ => by simp [pattern.parse_mapping_pattern, not_yet, no_match])
  class_pattern := stub_rule_spec toks src .class_pattern rfl pattern.parse_class_pattern
    (fun _ _ _ _ => by simp [pattern.parse_class_pattern, not_yet, no_match])

end seedbed_python.parser
