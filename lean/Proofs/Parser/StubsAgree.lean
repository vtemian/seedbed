import Proofs.Parser.StubsNoMatch
import Proofs.Parser.PatternsSolid
open Aeneas Aeneas.Std Result
open seedbed_python seedbed_python.parser

namespace seedbed_python.parser

structure StubsAgree (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) : Prop where
  capture_pattern : ∀ b, RuleSpec st toks src .capture_pattern pattern.parse_capture_pattern b
  wildcard_pattern : ∀ b, RuleSpec st toks src .wildcard_pattern pattern.parse_wildcard_pattern b
  value_pattern : ∀ b, RuleSpec st toks src .value_pattern pattern.parse_value_pattern b
  group_pattern : ∀ b, RuleSpec st toks src .group_pattern pattern.parse_group_pattern b
  sequence_pattern : ∀ b, RuleSpec st toks src .sequence_pattern pattern.parse_sequence_pattern b
  mapping_pattern : ∀ b, RuleSpec st toks src .mapping_pattern pattern.parse_mapping_pattern b
  class_pattern : ∀ b, RuleSpec st toks src .class_pattern pattern.parse_class_pattern b
  pattern_capture_target : ∀ b, RuleSpec st toks src .pattern_capture_target pattern.parse_pattern_capture_target b
  open_sequence_pattern : ∀ b, OpenSeqAgree st toks src b

theorem stubsAgree_noMatch (toks : alloc.vec.Vec token.Token) (src : Slice U8) :
    StubsAgree Spec.noMatchStubs toks src where
  capture_pattern := stub_rule_spec toks src .capture_pattern rfl pattern.parse_capture_pattern
    (fun _ _ _ _ => by simp [pattern.parse_capture_pattern, not_yet, no_match])
  wildcard_pattern := stub_rule_spec toks src .wildcard_pattern rfl pattern.parse_wildcard_pattern
    (fun _ _ _ _ => by simp [pattern.parse_wildcard_pattern, not_yet, no_match])
  value_pattern := stub_rule_spec toks src .value_pattern rfl pattern.parse_value_pattern
    (fun _ _ _ _ => by simp [pattern.parse_value_pattern, not_yet, no_match])
  group_pattern := stub_rule_spec toks src .group_pattern rfl pattern.parse_group_pattern
    (fun _ _ _ _ => by simp [pattern.parse_group_pattern, not_yet, no_match])
  sequence_pattern := stub_rule_spec toks src .sequence_pattern rfl pattern.parse_sequence_pattern
    (fun _ _ _ _ => by simp [pattern.parse_sequence_pattern, not_yet, no_match])
  mapping_pattern := stub_rule_spec toks src .mapping_pattern rfl pattern.parse_mapping_pattern
    (fun _ _ _ _ => by simp [pattern.parse_mapping_pattern, not_yet, no_match])
  class_pattern := stub_rule_spec toks src .class_pattern rfl pattern.parse_class_pattern
    (fun _ _ _ _ => by simp [pattern.parse_class_pattern, not_yet, no_match])
  pattern_capture_target := stub_rule_spec toks src .pattern_capture_target rfl pattern.parse_pattern_capture_target
    (fun _ _ _ _ => by simp [pattern.parse_pattern_capture_target, not_yet, no_match])
  open_sequence_pattern := open_sequence_pattern_stub_agree toks src

end seedbed_python.parser
