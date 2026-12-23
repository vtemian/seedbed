import Proofs.TypeScript.Parser.Rule
import Proofs.TypeScript.Parser.FullNames
import Proofs.TypeScript.Parser.FullLeaves
import Proofs.TypeScript.Parser.FullLiteral
import Proofs.TypeScript.Parser.FullHeads
import Proofs.TypeScript.Parser.FullMeta
import Proofs.TypeScript.Parser.FullPunctuation
import Proofs.TypeScript.Parser.FullAssignmentOp
import Spec.TypeScript.Full.Stage
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.dispatch

open Spec.TypeScript

def StagePost {A B : Type} (rel : full.Parser → A → B → Nat → Prop) (s : full.Parser)
    (r : core.result.Result A StageError) (out : full.Parser) (answer : Initial.Reply B) : Prop :=
  full.Extends s out ∧
  match r with
  | .Err (.Pending d) => out.log.tokens = s.log.tokens ∧ answer = .fail (.pending (rule.decode d))
  | .Err (.Parse e) => full.FailurePost s out e answer
  | .Ok p => full.HitPost s out (rel out p) answer

def ValueRel {B : Type} (src : Source) (out : full.Parser) (v : Value) (x : B) (stop : Nat) : Prop :=
  match v with
  | .Node p => ∃ n : Full.Node, HEq x n ∧ full.NodeRel src out p n stop

private abbrev NodeResult := Result (core.result.Result full.Parsed error.ParseError × full.Parser)
private abbrev StageResult := Result (core.result.Result Value StageError × full.Parser)

private def liftNode (m : NodeResult) : StageResult := do
  let (r, out) ← m
  let v ← node_result r
  ok (v, out)

private theorem liftNode_spec {src : Source} {s : full.Parser} {m : NodeResult}
    {answer : Initial.Reply Full.Node} (h : m ⦃ r out => full.NodePost src s r out answer ⦄) :
    liftNode m ⦃ r out => StagePost (ValueRel src) s r out answer ⦄ := by
  unfold liftNode
  apply WP.spec_bind h
  rintro ⟨r, out⟩ ⟨ext, post⟩
  cases r with
  | Err e =>
    simp [node_result]
    exact ⟨ext, post⟩
  | Ok p =>
    simp [node_result]
    obtain ⟨n, stop, tr, hit, rel, tokens⟩ := post
    exact ⟨ext, n, stop, tr, hit, ⟨n, HEq.rfl, rel⟩, tokens⟩

private def deferred (s : full.Parser) (q : full.Request) (d : rule.Rule) : StageResult := do
  let r ← unavailable d q.depth
  ok (r, s)

private theorem deferred_spec (src : Source) (s : full.Parser) (q : full.Request)
    (d : rule.Rule) (ctx : Initial.Context) (h : s.log.Valid)
    (off : Full.available (rule.decode d) ≠ true) :
    deferred s q d ⦃ r out => StagePost (ValueRel src) s r out
      (Initial.run Full.stage src q.depth.val (rule.decode d) ctx q.pos.val) ⦄ := by
  rw [Full.run_stage, ite_eq_right off]
  unfold deferred unavailable
  by_cases hz : q.depth = 0#usize
  · have zero : q.depth.val = 0 := by scalar_tac
    simp only [ite_eq_left hz, ite_eq_left zero, Std.bind_ok, WP.spec_ok]
    exact ⟨full.Extends.refl h, rfl⟩
  · have positive : q.depth.val ≠ 0 := by scalar_tac
    simp only [ite_eq_right hz, ite_eq_right positive, Std.bind_ok, WP.spec_ok]
    exact ⟨full.Extends.refl h, rfl, rfl⟩

private def route (src : Slice U8) (s : full.Parser) (q : full.Request) (d : rule.Rule) :
    Rule → StageResult
  | .binding_identifier => liftNode (primary.parse_binding_identifier src s q)
  | .property_identifier => liftNode (primary.parse_property_identifier src s q)
  | .label_identifier => liftNode (primary.parse_label_identifier src s q)
  | .identifier_reference => liftNode (primary.parse_identifier_reference src s q)
  | .this_expression => liftNode (primary.parse_this_expression src s q)
  | .super_keyword => liftNode (primary.parse_super_keyword src s q)
  | .private_name => liftNode (primary.parse_private_name src s q)
  | .literal => liftNode (primary.parse_literal src s q)
  | .super_expression => liftNode (keyword_head.parse_super_expression src s q)
  | .import_head => liftNode (keyword_head.parse_import_head src s q)
  | .identifier_or_keyword => liftNode (keyword_head.parse_identifier_or_keyword src s q)
  | .meta_property => liftNode (keyword_head.parse_meta_property src s q)
  | .empty_statement => liftNode (punctuation.parse_empty_statement src s q)
  | .semicolon_element => liftNode (punctuation.parse_semicolon_element src s q)
  | .rest_binding => liftNode (punctuation.parse_rest_binding src s q)
  | .rest_parameter => liftNode (punctuation.parse_rest_parameter src s q)
  | .jsdoc_all_type => liftNode (punctuation.parse_jsdoc_all_type src s q)
  | .definite_assignment => liftNode (punctuation.parse_definite_assignment src s q)
  | .assignment_operator => liftNode (punctuation.parse_assignment_operator src s q)
  | _ => deferred s q d

private theorem parse_rule_eq (src : Slice U8) (s : full.Parser) (q : full.Request) (d : rule.Rule) :
    parse_rule src s q d =
      if Full.available (rule.decode d) then route src s q d (rule.decode d) else deferred s q d := by
  cases d <;> rename_i x <;> cases x <;> rfl

private theorem route_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (d : rule.Rule)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (r : Rule) (ha : Full.available r = true) :
    route src s q d r ⦃ v out => StagePost (ValueRel (specSource src)) s v out
      (Initial.run Full.grammar (specSource src) q.depth.val r ctx q.pos.val) ⦄ := by
  unfold Full.available at ha
  split at ha <;> subst_vars
  · exact liftNode_spec (primary.parse_binding_identifier_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (primary.parse_property_identifier_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (primary.parse_label_identifier_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (primary.parse_identifier_reference_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (primary.parse_private_name_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (primary.parse_this_expression_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (primary.parse_super_keyword_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (primary.parse_literal_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (keyword_head.parse_super_expression_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (keyword_head.parse_import_head_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (keyword_head.parse_identifier_or_keyword_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (keyword_head.parse_meta_property_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (punctuation.parse_empty_statement_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (punctuation.parse_semicolon_element_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (punctuation.parse_rest_binding_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (punctuation.parse_rest_parameter_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (punctuation.parse_definite_assignment_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (punctuation.parse_jsdoc_all_type_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (punctuation.parse_assignment_operator_spec src s q ctx hm hc h h32)
  · contradiction

theorem parse_rule_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (d : rule.Rule)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_rule src s q d ⦃ r out => StagePost (ValueRel (specSource src)) s r out
      (Initial.run Full.stage (specSource src) q.depth.val (rule.decode d) ctx q.pos.val) ⦄ := by
  rw [parse_rule_eq]
  by_cases ha : Full.available (rule.decode d) = true
  · rw [ite_eq_left ha, Full.run_stage_available _ _ _ ha]
    exact route_spec src s q d ctx hm hc h h32 _ ha
  · rw [ite_eq_right ha]
    exact deferred_spec (specSource src) s q d ctx h ha

end seedbed_typescript.parser.dispatch
