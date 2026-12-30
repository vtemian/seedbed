import Proofs.TypeScript.Parser.Rule
import Proofs.TypeScript.Parser.FullNames
import Proofs.TypeScript.Parser.FullLeaves
import Proofs.TypeScript.Parser.FullLiteral
import Proofs.TypeScript.Parser.FullHeads
import Proofs.TypeScript.Parser.FullMeta
import Proofs.TypeScript.Parser.FullPunctuation
import Proofs.TypeScript.Parser.FullAssignmentOp
import Proofs.TypeScript.Parser.FullAutomatic
import Proofs.TypeScript.Parser.FullTerminator
import Proofs.TypeScript.Parser.FullTermSites
import Proofs.TypeScript.Parser.FullExportName
import Proofs.TypeScript.Parser.FullSegment
import Proofs.TypeScript.Parser.FullSingleParam
import Proofs.TypeScript.Parser.FullAccessName
import Proofs.TypeScript.Parser.FullTypeWord
import Proofs.TypeScript.Parser.FullPrimitive
import Proofs.TypeScript.Parser.FullNamespaceWord
import Proofs.TypeScript.Parser.FullSigned
import Proofs.TypeScript.Parser.FullJsdocPath
import Proofs.TypeScript.Parser.FullUnsignedType
import Proofs.TypeScript.Parser.FullJsxDelimiter
import Proofs.TypeScript.Parser.FullJsxWord
import Proofs.TypeScript.Parser.FullJsxAttributeName
import Proofs.TypeScript.Parser.FullModifierWord
import Proofs.TypeScript.Parser.FullQualified
import Proofs.TypeScript.Parser.FullJump
import Proofs.TypeScript.Parser.FullExportNamespace
import Proofs.TypeScript.Parser.FullJsxMember
import Proofs.TypeScript.Parser.FullJsxTag
import Proofs.TypeScript.Parser.FullJsxClosing
import Proofs.TypeScript.Parser.FullEntity
import Proofs.TypeScript.Parser.FullSpecifier
import Proofs.TypeScript.Parser.FullAccess
import Proofs.TypeScript.Parser.FullItems
import Proofs.TypeScript.Parser.FullNamedList
import Proofs.TypeScript.Parser.FullModuleChoice
import Proofs.TypeScript.Parser.FullImportClause
import Proofs.TypeScript.Parser.FullModifierList
import Proofs.TypeScript.Parser.ParserInput
import Spec.TypeScript.Full.ReadStage
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.dispatch

open Spec.TypeScript

def StagePost {A B : Type} (rel : full.Parser → A → B → Nat → Prop) (s : full.Parser)
    (r : core.result.Result A StageError) (out : full.Parser) (answer : Initial.Reply B) : Prop :=
  full.Extends s out ∧
  match r with
  | .Err (.Pending d) => out.log.entries = s.log.entries ∧ answer = .fail (.pending (rule.decode d))
  | .Err (.Parse e) => full.FailurePost s out e answer
  | .Ok p => full.HitPost s out (rel out p) answer

def Listed (src : Source) (out : full.Parser) (items : full.Items)
    (v : Initial.Items Full.Node) (stop : Nat) : Prop :=
  full.ItemsRel src out items v stop ∨
    (src.length < stop ∧ v = ⟨⟨stop, stop⟩, [], false⟩ ∧
      items.span.start.val = stop ∧ items.span.stop.val = stop ∧
      items.values.val = [] ∧ items.trailing_comma = false)

def ValueRel {B : Type} (src : Source) (out : full.Parser) (v : Value) (x : B) (stop : Nat) : Prop :=
  match v with
  | .Node p => ∃ n : Full.Node, HEq x n ∧ full.NodeRel src out p n stop
  | .Items p => ∃ xs : Initial.Items Full.Node, HEq x xs ∧ Listed src out p xs stop
  | .Delimited span items =>
    ∃ d : Full.Delimited, HEq x d ∧ full.DelimitedRel src out span items d stop
  | .At p cursor => ∃ n : Full.Node, HEq x n ∧ full.AtRel src out (p, cursor) n stop
  | .Access p => ∃ a : Full.Access, HEq x a ∧ stop = p.stop.val ∧ full.AccessRel src out p.action a
  | .Chain p => ∃ c : Initial.Chain Full.Node, HEq x c ∧ full.ChainRel src out p c stop
  | .Terminator p => ∃ t : Initial.Terminator, HEq x t ∧ terminator.TermRel out p t stop

def AccessValue (src : Source) (out : full.Parser) (x : Value) (v : Full.Access) (stop : Nat) : Prop :=
  ∃ p, x = .Access p ∧ stop = p.stop.val ∧ full.AccessRel src out p.action v

def ChainValue (src : Source) (out : full.Parser) (x : Value) (v : Initial.Chain Full.Node)
    (stop : Nat) : Prop :=
  ∃ p, x = .Chain p ∧ full.ChainRel src out p v stop

theorem AccessValue.value {src : Source} {out : full.Parser} {x : Value} {v : Full.Access} {stop : Nat}
    (h : AccessValue src out x v stop) : ValueRel src out x v stop := by
  obtain ⟨p, rfl, rel⟩ := h
  exact ⟨v, HEq.rfl, rel⟩

theorem ChainValue.value {src : Source} {out : full.Parser} {x : Value} {v : Initial.Chain Full.Node}
    {stop : Nat} (h : ChainValue src out x v stop) : ValueRel src out x v stop := by
  obtain ⟨p, rfl, rel⟩ := h
  exact ⟨v, HEq.rfl, rel⟩

def NodeValue (src : Source) (out : full.Parser) (x : Value) (v : Full.Node) (stop : Nat) : Prop :=
  ∃ p, x = .Node p ∧ full.NodeRel src out p v stop

def ItemsValue (src : Source) (out : full.Parser) (x : Value) (v : Initial.Items Full.Node)
    (stop : Nat) : Prop :=
  ∃ p, x = .Items p ∧ full.ItemsRel src out p v stop

def DelimitedValue (src : Source) (out : full.Parser) (x : Value) (v : Full.Delimited)
    (stop : Nat) : Prop :=
  ∃ span items, x = .Delimited span items ∧ full.DelimitedRel src out span items v stop

private def resultRel (src : Source) : (kind : Initial.ResultKind) →
    full.Parser → Value → Initial.ResultKind.interpret Full.Node Full.Delimited kind → Nat → Prop
  | .node => NodeValue src
  | .items => ItemsValue src
  | .delimited => DelimitedValue src
  | _ => ValueRel src

def AtValue (src : Source) (out : full.Parser) (x : Value) (v : Full.Node) (stop : Nat) : Prop :=
  ∃ p k, x = .At p k ∧ full.AtRel src out (p, k) v stop

theorem AtValue.value {src : Source} {out : full.Parser} {x : Value}
    {v : Full.Node} {stop : Nat} (h : AtValue src out x v stop) :
    ValueRel src out x v stop := by
  obtain ⟨p, k, rfl, rel⟩ := h
  exact ⟨v, HEq.rfl, rel⟩

def CursorValue (src : Source) (pos : Nat) (out : full.Parser)
    (x : Value) (v : Full.Node) (stop : Nat) : Prop :=
  NodeValue src out x v stop ∨
    AtValue src out x v stop ∧ pos ≤ v.span.stop ∧ v.span.stop ≤ stop ∧ stop ≤ src.length

theorem CursorValue.value {src : Source} {pos : Nat} {out : full.Parser} {x : Value}
    {v : Full.Node} {stop : Nat} (h : CursorValue src pos out x v stop) :
    ValueRel src out x v stop := by
  rcases h with ⟨p, rfl, rel⟩ | ⟨atValue, _⟩
  · exact ⟨v, HEq.rfl, rel⟩
  · exact atValue.value

def ElementValue (src : Source) (pos : Nat) (out : full.Parser) (x : Value) (v : Full.Node)
    (stop : Nat) : Prop :=
  if v.kind = .omittedExpression then AtValue src out x v stop else CursorValue src pos out x v stop

theorem ElementValue.value {src : Source} {pos : Nat} {out : full.Parser} {x : Value}
    {v : Full.Node} {stop : Nat} (h : ElementValue src pos out x v stop) :
    ValueRel src out x v stop := by
  unfold ElementValue at h
  split at h
  · exact AtValue.value h
  · exact CursorValue.value h

def MembersValue (src : Source) (out : full.Parser) (x : Value) (v : Initial.Items Full.Node)
    (stop : Nat) : Prop :=
  ∃ p, x = .Items p ∧ Listed src out p v stop

theorem MembersValue.value {src : Source} {out : full.Parser} {x : Value}
    {v : Initial.Items Full.Node} {stop : Nat} (h : MembersValue src out x v stop) :
    ValueRel src out x v stop := by
  obtain ⟨p, rfl, rel⟩ := h
  exact ⟨v, HEq.rfl, rel⟩

theorem Listed.bounded {src : Source} {out : full.Parser} {items : full.Items}
    {v : Initial.Items Full.Node} {stop : Nat} (h : Listed src out items v stop)
    (bound : v.span.start ≤ src.length) : full.ItemsRel src out items v stop := by
  rcases h with normal | ⟨past, rfl, _⟩
  · exact normal
  · exact False.elim (Nat.not_lt_of_ge bound past)

def DocParameterValue (src : Source) (pos : Nat) (out : full.Parser) (x : Value)
    (v : Full.Node) (stop : Nat) : Prop :=
  CursorValue src pos out x v stop ∧
    ∃ (p : full.Parsed) (node : full.Node) («name» : Option full.NodeId) (ty : full.NodeId),
      (x = .Node p ∨ ∃ atPos, x = .At p atPos) ∧
      out.nodes.val[p.id.val]? = some node ∧ node.kind = .JsDocParameter «name» ty

def EntryRel (src : Source) (pos : Nat) :
    (owner : Rule) → full.Parser → Value → Full.Value owner → Nat → Prop
  | .module_specifier => CursorValue src pos
  | .module_reference => CursorValue src pos
  | .jsdoc_parameter => DocParameterValue src pos
  | .jsdoc_parameter_type => CursorValue src pos
  | .attribute_entry => CursorValue src pos
  | .binding_property => CursorValue src pos
  | .spread_element | .property | .argument => CursorValue src pos
  | .for_init => CursorValue src pos
  | .initializer => CursorValue src pos
  | .assignment_expression => CursorValue src pos
  | .conditional_expression => CursorValue src pos
  | .yield_expression => CursorValue src pos
  | .arrow_function | .concise_body => CursorValue src pos
  | .multiplicative | .additive | .shift | .relational | .equality | .bitwise_and
  | .bitwise_xor | .bitwise_or | .logical_and | .logical_or | .expression => CursorValue src pos
  | .postfix_type | .type_operator | .intersection_type | .union_type
  | .conditional_type | .type | .type_argument => CursorValue src pos
  | .tuple_element | .tuple_element_type | .named_tuple_member | .rest_type | .optional_type
  | .type_predicate | .asserts_predicate | .type_or_predicate | .signature_return
  | .return_annotation | .annotation | .function_type | .constructor_type => CursorValue src pos
  | .primary_type | .jsdoc_question_type | .jsdoc_non_nullable_type => CursorValue src pos
  | .remap => CursorValue src pos
  | .type_alias_body => CursorValue src pos
  | .readonly_modifier | .optional_modifier | .entity_name => ValueRel src
  | .element_access | .import_type_attributes => AtValue src
  | .optional_suffix => AccessValue src
  | .optional_chain => ChainValue src
  | .binding_element | .array_element => ElementValue src pos
  | .type_member_list => MembersValue src
  | owner => resultRel src (Initial.resultKind owner)

private theorem result_value {src : Source} {kind : Initial.ResultKind} {out : full.Parser} {x : Value}
    {v : Initial.ResultKind.interpret Full.Node Full.Delimited kind} {stop : Nat}
    (h : resultRel src kind out x v stop) : ValueRel src out x v stop := by
  cases kind
  case items =>
    obtain ⟨p, rfl, rel⟩ := h
    exact ⟨v, HEq.rfl, Or.inl rel⟩
  case node =>
    obtain ⟨p, rfl, rel⟩ := h
    exact ⟨v, HEq.rfl, rel⟩
  case delimited =>
    obtain ⟨span, items, rfl, rel⟩ := h
    exact ⟨v, HEq.rfl, rel⟩
  all_goals exact h

theorem EntryRel.value {src : Source} {pos : Nat} {owner : Rule} {out : full.Parser} {x : Value}
    {v : Full.Value owner} {stop : Nat} (h : EntryRel src pos owner out x v stop) :
    ValueRel src out x v stop := by
  unfold EntryRel at h
  split at h
  all_goals first
    | exact h
    | exact AtValue.value h
    | exact AccessValue.value h
    | exact ChainValue.value h
    | exact ElementValue.value h
    | exact MembersValue.value h
    | exact CursorValue.value h.1
    | exact CursorValue.value h
    | exact result_value h

theorem StagePost.value {src : Source} {pos : Nat} {owner : Rule} {s out : full.Parser} {reply}
    {a : Initial.Reply (Full.Value owner)} (post : StagePost (EntryRel src pos owner) s reply out a) :
    StagePost (ValueRel src) s reply out a := by
  refine ⟨post.1, ?_⟩
  have result := post.2
  cases reply with
  | Err err => cases err <;> exact result
  | Ok x =>
    obtain ⟨v, stop, tr, hit, rel, tokens⟩ := result
    exact ⟨v, stop, tr, hit, rel.value, tokens⟩

private abbrev ParsedResult (A : Type) := core.result.Result A error.ParseError
private abbrev StageResult := Result (core.result.Result Value StageError × full.Parser)

private def liftResult {A : Type}
    (wrap : ParsedResult A → Result (core.result.Result Value StageError))
    (m : Result (ParsedResult A × full.Parser)) : StageResult := do
  let (r, out) ← m
  let v ← wrap r
  ok (v, out)

private theorem liftResult_spec {A B : Type} {s : full.Parser}
    {target : full.Parser → Value → B → Nat → Prop}
    {rel : full.Parser → A → B → Nat → Prop} {answer : Initial.Reply B}
    {wrap : ParsedResult A → Result (core.result.Result Value StageError)}
    {m : Result (ParsedResult A × full.Parser)}
    (tag : A → Value) (success : ∀ a, wrap (.Ok a) = ok (.Ok (tag a)))
    (failure : ∀ e, wrap (.Err e) = ok (.Err (.Parse e)))
    (embed : ∀ t a b stop, rel t a b stop → target t (tag a) b stop)
    (h : m ⦃ r out => full.Post rel s r out answer ⦄) :
    liftResult wrap m ⦃ r out => StagePost target s r out answer ⦄ := by
  unfold liftResult
  apply WP.spec_bind h
  rintro ⟨r, out⟩ ⟨ext, post⟩
  cases r with
  | Err e =>
    simp [failure]
    exact ⟨ext, post⟩
  | Ok p =>
    simp [success]
    obtain ⟨n, stop, tr, hit, relation, tokens⟩ := post
    exact ⟨ext, n, stop, tr, hit, embed out p n stop relation, tokens⟩

private abbrev liftNode := liftResult node_result
private abbrev liftItems := liftResult items_result
private abbrev liftAt := liftResult at_result
private abbrev liftTerminator := liftResult terminator_result

private theorem liftNode_spec {src : Source} {s : full.Parser}
    {m : Result (ParsedResult full.Parsed × full.Parser)}
    {answer : Initial.Reply Full.Node} (h : m ⦃ r out => full.NodePost src s r out answer ⦄) :
    liftNode m ⦃ r out => StagePost (NodeValue src) s r out answer ⦄ :=
  liftResult_spec (target := NodeValue src) .Node (fun _ => rfl) (fun _ => rfl)
    (fun _ p _ _ rel => ⟨p, rfl, rel⟩) h

private theorem liftItems_spec {src : Source} {s : full.Parser}
    {m : Result (ParsedResult full.Items × full.Parser)}
    {answer : Initial.Reply (Initial.Items Full.Node)} (h : m ⦃ r out => full.ItemsPost src s r out answer ⦄) :
    liftItems m ⦃ r out => StagePost (ItemsValue src) s r out answer ⦄ :=
  liftResult_spec (target := ItemsValue src) .Items (fun _ => rfl) (fun _ => rfl)
    (fun _ p _ _ rel => ⟨p, rfl, rel⟩) h

private theorem liftAt_spec {src : Source} {s : full.Parser}
    {m : Result (ParsedResult (full.Parsed × Usize) × full.Parser)}
    {answer : Initial.Reply Full.Node} (h : m ⦃ r out => full.AtPost src s r out answer ⦄) :
    liftAt m ⦃ r out => StagePost (ValueRel src) s r out answer ⦄ :=
  liftResult_spec (target := ValueRel src) (fun p => .At p.1 p.2)
    (fun p => by cases p; rfl) (fun _ => rfl)
    (fun _ _ n _ rel => ⟨n, HEq.rfl, rel⟩) h

private theorem liftTerminator_spec {src : Source} {s : full.Parser}
    {m : Result (ParsedResult terminator.Terminator × full.Parser)}
    {answer : Initial.Reply Initial.Terminator} (h : m ⦃ r out => terminator.TermPost s r out answer ⦄) :
    liftTerminator m ⦃ r out => StagePost (ValueRel src) s r out answer ⦄ :=
  liftResult_spec (target := ValueRel src) .Terminator (fun _ => rfl) (fun _ => rfl)
    (fun _ _ t _ rel => ⟨t, HEq.rfl, rel⟩) h

private def deferred (s : full.Parser) (q : full.Request) (d : rule.Rule) : StageResult := do
  let r ← unavailable d q.depth
  ok (r, s)

private theorem deferred_spec (src : Full.Read.Input) (s : full.Parser) (q : full.Request)
    (d : rule.Rule) (ctx : Initial.Context) (h : s.log.Valid)
    (off : Full.available (rule.decode d) ≠ true) :
    deferred s q d ⦃ r out => StagePost (EntryRel src.bytes q.pos.val (rule.decode d)) s r out
      (Full.Read.run Full.stage src q.depth.val (rule.decode d) ctx q.pos.val) ⦄ := by
  rw [Full.Read.run_stage, ite_eq_right off]
  unfold deferred unavailable
  by_cases hz : q.depth = 0#usize
  · have zero : q.depth.val = 0 := by scalar_tac
    simp only [ite_eq_left hz, ite_eq_left zero, Std.bind_ok, WP.spec_ok]
    exact ⟨full.Extends.refl h, rfl⟩
  · have positive : q.depth.val ≠ 0 := by scalar_tac
    simp only [ite_eq_right hz, ite_eq_right positive, Std.bind_ok, WP.spec_ok]
    exact ⟨full.Extends.refl h, rfl, rfl⟩

private def route (src : reader.Input) (s : full.Parser) (q : full.Request) (d : rule.Rule) :
    Rule → StageResult
  | .binding_identifier => liftNode (primary.read_binding_identifier src s q)
  | .property_identifier => liftNode (primary.read_property_identifier src s q)
  | .label_identifier => liftNode (primary.read_label_identifier src s q)
  | .identifier_reference => liftNode (primary.read_identifier_reference src s q)
  | .this_expression => liftNode (primary.read_this_expression src s q)
  | .super_keyword => liftNode (primary.read_super_keyword src s q)
  | .private_name => liftNode (primary.read_private_name src s q)
  | .literal => liftNode (primary.read_literal src s q)
  | .super_expression => liftNode (keyword_head.read_super_expression src s q)
  | .import_head => liftNode (keyword_head.read_import_head src s q)
  | .identifier_or_keyword => liftNode (keyword_head.read_identifier_or_keyword src s q)
  | .meta_property => liftNode (keyword_head.read_meta_property src s q)
  | .empty_statement => liftNode (punctuation.read_empty_statement src s q)
  | .semicolon_element => liftNode (punctuation.read_semicolon_element src s q)
  | .rest_binding => liftNode (punctuation.read_rest_binding src s q)
  | .rest_parameter => liftNode (punctuation.read_rest_parameter src s q)
  | .jsdoc_all_type => liftNode (punctuation.read_jsdoc_all_type src s q)
  | .definite_assignment => liftNode (punctuation.read_definite_assignment src s q)
  | .assignment_operator => liftNode (punctuation.read_assignment_operator src s q)
  | .automatic_semicolon => liftTerminator (terminator.read_automatic_semicolon src s q)
  | .for_separator => liftTerminator (terminator.read_for_separator src s q)
  | .terminator => liftTerminator (terminator.read_terminator src s q)
  | .do_while_terminator => liftTerminator (terminator.read_do_while_terminator src s q)
  | .type_member_terminator => liftTerminator (terminator.read_type_member_terminator src s q)
  | .module_export_name => liftNode (named.read_module_export_name src s q)
  | .namespace_segment => liftNode (named.read_namespace_segment src s q)
  | .single_parameter => liftNode (named.read_single_parameter src s q)
  | .property_access => liftNode (named.read_property_access src s q)
  | .this_type => liftNode (type_word.read_this_type src s q)
  | .async_arrow_head => liftNode (type_word.read_async_arrow_head src s q)
  | .keyword_type => liftNode (type_word.read_keyword_type src s q)
  | .namespace_import => liftNode (namespace_word.read_namespace_import src s q)
  | .namespace_export => liftNode (namespace_word.read_namespace_export src s q)
  | .readonly_modifier => liftAt (signed.read_readonly_modifier src s q)
  | .optional_modifier => liftAt (signed.read_optional_modifier src s q)
  | .jsdoc_namepath_type => liftNode (jsdoc_path.read_jsdoc_namepath_type src s q)
  | .literal_type => liftNode (literal_type.read_literal_type src s q)
  | .jsx_opening_fragment => liftNode (jsx_delimiter.read_jsx_opening_fragment src s q)
  | .jsx_closing_fragment => liftNode (jsx_delimiter.read_jsx_closing_fragment src s q)
  | .jsx_namespaced_name => liftNode (jsx_word.read_jsx_namespaced_name src s q)
  | .jsx_attribute_name => liftNode (jsx_word.read_jsx_attribute_name src s q)
  | .modifier => liftNode (modifier.read_modifier src s q)
  | .qualified_name => liftNode (qualified.read_qualified_name src s q)
  | .break_statement => liftNode (jump.read_break_statement src s q)
  | .continue_statement => liftNode (jump.read_continue_statement src s q)
  | .debugger_statement => liftNode (jump.read_debugger_statement src s q)
  | .namespace_export_declaration => liftNode (export_namespace.read_namespace_export_declaration src s q)
  | .jsx_member_name => liftNode (jsx_member.read_jsx_member_name src s q)
  | .jsx_tag_name => liftNode (jsx_member.read_jsx_tag_name src s q)
  | .jsx_closing_element => liftNode (jsx_member.read_jsx_closing_element src s q)
  | .entity_name => liftAt (entity.read_entity_name src s q)
  | .import_specifier => liftNode (specifier.read_import_specifier src s q)
  | .export_specifier => liftNode (specifier.read_export_specifier src s q)
  | .named_imports => liftNode (named_list.read_named_imports src s q)
  | .named_exports => liftNode (named_list.read_named_exports src s q)
  | .named_bindings => liftNode (clause.read_named_bindings src s q)
  | .export_clause => liftNode (clause.read_export_clause src s q)
  | .import_clause => liftNode (clause.read_import_clause src s q)
  | .modifier_list => liftItems (modifier_list.read_modifier_list src s q)
  | _ => deferred s q d

private theorem read_rule_eq (src : reader.Input) (s : full.Parser) (q : full.Request) (d : rule.Rule) :
    read_rule src s q d =
      if Full.available (rule.decode d) then route src s q d (rule.decode d) else deferred s q d := by
  cases d <;> rename_i x <;> cases x <;> rfl

private theorem route_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (d : rule.Rule)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (r : Rule) (ha : Full.available r = true) :
    route src s q d r ⦃ v out => StagePost (EntryRel (specSource src.src) q.pos.val r) s v out
      (Full.Read.run Full.grammar src.spec q.depth.val r ctx q.pos.val) ⦄ := by
  unfold Full.available at ha
  split at ha
  · exact liftNode_spec (primary.read_binding_identifier_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (primary.read_property_identifier_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (primary.read_label_identifier_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (primary.read_identifier_reference_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (primary.read_private_name_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (primary.read_this_expression_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (primary.read_super_keyword_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (primary.read_literal_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (keyword_head.read_super_expression_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (keyword_head.read_import_head_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (keyword_head.read_identifier_or_keyword_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (keyword_head.read_meta_property_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (punctuation.read_empty_statement_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (punctuation.read_semicolon_element_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (punctuation.read_rest_binding_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (punctuation.read_rest_parameter_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (punctuation.read_definite_assignment_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (punctuation.read_jsdoc_all_type_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (punctuation.read_assignment_operator_spec src s q ctx hm hc h h32)
  · exact liftTerminator_spec (terminator.read_automatic_semicolon_spec src s q ctx hm h)
  · exact liftTerminator_spec (terminator.read_for_separator_spec src s q ctx hm h)
  · exact liftTerminator_spec (terminator.read_terminator_spec src s q ctx hm h)
  · exact liftTerminator_spec (terminator.read_do_while_terminator_spec src s q ctx hm h)
  · exact liftTerminator_spec (terminator.read_type_member_terminator_spec src s q ctx hm h)
  · exact liftNode_spec (named.read_module_export_name_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (named.read_namespace_segment_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (named.read_single_parameter_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (named.read_property_access_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (type_word.read_this_type_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (type_word.read_async_arrow_head_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (type_word.read_keyword_type_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (namespace_word.read_namespace_import_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (namespace_word.read_namespace_export_spec src s q ctx hm hc h h32)
  · exact liftAt_spec (signed.read_readonly_modifier_spec src s q ctx hm hc h h32)
  · exact liftAt_spec (signed.read_optional_modifier_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (jsdoc_path.read_jsdoc_namepath_type_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (literal_type.read_literal_type_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (jsx_delimiter.read_jsx_opening_fragment_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (jsx_delimiter.read_jsx_closing_fragment_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (jsx_word.read_jsx_namespaced_name_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (jsx_word.read_jsx_attribute_name_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (modifier.read_modifier_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (qualified.read_qualified_name_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (jump.read_break_statement_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (jump.read_continue_statement_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (jump.read_debugger_statement_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (export_namespace.read_namespace_export_declaration_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (jsx_member.read_jsx_member_name_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (jsx_member.read_jsx_tag_name_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (jsx_member.read_jsx_closing_element_spec src s q ctx hm hc h h32)
  · exact liftAt_spec (entity.read_entity_name_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (specifier.read_import_specifier_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (specifier.read_export_specifier_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (named_list.read_named_imports_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (named_list.read_named_exports_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (clause.read_named_bindings_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (clause.read_export_clause_spec src s q ctx hm hc h h32)
  · exact liftNode_spec (clause.read_import_clause_spec src s q ctx hm hc h h32)
  · exact liftItems_spec (modifier_list.read_modifier_list_spec src s q ctx hm hc h h32)
  · contradiction

theorem read_rule_entry_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (d : rule.Rule)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_rule src s q d ⦃ r out => StagePost (EntryRel (specSource src.src) q.pos.val (rule.decode d)) s r out
      (Full.Read.run Full.stage src.spec q.depth.val (rule.decode d) ctx q.pos.val) ⦄ := by
  rw [read_rule_eq]
  by_cases ha : Full.available (rule.decode d) = true
  · rw [ite_eq_left ha, Full.Read.run_stage_available _ _ _ ha]
    exact route_spec src s q d ctx hm hc h h32 _ ha
  · rw [ite_eq_right ha]
    exact deferred_spec src.spec s q d ctx h ha

theorem read_rule_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (d : rule.Rule)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_rule src s q d ⦃ r out => StagePost (ValueRel (specSource src.src)) s r out
      (Full.Read.run Full.stage src.spec q.depth.val (rule.decode d) ctx q.pos.val) ⦄ := by
  apply WP.spec_mono (read_rule_entry_spec src s q d ctx hm hc h h32)
  rintro ⟨r, out⟩ post
  exact post.value

theorem parse_rule_entry_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (d : rule.Rule)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_rule src s q d ⦃ r out => StagePost (EntryRel (specSource src) q.pos.val (rule.decode d)) s r out
      (Initial.run Full.stage (specSource src) q.depth.val (rule.decode d) ctx q.pos.val) ⦄ := by
  rw [parse_rule]
  simpa only [reader.Input.run_plain] using
    read_rule_entry_spec ⟨src, none, none, none⟩ s q d ctx hm hc h h32

theorem parse_rule_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (d : rule.Rule)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_rule src s q d ⦃ r out => StagePost (ValueRel (specSource src)) s r out
      (Initial.run Full.stage (specSource src) q.depth.val (rule.decode d) ctx q.pos.val) ⦄ := by
  apply WP.spec_mono (parse_rule_entry_spec src s q d ctx hm hc h h32)
  rintro ⟨r, out⟩ post
  exact post.value

end seedbed_typescript.parser.dispatch
