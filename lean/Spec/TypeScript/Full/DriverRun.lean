import Spec.TypeScript.Full.AssignmentRun
import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadProgress
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.YieldRun
import Spec.TypeScript.Full.BindingEval

namespace Spec.TypeScript.Full

open Initial

def driverRules : Rule → Bool
  | .initializer | .assignment_expression | .yield_expression => true
  | .binding_name | .statement | .function_body | .auto_accessor | .iteration_statement
  | .module_declaration | .tuple_element_type => true
  | .ambient_module | .global_augmentation => true
  | .namespace_body | .module_block => true
  | .optional_type | .rest_type | .named_tuple_member | .tuple_element => true
  | .variable_statement => true
  | .declaration_list | .using_declaration | .await_using_declaration => true
  | .variable_declaration => true
  | .binding_element => true
  | .array_binding_pattern | .object_binding_pattern => true
  | .computed_name | .property_name | .binding_property => true
  | .multiplicative => true
  | .additive => true
  | .shift => true
  | .equality => true
  | .bitwise_and => true
  | .bitwise_xor => true
  | .bitwise_or => true
  | .logical_and => true
  | .logical_or => true
  | .expression => true
  | .template_expression => true
  | .tagged_template => true
  | .template_literal_type => true
  | .template_span => true
  | .tagged_template_span => true
  | .template_type_span => true
  | .spread_element => true
  | .array_element => true
  | .argument => true
  | .array_elements => true
  | .array_literal => true
  | .tuple_type => true
  | .type_member => true
  | .type_literal => true
  | .object_literal => true
  | .new_expression => true
  | .mapped_type => true
  | .mapped_type_parameter => true
  | .remap => true
  | .primary_expression => true
  | .named_signature => true
  | .parenthesized_type => true
  | .primary_type => true
  | .type_alias_declaration => true
  | .type_alias_body => true
  | .jsdoc_function_type => true
  | .jsdoc_parameters => true
  | .jsdoc_parameter => true
  | .jsdoc_parameter_type => true
  | .enum_member => true
  | .enum_declaration => true
  | .return_statement | .throw_statement | .expression_statement | .if_statement => true
  | .with_statement | .labelled_statement => true
  | .while_statement | .do_statement => true
  | .for_binding | .for_init => true
  | .for_statement => true
  | .case_clause | .default_clause | .case_block | .switch_statement => true
  | .catch_clause | .finally_clause | .try_statement => true
  | .exported_declaration => true
  | .file => true
  | .declaration | .statement_list_item | .statement_list | .block => true
  | .jsx_element | .jsx_fragment | .jsx_opening_element | .jsx_self_closing_element => true
  | .jsx_child | .jsx_children | .jsx_attribute | .jsx_attributes | .jsx_attribute_value => true
  | .jsx_expression | .jsx_spread_attribute | .jsx_spread_child => true
  | .type_reference => true
  | .type_query => true
  | .static_block | .constructor_declaration => true
  | .class_body | .class_expression | .class_declaration => true
  | .property_declaration | .class_element => true
  | .get_accessor | .set_accessor | .method_declaration => true
  | .property => true
  | .property_list => true
  | .arguments => true
  | .element_access => true
  | .type_argument => true
  | .type_arguments => true
  | .type_arguments_in_expression => true
  | .optional_chain => true
  | .optional_suffix => true
  | .member_expression => true
  | .left_hand_side => true
  | .update_expression => true
  | .await_expression => true
  | .type_assertion => true
  | .unary_expression => true
  | .exponentiation_expression => true
  | .relational => true
  | .conditional_expression => true
  | .arrow_function => true
  | .concise_body => true
  | .annotation => true
  | .parameter => true
  | .this_parameter => true
  | .type_or_predicate => true
  | .assert_clause => true
  | .module_attributes => true
  | .module_specifier => true
  | .export_assignment => true
  | .export_default => true
  | .external_module_reference => true
  | .module_reference => true
  | .import_equals_declaration => true
  | .import_declaration => true
  | .export_declaration => true
  | .attribute_entry => true
  | .import_attributes => true
  | .import_type_attributes => true
  | .import_type_body => true
  | .import_type => true
  | .type_predicate => true
  | .asserts_predicate => true
  | .signature_return => true
  | .return_annotation => true
  | .decorator_expression => true
  | .decorator => true
  | .decorator_list => true
  | .type_member_list => true
  | .parameter_list => true
  | .parenthesized_head => true
  | .type_parameter => true
  | .type_parameters => true
  | .generic_arrow_head => true
  | .function_type => true
  | .type_operator => true
  | .jsdoc_question_type => true
  | .jsdoc_non_nullable_type => true
  | .index_signature => true
  | .index_parameters => true
  | .call_signature => true
  | .accessor_signature => true
  | .function_expression | .function_declaration => true
  | .constructor_type => true
  | .conditional_type => true
  | .type => true
  | .intersection_type => true
  | .union_type => true
  | .heritage_element => true
  | .heritage_clause => true
  | .interface_declaration => true
  | .infer_type => true
  | .postfix_type => true
  | _ => false

variable {extra : Rule → Bool} {src : Source} {ctx : Context} {pos d : Nat}
  {entry : Option Nat} {call : Call Value}

def afterYieldReply (pos d : Nat) (first : Reply Node) : Reply Node :=
  choiceReply (markReply .assignment_expression "yield" pos first)
    (if d = 0 then .fail .exhausted else .fail (.pending .arrow_function))

theorem afterYieldReply_committed (first : Reply Node) :
    afterYieldReply pos d first ≠ .fail .miss := by
  cases first with
  | hit => simp [afterYieldReply, markReply, choiceReply]
  | fail why =>
    cases why <;> cases d <;> simp [afterYieldReply, markReply, choiceReply]

private theorem assignment_entry (entry : Option Nat) :
    assignmentExpression.inJSDoc entry =
      .choice (.tag ⟨"yield", by decide⟩ (.ref .yield_expression))
        (.choice (.tag ⟨"arrow", by decide⟩ (.ref .arrow_function))
          (assignmentFallback.inJSDoc entry)) := by
  cases entry <;> rfl

theorem runFrom_incremental_assignment (d : Nat)
    (ha : extra .assignment_expression = true) (off : extra .arrow_function = false) :
    runFrom (incremental extra) src (d + 1) entry .assignment_expression ctx pos =
      afterYieldReply pos d (runFrom (incremental extra) src d entry .yield_expression ctx pos) := by
  have keep : jsdocEntry entry .assignment_expression pos = entry := by cases entry <;> rfl
  rw [incremental_step (body := assignmentExpression) ha rfl, keep, assignment_entry,
    eval_choice, eval_tag, ite_eq_left (by rfl), eval_ref, eval_choice, eval_tag,
    ite_eq_left (by rfl), eval_ref, incremental_pending (r := .arrow_function) rfl off]
  cases d <;> rfl

theorem incremental_assignment_committed (ha : extra .assignment_expression = true)
    (off : extra .arrow_function = false) :
    runFrom (incremental extra) src d entry .assignment_expression ctx pos ≠ .fail .miss := by
  cases d with
  | zero => simp
  | succ d =>
    rw [runFrom_incremental_assignment d ha off]
    exact afterYieldReply_committed _

theorem incremental_assignment_pending (d : Nat)
    (ha : extra .assignment_expression = true) (hy : extra .yield_expression = false) :
    runFrom (incremental extra) src (d + 1) entry .assignment_expression ctx pos =
      if d = 0 then .fail .exhausted else .fail (.pending .yield_expression) := by
  have keep : jsdocEntry entry .assignment_expression pos = entry := by cases entry <;> rfl
  rw [incremental_step (body := assignmentExpression) ha rfl, keep, assignment_entry,
    eval_choice, eval_tag, ite_eq_left (by rfl), eval_ref, incremental_pending rfl hy]
  cases d <;> rfl

private theorem initializer_entry (entry : Option Nat) :
    initializer.inJSDoc entry =
      .tag ⟨"equal", by decide⟩ (.map Prod.snd
        (.seq ((tok .equal : Body .initializer Token).inJSDoc entry)
          (.cut (.within .freshAssignment
            (.choice (missingInitializer.inJSDoc entry)
              (.choice (.ref .assignment_expression)
                ((missingExpression : Body .initializer Node).inJSDoc entry))))))) := by
  cases entry <;> rfl

private theorem eval_second_read (a : Body .initializer Token) (b : Body .initializer Node) :
    Doc.eval entry src call ctx pos (.map Prod.snd (.seq a b)) =
      bindReply (Doc.eval entry src call ctx pos a) (fun _ q => Doc.eval entry src call ctx q b) := by
  rw [Doc.eval, Doc.eval]
  cases Doc.eval entry src call ctx pos a with
  | fail => rfl
  | hit _ q =>
    dsimp only [bindReply]
    cases Doc.eval entry src call ctx q b <;> rfl

private theorem eval_second (a : Body .initializer Token) (b : Body .initializer Node) :
    eval src call ctx pos (.map Prod.snd (.seq a b)) =
      bindReply (eval src call ctx pos a) (fun _ q => eval src call ctx q b) := by
  simpa only [Doc.eval_plain] using eval_second_read (src := src) (entry := none)
    (call := call) (ctx := ctx) (pos := pos) a b

private theorem committed_target {a b c : Reply Node} (hb : b ≠ .fail .miss) :
    cutReply pos (choiceReply a (choiceReply b c)) = choiceReply a b := by
  cases a with
  | hit => rfl
  | fail e =>
    cases e <;> try rfl
    cases b with
    | hit => rfl
    | fail why => cases why <;> first | rfl | exact False.elim (hb rfl)

theorem runFrom_incremental_initializer (d : Nat)
    (hi : extra .initializer = true) (ha : extra .assignment_expression = true)
    (off : extra .arrow_function = false) :
    runFrom (incremental extra) src (d + 1) entry .initializer ctx pos =
      markReply .initializer "equal" pos (bindReply
        (eval src (runFrom (incremental extra) src d entry) ctx pos
          ((tok .equal : Body .initializer Token).inJSDoc entry))
        (fun _ q => choiceReply
          (eval src (runFrom (incremental extra) src d entry) (ctx.enter .freshAssignment) q
            (missingInitializer.inJSDoc entry))
          (runFrom (incremental extra) src d entry .assignment_expression
            (ctx.enter .freshAssignment) q))) := by
  have keep : jsdocEntry entry .initializer pos = entry := by cases entry <;> rfl
  rw [incremental_step (body := initializer) hi rfl, keep, initializer_entry,
    eval_tag, ite_eq_left (by rfl), eval_second]
  apply congrArg (markReply .initializer "equal" pos)
  apply congrArg (bindReply _)
  funext _ q
  rw [eval_cut, eval_within, eval_choice, eval_choice, eval_ref]
  exact committed_target (incremental_assignment_committed ha off)

def initializerTargetReply (src : Read.Input) (ctx : Context) (pos : Nat)
    (child : Reply Node) : Reply Node :=
  if ctx.flags.typeProbe then
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | .error e => .fail (.lexical e)
    | .ok t =>
      if t.kind ∈ [TokenKind.comma, .rightParen, .rightBracket, .rightBrace] then
        .hit (Node.inContext ctx ⟨pos, pos⟩ .identifier (.derived .nil)) pos {}
      else child
  else child

private theorem plain_target {src : Read.Input} (hc : call .assignment_expression ctx pos ≠ .fail .miss) :
    choiceReply (Doc.eval src.entry src.bytes call ctx pos missingInitializer) (call .assignment_expression ctx pos) =
      initializerTargetReply src ctx pos (call .assignment_expression ctx pos) := by
  have skip : choiceReply (call .assignment_expression ctx pos)
      (Doc.eval src.entry src.bytes call ctx pos (missingExpression (r := .initializer))) =
      call .assignment_expression ctx pos := by
    cases h : call .assignment_expression ctx pos with
    | hit => rfl
    | fail e => cases e <;> first | rfl | exact False.elim (hc h)
  have reduce : Doc.eval src.entry src.bytes call ctx pos initializerTarget =
      choiceReply (Doc.eval src.entry src.bytes call ctx pos missingInitializer) (call .assignment_expression ctx pos) := by
    rw [initializerTarget, Doc.eval_choice, Doc.eval_choice, Doc.eval_ref, skip]
  rw [← reduce, initializerTargetReply]
  cases hp : ctx.flags.typeProbe with
  | false => rw [initializerTarget_strict (src := src) hp, skip]; rfl
  | true => rw [initializerTarget_probe (src := src) hp, skip]; rfl

def initializerFinish (pos : Nat) (equal : Token) (body : Reply Node) : Reply Node :=
  markReply .initializer "equal" pos (prependReply { tokens := [equal] } body)

def initializerReply (src : Read.Input) (ctx : Context) (pos : Nat)
    (assignment : Nat → Reply Node) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .equal then
      initializerFinish pos t
        (initializerTargetReply src (ctx.enter .freshAssignment) t.span.stop (assignment t.span.stop))
    else .fail .miss

private theorem plain_initializer {src : Read.Input}
    (hc : ∀ p, call .assignment_expression (ctx.enter .freshAssignment) p ≠ .fail .miss) :
    markReply .initializer "equal" pos (bindReply
      (Doc.eval src.entry src.bytes call ctx pos (tok .equal : Body .initializer Token))
      (fun _ q => choiceReply
        (Doc.eval src.entry src.bytes call (ctx.enter .freshAssignment) q missingInitializer)
        (call .assignment_expression (ctx.enter .freshAssignment) q))) =
      initializerReply src ctx pos (call .assignment_expression (ctx.enter .freshAssignment)) := by
  rw [initializerReply, tok, Doc.eval]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .equal
    · have htok : t.kind = .equal ∧ t.kind ≠ .eof := ⟨hk, by rw [hk]; decide⟩
      simp only [ite_eq_left htok, ite_eq_left hk, bindReply]
      rw [plain_target (src := src) (hc _)]
      cases initializerTargetReply src (ctx.enter .freshAssignment) t.span.stop
        (call .assignment_expression (ctx.enter .freshAssignment) t.span.stop) <;> rfl
    · simp [hk, markReply, bindReply]

theorem run_incremental_initializer {src : Read.Input} (d : Nat)
    (hi : extra .initializer = true) (ha : extra .assignment_expression = true)
    (off : extra .arrow_function = false) :
    Read.run (incremental extra) src (d + 1) .initializer ctx pos =
      initializerReply src ctx pos
        (Read.run (incremental extra) src d .assignment_expression (ctx.enter .freshAssignment)) := by
  have committed : ∀ p, Read.run (incremental extra) src d .assignment_expression
      (ctx.enter .freshAssignment) p ≠ .fail .miss := by
    intro p
    cases d with
    | zero => intro miss; cases miss
    | succ d =>
      rw [run_incremental_assignment_expression d ha,
        Read.incremental_pending (r := .arrow_function) rfl off]
      have h := afterYieldReply_committed (pos := p) (d := d)
        (Read.run (incremental extra) src d .yield_expression (ctx.enter .freshAssignment) p)
      cases d <;> exact h
  rw [Read.incremental_step (body := initializer) hi rfl (by decide), Read.eval, initializer,
    Doc.eval_tag, ite_eq_left (by rfl), eval_second_read,
    ← plain_initializer (src := src) (ctx := ctx)
      (call := Read.run (incremental extra) src d) committed]
  apply congrArg (markReply .initializer "equal" pos)
  apply congrArg (bindReply _)
  funext _ q
  rw [Doc.eval_cut, Doc.eval_within, initializerTarget, Doc.eval_choice, Doc.eval_choice, Doc.eval_ref]
  exact committed_target (committed q)

theorem initializerFinish_pending (equal : Token) (r : Rule) :
    initializerFinish pos equal (.fail (.pending r)) = .fail (.pending r) := rfl

theorem incremental_initializer_rollback {src : Read.Input} {equal : Token} {r : Rule}
    (hi : extra .initializer = true) (ha : extra .assignment_expression = true)
    (off : extra .arrow_function = false)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok equal) (hk : equal.kind = .equal)
    (takeChild : ctx.flags.typeProbe = false ∨
      ∃ next, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes equal.span.stop .normal = .ok next ∧
        next.kind ∉ [TokenKind.comma, .rightParen, .rightBracket, .rightBrace])
    (child : Read.run (incremental extra) src d .assignment_expression
      (ctx.enter .freshAssignment) equal.span.stop = .fail (.pending r)) :
    Read.run (incremental extra) src (d + 1) .initializer ctx pos = .fail (.pending r) := by
  rw [run_incremental_initializer d hi ha off, initializerReply, hs]
  simp only [hk, ↓reduceIte, child, initializerTargetReply, Context.enter_mode,
    show (ctx.enter .freshAssignment).flags.typeProbe = ctx.flags.typeProbe by rfl]
  rcases takeChild with strict | ⟨next, hn, outside⟩
  · simp [strict, initializerFinish_pending]
  · simp only [hn, ite_eq_right outside, ite_self, initializerFinish_pending]

namespace DriverRunExamples

private def initResult (text : String) (d : Nat) (ctx : Context := .root .ts) : Reply Node :=
  run (incremental driverRules) (ascii text) d .initializer ctx 0

example : (match initResult " =  ]" 1 ((Context.root .tsx).enter .typeProbe) with
    | .hit n 2 tr => n.kind == .identifier && n.span == ⟨2, 2⟩ &&
        tr.tokens.map Token.kind == [.equal] && tr.marks == [⟨.initializer, "equal", 0, 2⟩]
    | _ => false) = true := by decide +kernel

example : (match initResult "= /*" 2, initResult "= /*" 3 with
    | .fail .exhausted, .fail (.lexical ⟨.unterminatedComment, 4⟩) => true
    | _, _ => false) = true := by decide +kernel

example : (match initResult "= ]" 24,
    initResult "= /*" 1 ((Context.root .ts).enter .typeProbe) with
    | .fail (.syntaxError 2), .fail (.lexical _) => true
    | _, _ => false) = true := by decide +kernel

private def beforeDeclarations : Rule → Bool
  | .exported_declaration => false
  | r => driverRules r

example : (match run (incremental beforeDeclarations) (ascii "= x=>{class C{}}") 16
    .initializer (.root .ts) 0 with
    | .fail (.pending .exported_declaration) => true
    | _ => false) = true := by decide +kernel

example : (match initResult "= x=>{class C{}}" 32 with
    | .hit n 16 tr => n.kind == .arrowFunction && n.span == ⟨2, 16⟩ &&
      tr.tokens.map Token.kind == [.equal, .identifier, .arrow, .leftBrace, .kwClass,
        .identifier, .leftBrace, .rightBrace, .rightBrace] &&
      tr.marks.contains ⟨.class_declaration, "class", 6, 15⟩ &&
      tr.marks.contains ⟨.initializer, "equal", 0, 16⟩
    | _ => false) = true := by decide +kernel

private def generator (d : Nat) : Reply Node :=
  run (incremental driverRules) (ascii " yield* yield;") d .assignment_expression
    ((Context.root .ts).enter (.functionBody .generator)) 0

example : (match generator 4, generator 3 with
    | .hit n 13 tr, .fail .exhausted =>
      n.kind == .yieldExpression && n.span == ⟨1, 13⟩ &&
      tr.tokens.map Token.kind == [.kwYield, .star, .kwYield] &&
      tr.marks.map Mark.rule == [.assignment_expression, .yield_expression,
        .assignment_expression, .yield_expression]
    | _, _ => false) = true := by decide +kernel

end DriverRunExamples

end Spec.TypeScript.Full
