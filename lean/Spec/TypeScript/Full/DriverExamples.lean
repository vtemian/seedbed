import Spec.TypeScript.Full.DriverRun
import Spec.TypeScript.Full.IncrementalGrowth

namespace Spec.TypeScript.Full.DriverExamples

private def beforeNames (r : Rule) : Bool :=
  driverRules r && r != .binding_name && r != .binding_element &&
    r != .array_binding_pattern && r != .object_binding_pattern && r != .binding_property
private def names (r : Rule) : Bool := beforeNames r || r == .binding_name
private def arrays (r : Rule) : Bool := names r || r == .array_binding_pattern
private def patterns (r : Rule) : Bool :=
  arrays r || r == .binding_element || r == .object_binding_pattern

private def binding (mask : Rule → Bool) (text : String) : Initial.Reply Node :=
  Initial.run (incremental mask) (Initial.ascii text) 6 .binding_name (.root .tsx) 0

private def probe (mask : Rule → Bool) (text : String) : Initial.Reply (Option Unit) :=
  let src := Initial.ascii text
  let test : Body .expression Unit := .negative (.ref .binding_name)
  Initial.eval src (Initial.run (incremental mask) src 6) (.root .tsx) 0 (Initial.opt test)

example : probe beforeNames "x" = .fail (.pending .binding_name) := by decide +kernel
example : probe driverRules "x" = .hit none 0 {} := by decide +kernel
example : probe names "x" = .hit none 0 {} := by decide +kernel
example : probe names "{}" = .fail (.pending .array_binding_pattern) := by decide +kernel
example : probe arrays "{}" = .fail (.pending .object_binding_pattern) := by decide +kernel
example : probe arrays "[x]" = .fail (.pending .binding_element) := by decide +kernel
example : probe patterns "[x]" = .hit none 0 {} := by decide +kernel
example : probe patterns "!" = .hit (some ()) 0 {} := by decide +kernel

private theorem ordinary : (match binding names " x" with
    | .hit n 2 tr => n.kind == .identifier && n.span == ⟨1, 2⟩ &&
      tr.tokens.map Token.kind == [.identifier] &&
      tr.marks == [⟨.binding_name, "identifier", 0, 2⟩, ⟨.binding_identifier, "name", 0, 2⟩]
    | _ => false) = true := by decide +kernel

private theorem settled (r : Rule) : binding names " x" ≠ .fail (.pending r) := by
  intro pending
  have h := ordinary
  rw [pending] at h
  contradiction

example : binding names " x" = binding arrays " x" := by
  unfold binding
  exact incremental_growth (small := names) (large := arrays) (r := .binding_name)
    (fun _ h => Bool.or_eq_true_iff.mpr (.inl h)) settled

example : binding names " x" =
    Initial.run grammar (Initial.ascii " x") 6 .binding_name (.root .tsx) 0 :=
  incremental_full (small := names) (r := .binding_name) settled

private def statementAt (text : String) (d : Nat) : Initial.Reply Node :=
  Initial.run (incremental driverRules) (Initial.ascii text) d .statement (.root .ts) 0

example : (match statementAt ";" 1, statementAt "break;" 2 with
    | .fail .exhausted, .fail .exhausted => true
    | _, _ => false) = true := by decide +kernel

example : (match statementAt " ;" 2 with
    | .hit n 2 tr => n.kind == .emptyStatement && tr.tokens.map Token.kind == [.semicolon] &&
      tr.marks.map Initial.Mark.rule == [.statement, .empty_statement]
    | _ => false) = true := by decide +kernel

private def elementAt (text : String) (d : Nat) : Initial.Reply Node :=
  Initial.run (incremental driverRules) (Initial.ascii text) d .binding_element
    ((Initial.Context.root .tsx).enter (.functionBody .generator)) 0

example : (match elementAt " ," 1, elementAt " ..." 3 with
    | .hit n 2 tr, .fail (.syntaxError 4) =>
      n.kind == .omittedExpression && n.span == ⟨0, 0⟩ && tr.tokens.map Token.kind == [.comma]
    | _, _ => false) = true := by decide +kernel

example : (match elementAt " ...x=yield" 4, elementAt "x=y" 24 with
    | .hit n 11 tr, .hit item 3 init =>
      n.kind == .bindingElement && n.span == ⟨1, 11⟩ &&
      tr.tokens.map Token.kind == [.ellipsis, .identifier, .equal, .kwYield] &&
      item.kind == .bindingElement && init.tokens.map Token.kind == [.identifier, .equal, .identifier] &&
      init.marks.contains ⟨.initializer, "equal", 1, 3⟩
    | _, _ => false) = true := by decide +kernel

example : (match binding driverRules "[x,,...r,]", binding patterns "{}" with
    | .hit n 10 tr, .fail (.pending .binding_property) =>
      n.kind == .arrayBindingPattern && tr.tokens.map Token.kind ==
        [.leftBracket, .identifier, .comma, .comma, .ellipsis, .identifier, .comma, .rightBracket]
    | _, _ => false) = true := by decide +kernel

example : (match binding driverRules "{}", binding driverRules "{[k]:x}" with
    | .hit n 2 tr, .fail .exhausted =>
      n.kind == .objectBindingPattern && tr.tokens.map Token.kind == [.leftBrace, .rightBrace]
    | _, _ => false) = true := by decide +kernel

example : (match Initial.run (incremental driverRules) (Initial.ascii "{[k]:x}") 28
    .binding_name (.root .tsx) 0 with
    | .hit n 7 tr =>
      n.kind == .objectBindingPattern && tr.marks.contains ⟨.computed_name, "brackets", 1, 4⟩ &&
      tr.tokens.map Token.kind ==
        [.leftBrace, .leftBracket, .identifier, .rightBracket, .colon, .identifier, .rightBrace]
    | _ => false) = true := by decide +kernel

private def expressionAt (text : String) (d : Nat) : Initial.Reply Node :=
  Initial.run (incremental driverRules) (Initial.ascii text) d .expression
    ((Initial.Context.root .tsx).enter (.functionBody .generator)) 0

example : (match expressionAt "yield,yield" 3, expressionAt "yield,*" 24 with
    | .hit n 11 tr, .fail (.syntaxError 6) =>
      n.kind == .binaryExpression && tr.tokens.map Token.kind == [.kwYield, .comma, .kwYield] &&
      tr.marks == [⟨.expression, "assignment", 0, 5⟩, ⟨.assignment_expression, "yield", 0, 5⟩,
        ⟨.yield_expression, "bare", 0, 5⟩, ⟨.expression, "comma", 5, 11⟩,
        ⟨.assignment_expression, "yield", 6, 11⟩, ⟨.yield_expression, "bare", 6, 11⟩]
    | _, _ => false) = true := by decide +kernel

example : (match binding driverRules "{k:x}", binding driverRules "{x:}" with
    | .hit n 5 tr, .fail (.syntaxError 3) =>
      n.kind == .objectBindingPattern &&
      tr.tokens.map Token.kind == [.leftBrace, .identifier, .colon, .identifier, .rightBrace] &&
      tr.marks.map Initial.Mark.rule == [.binding_name, .object_binding_pattern, .binding_property,
        .property_name, .property_identifier, .binding_name, .binding_identifier]
    | _, _ => false) = true := by decide +kernel

private def generatorAt (r : Rule) (text : String) (d : Nat) : Initial.Reply (Value r) :=
  Initial.run (incremental driverRules) (Initial.ascii text) d r
    ((Initial.Context.root .tsx).enter (.functionBody .generator)) 0

example : (match generatorAt .template_expression "`${yield}${yield,yield}`" 5 with
    | .hit (.mk _ .templateExpression (.child head (.many spans .nil)) _) 24 tr =>
      head.span == ⟨0, 3⟩ && spans.span == ⟨3, 24⟩ &&
      spans.values.map Node.span == [⟨3, 11⟩, ⟨11, 24⟩] &&
      tr.tokens.map Token.goal == [.templateStart, .normal, .templateContinuation,
        .normal, .normal, .normal, .templateContinuation] &&
      tr.marks.contains ⟨.expression, "comma", 16, 22⟩
    | _ => false) = true := by decide +kernel

example : (match generatorAt .template_expression "`${yield}\\8`" 5,
    generatorAt .tagged_template "`${yield}\\8`" 5 with
    | .fail (.lexical ⟨.nonOctalDecimalEscape, 9⟩), .hit n 12 tr =>
      n.kind == .templateExpression &&
      tr.tokens.map Token.goal == [.normal, .normal, .taggedTemplateContinuation] &&
      tr.marks.contains ⟨.tagged_template_span, "tail", 8, 12⟩
    | _, _ => false) = true := by decide +kernel

example : (match generatorAt .template_literal_type "`${number}`" 12,
    generatorAt .template_type_span "T}`" 16 with
    | .hit n 11 tr, .hit span 3 right =>
      n.kind == .templateLiteralType && span.kind == .templateLiteralTypeSpan &&
      tr.tokens.map Token.kind == [.templateHead, .kwNumber, .templateTail] &&
      right.tokens.map Token.kind == [.identifier, .templateTail] &&
      right.marks.contains ⟨.primary_type, "reference", 0, 1⟩
    | _, _ => false) = true := by decide +kernel

example : (match generatorAt .array_element " ," 1, generatorAt .argument " ," 24 with
    | .hit n 2 tr, .fail .miss =>
      n.kind == .omittedExpression && n.span == ⟨0, 0⟩ &&
      tr.tokens.map Token.kind == [.comma] && tr.marks == [⟨.array_element, "elision", 0, 2⟩]
    | _, _ => false) = true := by decide +kernel

example : (match generatorAt .argument "...yield" 4, generatorAt .argument "...yield" 3 with
    | .hit n 8 tr, .fail .exhausted =>
      n.kind == .spreadElement && tr.tokens.map Token.kind == [.ellipsis, .kwYield] &&
      tr.marks.map Initial.Mark.rule ==
        [.argument, .spread_element, .assignment_expression, .yield_expression]
    | _, _ => false) = true := by decide +kernel

example : (match generatorAt .array_element "]" 24, generatorAt .array_elements ",]" 24 with
    | .fail .miss, .hit items 1 tr =>
      items.trailingComma && items.values.map Node.kind == [.omittedExpression] &&
      tr.tokens.map Token.kind == [.comma]
    | _, _ => false) = true := by decide +kernel

example : (match generatorAt .array_literal "[]" 24, generatorAt .array_literal "[,,]" 24 with
    | .hit empty 2 first, .hit n 4 tr =>
      empty.kind == .arrayLiteralExpression && first.tokens.map Token.kind == [.leftBracket, .rightBracket] &&
      n.kind == .arrayLiteralExpression &&
      tr.tokens.map Token.kind == [.leftBracket, .comma, .comma, .rightBracket] &&
      tr.marks.contains ⟨.array_elements, "list", 1, 3⟩
    | _, _ => false) = true := by decide +kernel

example : (match generatorAt .primary_expression "(yield)" 4 with
    | .hit n 7 tr =>
      n.kind == .parenthesizedExpression &&
      tr.tokens.map Token.kind == [.leftParen, .kwYield, .rightParen] &&
      tr.marks.map Initial.Mark.rule ==
        [.primary_expression, .expression, .assignment_expression, .yield_expression]
    | _ => false) = true := by decide +kernel

example : (match generatorAt .new_expression "new.target" 2,
    generatorAt .primary_expression "new.target" 4 with
    | .fail .miss, .hit n 10 tr =>
      n.kind == .metaProperty && tr.marks.contains ⟨.primary_expression, "new_target", 0, 10⟩
    | _, _ => false) = true := by decide +kernel

example : (match generatorAt .primary_expression "new C" 3, generatorAt .primary_expression "{}" 5 with
    | .fail .exhausted, .fail .exhausted => true
    | _, _ => false) = true := by decide +kernel

example : (match generatorAt .property "...yield" 3, generatorAt .property "x" 2 with
    | .hit n 8 tr, .fail .exhausted =>
      n.kind == .spreadAssignment && tr.marks.map Initial.Mark.rule ==
        [.property, .assignment_expression, .yield_expression]
    | _, _ => false) = true := by decide +kernel

example : (match generatorAt .arguments " (yield, ...yield )" 5 with
    | .hit value 19 tr =>
      value.span == ⟨1, 19⟩ && value.items.span == ⟨2, 17⟩ && !value.items.trailingComma &&
      value.items.values.map Node.kind == [.yieldExpression, .spreadElement] &&
      tr.tokens.map Token.kind == [.leftParen, .kwYield, .comma, .ellipsis, .kwYield, .rightParen]
    | _ => false) = true := by decide +kernel

example : (match generatorAt .object_literal "{...yield,...yield}" 5,
    generatorAt .property_list "...yield, @x" 4, generatorAt .arguments "(yield,)" 24 with
    | .hit n 19 tr, .fail (.syntaxError 10), .hit args 8 _ =>
      n.kind == .objectLiteralExpression && tr.marks.contains ⟨.property_list, "list", 1, 18⟩ &&
      args.items.span == ⟨1, 7⟩ && args.items.trailingComma &&
      args.items.values.map Node.kind == [.yieldExpression]
    | _, _, _ => false) = true := by decide +kernel

example : (match generatorAt .element_access "[yield  ]" 4, generatorAt .computed_name "[yield  ]" 4,
    generatorAt .element_access "[yield  }" 4, generatorAt .computed_name "[yield  }" 4 with
    | .hit value 9 tr, .hit key 9 _, .fail (.syntaxError 8), .fail (.syntaxError 6) =>
      value.span == ⟨1, 6⟩ && key.span == ⟨0, 9⟩ &&
      tr.marks.contains ⟨.element_access, "brackets", 0, 9⟩
    | _, _, _, _ => false) = true := by decide +kernel

example : (match generatorAt .type_arguments "<T>" 2,
    generatorAt .type_arguments_in_expression "<" 1,
    generatorAt .type_arguments_in_expression "/*" 2 with
    | .fail .exhausted, .fail .exhausted, .fail .miss => true
    | _, _, _ => false) = true := by decide +kernel

example : (match generatorAt .type_arguments "<>" 2,
    generatorAt .type_arguments_in_expression "<>+x" 2,
    generatorAt .type_argument " ," 1 with
    | .hit args 2 tr, .fail .miss, .fail (.syntaxError 1) =>
      args.items.values.isEmpty && args.items.span == ⟨1, 1⟩ &&
      tr.tokens.map Token.goal == [.typeDelimiter, .typeDelimiter]
    | _, _, _ => false) = true := by decide +kernel

example : (match generatorAt .optional_chain "?.x" 5, generatorAt .optional_chain "?.x" 1,
    generatorAt .optional_chain "?.3" 1 with
    | .hit c 3 tr, .fail .exhausted, .fail .miss =>
      c.questionDot.kind == .questionDotToken && c.first.stop == 3 && c.rest.isEmpty &&
      tr.tokens.map Token.kind == [.questionDot, .identifier]
    | _, _, _ => false) = true := by decide +kernel

example : (match generatorAt .optional_suffix "x" 4, generatorAt .optional_suffix "x" 1,
    generatorAt .optional_suffix "#x" 4 with
    | .hit (.property n) 1 _, .fail .exhausted, .fail (.syntaxError 0) => n.kind == .identifier
    | _, _, _ => false) = true := by decide +kernel

example : (match generatorAt .member_expression "C.x(yield)" 4,
    generatorAt .left_hand_side "C.x(yield)" 6, generatorAt .new_expression "new C.x(yield)" 6 with
    | .hit n 3 _, .hit c 10 _, .hit ctor 14 _ =>
      n.kind == .propertyAccessExpression && c.kind == .callExpression && ctor.kind == .newExpression
    | _, _, _ => false) = true := by decide +kernel

example : (match generatorAt .new_expression "new C ?.x" 6, generatorAt .left_hand_side "C ?.x" 6 with
    | .fail (.syntaxError 6), .hit n 5 tr =>
      n.kind == .propertyAccessExpression && n.flags.optionalChain &&
      tr.marks.contains ⟨.optional_suffix, "property", 4, 5⟩
    | _, _ => false) = true := by decide +kernel

example : (match generatorAt .update_expression "x\n++" 8,
    generatorAt .await_expression "await x++" 10 with
    | .hit n 1 _, .hit a 9 tr =>
      n.kind == .identifier && a.kind == .awaitExpression &&
        tr.marks.contains ⟨.update_expression, "post_increment", 7, 9⟩
    | _, _ => false) = true := by decide +kernel

example : (match generatorAt .unary_expression "!<A/>" 16,
    generatorAt .unary_expression "!<A/>" 5, generatorAt .unary_expression "!<+" 16 with
    | .hit n 5 tr, .fail .exhausted, .fail (.syntaxError 1) =>
      n.kind == .prefixUnaryExpression &&
      tr.tokens.map Token.goal == [.normal, .normal, .jsxTag, .normal, .jsxTag] &&
      tr.marks.contains ⟨.unary_expression, "jsx", 1, 5⟩ &&
      tr.marks.contains ⟨.jsx_element, "tag", 1, 5⟩
    | _, _, _ => false) = true := by decide +kernel

private def beforeJsx : Rule → Bool
  | .jsx_fragment => false
  | r => driverRules r

example : (match Initial.run (incremental beforeJsx) (Initial.ascii "!<A/>")
    5 .unary_expression ((Initial.Context.root .tsx).enter (.functionBody .generator)) 0 with
    | .fail (.pending .jsx_fragment) => true
    | _ => false) = true := by decide +kernel

example : (match generatorAt .exponentiation_expression "++x**-y" 12,
    generatorAt .exponentiation_expression "-x**y" 12,
    generatorAt .type_assertion "<T>x" 2 with
    | .hit value 7 tr, .fail (.syntaxError 0), .fail .miss =>
      value.kind == .binaryExpression &&
        tr.marks.contains ⟨.exponentiation_expression, "power", 3, 7⟩
    | _, _, _ => false) = true := by decide +kernel

example : (match generatorAt .logical_or "x>y&&z" 24,
    generatorAt .relational "x as number" 16 with
    | .hit n 6 tr, .hit cast 11 _ =>
      cast.kind == .asExpression &&
      n.kind == .binaryExpression && tr.marks.contains ⟨.relational, "greater", 1, 3⟩
    | _, _ => false) = true := by decide +kernel

example : (match generatorAt .conditional_expression "x?yield:yield" 24,
    generatorAt .conditional_expression "x?yield ;" 24 with
    | .hit n 13 tr, .fail (.syntaxError 7) =>
      n.kind == .conditionalExpression &&
        tr.marks.contains ⟨.conditional_expression, "ternary", 1, 13⟩
    | _, _ => false) = true := by decide +kernel

example : (match generatorAt .assignment_expression "x=y=>y" 24 with
    | .hit n 6 tr =>
      n.kind == .binaryExpression && tr.tokens.map Token.kind ==
        [.identifier, .equal, .identifier, .arrow, .identifier] &&
      tr.marks.contains ⟨.assignment_expression, "assign", 1, 6⟩ &&
      tr.marks.contains ⟨.arrow_function, "simple", 2, 6⟩ &&
      tr.marks.contains ⟨.concise_body, "expression", 5, 6⟩
    | _ => false) = true := by decide +kernel

example : (match generatorAt .arrow_function "async x=>await x" 24,
    generatorAt .arrow_function "async x\n=>x" 4 with
    | .hit n 16 tr, .fail .miss =>
      n.kind == .arrowFunction && tr.marks.contains ⟨.arrow_function, "async_simple", 0, 16⟩ &&
      tr.marks.contains ⟨.await_expression, "operand", 9, 16⟩
    | _, _ => false) = true := by decide +kernel

example : (match generatorAt .arrow_function "x=>" 24, generatorAt .arrow_function "x=>x" 2,
    generatorAt .concise_body "{}" 2 with
    | .fail (.syntaxError 3), .fail .exhausted, .fail .exhausted => true
    | _, _, _ => false) = true := by decide +kernel

example : (match generatorAt .arrow_function "(x)" 4, generatorAt .arrow_function "<T,>(x)=>x" 4,
    generatorAt .arrow_function "<T>(x)=>x" 4 with
    | .fail .exhausted, .fail .exhausted, .fail .miss => true
    | _, _, _ => false) = true := by decide +kernel

example : (match generatorAt .arrow_function "<T,>(x)=>x" 28,
    generatorAt .generic_arrow_head "<T = U>" 16 with
    | .hit n 10 tr, .hit _ 7 head =>
      n.kind == .arrowFunction &&
        head.marks.contains ⟨.primary_type, "reference", 4, 6⟩ &&
        tr.marks.contains ⟨.generic_arrow_head, "parameters", 0, 4⟩ &&
        tr.marks.contains ⟨.type_parameters, "list", 0, 4⟩ &&
        tr.marks.contains ⟨.arrow_function, "generic", 0, 10⟩
    | _, _ => false) = true := by decide +kernel

example : (match generatorAt .arrow_function "(x)" 12,
    generatorAt .arrow_function "(x)=>x" 28 with
    | .fail .miss, .hit n 6 tr =>
      n.kind == .arrowFunction &&
        tr.tokens.map Token.kind == [.leftParen, .identifier, .rightParen, .arrow, .identifier] &&
        tr.marks.contains ⟨.parenthesized_head, "parameters", 0, 3⟩ &&
        tr.marks.contains ⟨.arrow_function, "parenthesized", 0, 6⟩
    | _, _ => false) = true := by decide +kernel

private def jsxAt (r : Rule) (text : String) (d : Nat) (entry : Initial.JsxEntry := .expression)
    (mode : Mode := .tsx) : Initial.Reply (Value r) :=
  Initial.run (incremental driverRules) (Initial.ascii text) d r
    ((Initial.Context.root mode).enter (.jsx entry)) 0

example : (match jsxAt .jsx_element "<A><B></A>" 24, jsxAt .jsx_element "<C><B></A>" 24,
    jsxAt .jsx_element "<UI.A><B></UI.A>" 24, jsxAt .jsx_element "<UI.A><B></UI:A>" 24 with
    | .fail (.syntaxError 4), .fail (.syntaxError 8), .fail (.syntaxError 7), .fail (.syntaxError 11) => true
    | _, _, _, _ => false) = true := by decide +kernel

example : (match jsxAt .jsx_child "<B></A>" 16 (.child [("Identifier", Initial.ascii "A")]),
    jsxAt .jsx_child "<B></A>" 16 (.child [("Identifier", Initial.ascii "C")]),
    jsxAt .jsx_child "<B></A>" 16 (.child []) with
    | .fail (.syntaxError 1), .fail (.syntaxError 5), .fail (.syntaxError 5) => true
    | _, _, _ => false) = true := by decide +kernel

example : (match jsxAt .update_expression "<A/>===x" 16,
    jsxAt .update_expression "<A/> <B/>" 16, jsxAt .jsx_self_closing_element "<A>" 16 with
    | .hit n 4 trace, .fail (.syntaxError 0), .fail .miss =>
      n.kind == .jsxSelfClosingElement &&
      trace.tokens.map Token.goal == [.normal, .jsxTag, .normal, .jsxTag] &&
      trace.marks.contains ⟨.jsx_opening_element, "head", 0, 2⟩ &&
      trace.marks.contains ⟨.jsx_opening_element, "self_closing", 2, 4⟩
    | _, _, _ => false) = true := by decide +kernel

example : (match jsxAt .jsx_expression "{...x}" 1 (.child []),
    jsxAt .jsx_spread_child "{x}" 1 (.child []), jsxAt .jsx_child "text<" 1 (.child []),
    jsxAt .jsx_child "/*" 1 .expression .ts, jsxAt .jsx_child "/*" 0 .expression .ts with
    | .fail .miss, .fail .miss, .hit n 4 tr, .fail .miss, .fail .exhausted =>
      n.kind == .jsxText && tr.tokens.map Token.goal == [.jsxChild]
    | _, _, _, _, _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.DriverExamples
