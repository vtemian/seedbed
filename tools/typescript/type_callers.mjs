import assert from 'node:assert/strict'
import { ts } from './oracle.mjs'

const contexts = `
parseTemplateTypeSpan template_type_span.type parseType()
parseTypeArgumentsOfTypeReference type_arguments.list parseType
parseTypeReference type_reference.entity parseTypeArgumentsOfTypeReference()
parseThisTypePredicate type_predicate.this parseType()
parseJSDocUnknownOrNullableType jsdoc_question_type.unknown parseType()
parseJSDocFunctionType jsdoc_function_type.signature parseReturnType()
parseJSDocType jsdoc_parameter_type.type parseTypeOrTypePredicate()
parseTypeQuery type_query.arguments tryParseTypeArguments()
parseTypeParameter type_parameter.constrained parseType() parseType()
parseParameterWorker parameter.annotation parseTypeAnnotation() parseTypeAnnotation()
parseReturnType signature_return.colon parseTypeOrTypePredicate
parseSignatureMember call_signature.call parseTypeParameters() parseReturnType()
parseIndexSignatureDeclaration index_signature.brackets parseTypeAnnotation()
parsePropertyOrMethodSignature named_signature.name parseTypeParameters() parseReturnType() parseTypeAnnotation()
parseMappedTypeParameter mapped_type_parameter.in parseType()
parseMappedType mapped_type.braces parseType() parseTypeAnnotation()
parseTupleElementType tuple_element_type.rest parseType() parseType()
parseParenthesizedType parenthesized_type.group parseType()
parseFunctionOrConstructorType constructor_type.new parseTypeParameters() parseReturnType()
parseImportType import_type.plain parseType() parseTypeArgumentsOfTypeReference()
parsePostfixTypeOrHigher postfix_type.indexed parseType()
tryParseConstraintOfInferType infer_type.constraint parseType
parseTypeOrTypePredicate type_or_predicate.type parseType()
parseAssertsTypePredicate asserts_predicate.is parseType()
parseType type.conditional parseType parseType parseType parseType
parseTypeAnnotation annotation.colon parseType()
parseParenthesizedArrowFunctionExpression arrow_function.generic parseTypeParameters() parseReturnType()
parseBinaryExpressionRest relational.satisfies,relational.as parseType() parseType()
parseSuperExpression super_expression.call parseTypeArgumentsInExpression
parseJsxOpeningOrSelfClosingElementOrOpeningFragment jsx_opening_element.head tryParseTypeArguments()
parseTypeAssertion type_assertion.angle parseType()
parseMemberExpressionRest left_hand_side.instantiation parseTypeArgumentsInExpression
parseCallExpressionRest optional_suffix.generic_call parseTypeArgumentsInExpression
parseTypeArgumentsInExpression type_arguments_in_expression.list parseType
parseFunctionExpression function_expression.ordinary parseTypeParameters() parseReturnType()
parseVariableDeclaration variable_declaration.binding parseTypeAnnotation()
parseFunctionDeclaration function_declaration.ordinary parseTypeParameters() parseReturnType()
tryParseConstructorDeclaration constructor_declaration.keyword,constructor_declaration.quoted parseTypeParameters() parseReturnType()
parseMethodDeclaration method_declaration.ordinary parseTypeParameters() parseReturnType()
parsePropertyDeclaration property_declaration.field parseTypeAnnotation()
parseAccessorDeclaration accessor_signature.getter,get_accessor.getter,set_accessor.setter parseTypeParameters() parseReturnType()
parseClassDeclarationOrExpression class_declaration.class,class_expression.class parseTypeParameters()
parseExpressionWithTypeArguments heritage_element.base tryParseTypeArguments()
tryParseTypeArguments type_arguments.list parseType
parseInterfaceDeclaration interface_declaration.interface parseTypeParameters()
parseTypeAliasDeclaration type_alias_declaration.alias parseTypeParameters() parseType()
parseExpressionWithTypeArgumentsForAugments jsdoc-comment tryParseTypeArguments()
`.trim().split('\n').map(line => line.split(' '))

const targets = new Set([
  'parseType', 'parseTypeOrTypePredicate', 'parseTypeAnnotation', 'parseReturnType',
  'parseTypeParameters', 'tryParseTypeArguments', 'parseTypeArgumentsOfTypeReference',
  'parseTypeArgumentsInExpression',
])

export function typeCallers(file) {
  const calls = new Map()
  function visit(node, owner) {
    if (ts.isFunctionDeclaration(node) && node.name) owner = node.name.text
    ts.forEachChild(node, child => {
      if (ts.isIdentifier(child) && targets.has(child.text) && node.name !== child) {
        const direct = ts.isCallExpression(node) && node.expression === child
        if (!calls.has(owner)) calls.set(owner, [])
        calls.get(owner).push(child.text + (direct ? '()' : ''))
      }
      visit(child, owner)
    })
  }
  visit(file)
  return calls
}

export function auditTypeCallers(file, sources, manifest) {
  const calls = typeCallers(file)
  const full = new Set(manifest.trimEnd().split('\n').map(line => line.split('\t'))
    .filter(([, , , body]) => body === 'full' || body === 'shared').map(([id]) => id))
  const mapped = new Map()
  for (const [, anchor, , , id] of sources.trimEnd().split('\n').map(line => line.split('\t'))) {
    if (!full.has(id)) continue
    if (!mapped.has(anchor)) mapped.set(anchor, new Set())
    mapped.get(anchor).add(id)
  }
  for (const [owner, witness, ...uses] of contexts) {
    assert.deepEqual(calls.get(owner), uses, `Unexpected type calls in ${owner}`)
    calls.delete(owner)
    const rules = mapped.get('parser.ts#' + owner)
    if (witness === 'jsdoc-comment' || /^\d+$/.test(witness)) {
      assert.equal(rules, undefined, `Review type caller ${owner} for ${witness}`)
    } else {
      for (const id of witness.split(',')) {
        assert.ok(rules?.has(id), `Missing type caller ${owner} for ${id}`)
      }
    }
  }
  assert.equal(calls.size, 0, `Unrecorded type callers: ${[...calls.keys()].join(', ')}`)
}
