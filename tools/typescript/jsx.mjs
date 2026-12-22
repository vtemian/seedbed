import assert from 'node:assert/strict'
import { ts } from './oracle.mjs'

export function jsxMarks(file, node, range, expression, visit) {
  const { text } = file
  function mark(n, id) {
    range(id, n.pos, n.end)
  }
  function name(n, attribute = false) {
    const rule = attribute ? 'jsx_attribute_name.' : 'jsx_tag_name.'
    if (ts.isJsxNamespacedName(n)) {
      mark(n, rule + 'namespace')
      return mark(n, 'jsx_namespaced_name.colon')
    }
    if (ts.isIdentifier(n)) return mark(n, rule + 'identifier')
    assert.ok(!attribute, text)
    if (n.kind === ts.SyntaxKind.ThisKeyword) return mark(n, rule + 'this')
    assert.ok(ts.isPropertyAccessExpression(n), text)
    mark(n, 'jsx_tag_name.member')
    mark(n, 'jsx_member_name.dot')
    const parts = []
    while (ts.isPropertyAccessExpression(n)) {
      parts.push(n.name)
      n = n.expression
    }
    assert.ok(ts.isIdentifier(n) || n.kind === ts.SyntaxKind.ThisKeyword, text)
    for (const part of parts.reverse()) {
      assert.ok(ts.isIdentifier(part), text)
      mark(part, 'property_access.name')
      mark(part, 'property_identifier.name')
    }
  }
  function content(n, attribute = false) {
    const rule = attribute ? 'jsx_attribute_value.' : 'jsx_child.'
    if (attribute && ts.isStringLiteral(n)) return mark(n, rule + 'string')
    if (!attribute && ts.isJsxText(n)) {
      return mark(n, rule + (n.containsOnlyTriviaWhiteSpaces ? 'whitespace' : 'text'))
    }
    if (ts.isJsxExpression(n)) {
      if (n.dotDotDotToken) {
        assert.ok(!attribute && n.expression, text)
        mark(n, 'jsx_child.spread')
        mark(n, 'jsx_spread_child.spread')
      } else {
        mark(n, rule + 'expression')
        mark(n, 'jsx_expression.container')
      }
      if (n.expression) expression(n.expression)
      return
    }
    mark(n, rule + (ts.isJsxFragment(n) ? 'fragment' : 'element'))
    element(n)
  }
  function attribute(n) {
    if (ts.isJsxSpreadAttribute(n)) {
      mark(n, 'jsx_spread_attribute.spread')
      return expression(n.expression)
    }
    assert.ok(ts.isJsxAttribute(n), text)
    mark(n.name, 'jsx_attribute.name')
    name(n.name, true)
    if (!n.initializer) return
    range('jsx_attribute.value', n.name.end, n.end)
    content(n.initializer, true)
  }
  function opening(n, self) {
    const { tagName, typeArguments, attributes } = n
    range('jsx_opening_element.head', n.pos, attributes.end)
    name(tagName)
    if (typeArguments) {
      range('type_arguments.list', tagName.end, attributes.pos)
      for (const arg of typeArguments) {
        mark(arg, 'type_argument.type')
        visit(arg)
      }
    } else assert.equal(tagName.end, attributes.pos, text)
    mark(attributes, 'jsx_attributes.list')
    for (const attr of attributes.properties) attribute(attr)
    range('jsx_opening_element.' + (self ? 'self_closing' : 'open'), attributes.end, n.end)
  }
  function element(n) {
    const fragment = ts.isJsxFragment(n)
    const self = ts.isJsxSelfClosingElement(n)
    assert.ok(fragment || self || ts.isJsxElement(n), text)
    mark(n, fragment ? 'jsx_fragment.fragment' : 'jsx_element.tag')
    if (self) return opening(n, true)
    if (fragment) mark(n.openingFragment, 'jsx_opening_fragment.open')
    else opening(n.openingElement, false)
    mark(n.children, 'jsx_children.list')
    for (const child of n.children) content(child)
    if (fragment) return mark(n.closingFragment, 'jsx_closing_fragment.close')
    mark(n.closingElement, 'jsx_closing_element.tag')
    name(n.closingElement.tagName)
  }
  element(node)
}
