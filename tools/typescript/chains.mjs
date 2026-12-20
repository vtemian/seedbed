import assert from 'node:assert/strict'
import { checkNameToken } from './token_roles.mjs'

const primary = new Set(['Identifier', 'NumericLiteral', 'BigIntLiteral', 'StringLiteral',
  'RegularExpressionLiteral', 'ParenthesizedExpression', 'JsxSelfClosingElement'])
const lhs = new Set([...primary, 'PropertyAccessExpression', 'CallExpression'])
const expressions = new Set([...lhs, 'BinaryExpression', 'ArrowFunction'])

function operand(head, node, label) {
  if (head === 'left_hand_side.primary') return assert.ok(primary.has(node.kind), label)
  if (head === 'shift.operand' && node.kind === 'BinaryExpression') {
    return assert.equal(Object.fromEntries(node.fields).operatorToken?.kind, 'SlashToken', label)
  }
  assert.ok(head === 'shift.operand' || head === 'multiplicative.operand', label)
  assert.ok(lhs.has(node.kind), label)
}

function continues(head, parent, child) {
  if (head === 'left_hand_side.primary') {
    return (parent.kind === 'PropertyAccessExpression' || parent.kind === 'CallExpression') &&
      Object.fromEntries(parent.fields).expression === child
  }
  if (parent.kind !== 'BinaryExpression') return false
  const { left, operatorToken } = Object.fromEntries(parent.fields)
  const kind = head === 'shift.operand' ? 'GreaterThanGreaterThanToken' : 'SlashToken'
  return left === child && operatorToken.kind === kind
}

export function expressionTree(nodes, tokens, label) {
  const start = tokens[0].start
  const end = tokens.at(-1).end
  const matches = nodes.filter(node => expressions.has(node.kind) &&
    node.span[0] === start && node.span[1] === end)
  assert.equal(matches.length, 1, `${label} expression count`)
  return matches[0]
}

export function chainTree(nodes, tokens, parts, label) {
  const [head, pos, stop] = parts[0]
  const start = tokens[0].start
  assert.equal(pos, tokens[0].fullStart, label)
  const root = expressionTree(nodes, tokens, label)
  const boundaries = new Map(tokens.map((token, i) => [token.fullStart, i]))
  let node = root
  assert.ok(!nodes.some(parent => continues(head, parent, node)), `${label} missing final suffix`)
  for (let i = parts.length - 1; i > 0; i--) {
    const [id, from, to] = parts[i]
    assert.equal(from, parts[i - 1][2], label)
    assert.deepEqual(node.span, [start, to], label)
    const j = boundaries.get(from)
    const first = tokens[j]
    assert.ok(first && first.end < to, label)
    const fields = Object.fromEntries(node.fields)
    if (head === 'left_hand_side.primary') {
      if (id === 'left_hand_side.property') {
        assert.equal(node.kind, 'PropertyAccessExpression', label)
        assert.equal(first.kind, 'dot', label)
        const name = tokens[j + 1]
        checkNameToken(name, 'Property', label)
        assert.equal(name.end, to, label)
        assert.deepEqual(fields.name?.span, [name.start, to], label)
      } else {
        assert.equal(id, 'left_hand_side.call', label)
        assert.equal(node.kind, 'CallExpression', label)
        assert.equal(first.kind, fields.typeArguments ? 'less' : 'leftParen', label)
      }
      node = fields.expression
      assert.ok(node && node.kind !== 'JsxSelfClosingElement', label)
    } else {
      const shift = head === 'shift.operand'
      assert.equal(id, shift ? 'shift.right' : 'multiplicative.divide', label)
      assert.equal(node.kind, 'BinaryExpression', label)
      assert.equal(first.kind, shift ? 'rightShift' : 'slash', label)
      assert.equal(fields.operatorToken?.kind, shift ? 'GreaterThanGreaterThanToken' : 'SlashToken', label)
      assert.deepEqual(fields.operatorToken.span, [first.start, first.end], label)
      assert.deepEqual(fields.right?.span, [tokens[j + 1].start, to], label)
      operand(head, fields.right, label)
      node = fields.left
    }
    assert.deepEqual(node?.span, [start, from], label)
  }
  assert.deepEqual(node.span, [start, stop], label)
  operand(head, node, label)
  return root
}
