import assert from 'node:assert/strict'
import { parse, ts } from './oracle.mjs'
import { sourceView } from './source.mjs'

const operators = ['**', '*', '/', '%', '+', '-', '<<', '>>', '>>>']
const k = ts.SyntaxKind

for (const name of ['assertions.ts', 'assertions.tsx']) {
  function check(text, expected) {
    const file = parse(name, text)
    assert.deepEqual(file.parseDiagnostics, [], text)
    const view = sourceView(file)
    function shape(n) {
      if (ts.isIdentifier(n) || n.kind === k.NumberKeyword) return view.raw(n)
      if (ts.isParenthesizedExpression(n) || ts.isParenthesizedTypeNode(n)) {
        const inner = n.expression ?? n.type
        const [start, end] = view.span(n)
        assert.deepEqual(view.span(inner), [start + 1, end - 1], text)
        return `[${shape(inner)}]`
      }
      const [left, op, right] = n.getChildren(file)
      if (ts.isBinaryExpression(n)) {
        assert.equal(left, n.left)
        assert.equal(op, n.operatorToken)
        assert.equal(right, n.right)
      } else {
        assert.ok(ts.isAsExpression(n) || ts.isSatisfiesExpression(n), text)
        assert.equal(left, n.expression)
        assert.equal(op.kind, ts.isAsExpression(n) ? k.AsKeyword : k.SatisfiesKeyword)
        assert.equal(right, n.type)
        assert.equal(ts.isParenthesizedTypeNode(right) ? right.type.kind : right.kind, k.NumberKeyword)
      }
      assert.deepEqual([left.pos, left.end, op.end, right.end], [n.pos, op.pos, right.pos, n.end], text)
      assert.deepEqual(view.span(n), [view.span(left)[0], view.span(right)[1]], text)
      return `(${shape(left)} ${view.raw(op)} ${shape(right)})`
    }
    assert.equal(file.statements.length, 1, text)
    const { expression } = file.statements[0]
    assert.deepEqual(view.span(expression), [0, Buffer.byteLength(text)], text)
    assert.equal(shape(expression), expected, text)
  }

  for (const word of ['as', 'satisfies']) {
    const tail = word + ' number'
    for (const op of operators) {
      check(`a ${op} b ${tail}`, `((a ${op} b) ${tail})`)
      check(`a ${tail} ${op} b`, `((a ${tail}) ${op} b)`)
      check(`a ${op} (b ${tail})`, `(a ${op} [(b ${tail})])`)
      check(`(a ${tail}) ${op} b`, `([(a ${tail})] ${op} b)`)
    }
    check(`a ${tail} ** b ** c`, `((a ${tail}) ** (b ** c))`)
    check(`a ${tail} - b - c`, `(((a ${tail}) - b) - c)`)
    check(`a ${tail} + b * c`, `((a ${tail}) + (b * c))`)
    check(`a < b ${tail} >> c`, `(((a < b) ${tail}) >> c)`)
    check(`a /*🍐*/ ${word}\nnumber`, `(a ${tail})`)
    check(`a ${word}(number)`, `(a ${word} [number])`)
    for (const next of ['as number', 'satisfies number']) {
      check(`a ${tail} ${next}`, `((a ${tail}) ${next})`)
      check(`a ${tail} >> b ${next} * c`, `((((a ${tail}) >> b) ${next}) * c)`)
    }
    for (const gap of ['\n', '/*🍐\r\n*/', '\u2028', '\u2029']) {
      const text = `a${gap}${word}(number)`
      const file = parse(name, text)
      assert.deepEqual(file.parseDiagnostics, [], text)
      assert.equal(file.statements.length, 2, text)
      const [first, second] = file.statements
      assert.ok(ts.isIdentifier(first.expression) && ts.isCallExpression(second.expression), text)
      const view = sourceView(file)
      assert.deepEqual(view.span(first.expression), [0, 1])
      assert.deepEqual(view.span(second.expression), [1 + Buffer.byteLength(gap), Buffer.byteLength(text)])
      assert.equal(view.raw(second.expression.expression), word)
    }
  }
}

if (import.meta.main) console.log('TypeScript assertion precedence probes passed')
