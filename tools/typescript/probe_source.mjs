import assert from 'node:assert/strict'
import { parse, ts } from './oracle.mjs'
import { parseBytes, sourceView } from './source.mjs'

const text = '\uFEFF/*😀*/\r\nconst face = "🌱"\u2028let n = 2\u2029  '
const file = parseBytes('a.ts', new TextEncoder().encode(text))
const view = sourceView(file)
assert.equal(file.text, text)
assert.deepEqual(file.parseDiagnostics, [])
assert.deepEqual(view.span(file), [0, 49])
assert.equal(view.raw(file), text)
assert.deepEqual(view.span(file.statements[0]), [13, 32])
assert.equal(view.raw(file.statements[0]), 'const face = "🌱"')
assert.deepEqual(view.span(file.statements[1]), [35, 44])
assert.deepEqual(view.span(file.endOfFileToken), [49, 49])
assert.equal(view.raw(file.endOfFileToken), '')
for (let pos = 0; pos <= text.length; pos++) {
  const prefix = text.slice(0, pos)
  if (prefix.isWellFormed()) {
    assert.equal(view.offset(pos), Buffer.byteLength(prefix))
    assert.equal(view.utf16(view.offset(pos)), pos)
  } else {
    assert.throws(() => view.offset(pos), RangeError)
  }
}
for (const pos of [-1, text.length + 1, NaN, 1.5, '1', undefined]) {
  assert.throws(() => view.offset(pos), RangeError)
}
for (const byte of [-1, 50, NaN, 1.5, '1', undefined]) {
  assert.throws(() => view.utf16(byte), RangeError)
}
for (const [i, byte] of Buffer.from(text).entries()) {
  if ((byte & 0xc0) === 0x80) assert.throws(() => view.utf16(i), RangeError)
  else assert.equal(view.offset(view.utf16(i)), i)
}

const jsx = parse('a.tsx', '<a> \r\n  <b/> 🍃 &amp; </a>')
const children = jsx.statements[0].expression.children
const jsxView = sourceView(jsx)
assert.deepEqual(jsxView.span(children[0]), [3, 8])
assert.equal(jsxView.raw(children[0]), ' \r\n  ')
assert.deepEqual(jsxView.span(children[2]), [12, 24])
assert.equal(jsxView.raw(children[2]), ' 🍃 &amp; ')

const array = parse('a.ts', '[0, /*gap*/ , 2,]')
const hole = array.statements[0].expression.elements[1]
const arrayView = sourceView(array)
assert.equal(hole.kind, ts.SyntaxKind.OmittedExpression)
assert.deepEqual(arrayView.span(hole), [3, 3])
assert.equal(arrayView.raw(hole), '')
assert.throws(() => view.span(hole), TypeError)

for (const [source, span] of [['/*é*/🍃', [6, 10]], ['const x = "🌱"\u2028const y =', [28, 28]]]) {
  const broken = parse('a.ts', source)
  assert.equal(broken.parseDiagnostics.length, 1)
  assert.deepEqual(sourceView(broken).diagnostic(broken.parseDiagnostics[0]), span)
  assert.throws(() => view.diagnostic(broken.parseDiagnostics[0]), TypeError)
}
assert.throws(() => view.diagnostic({ start: 5, length: -2 }), RangeError)
assert.throws(() => view.diagnostic({ start: 5 }), RangeError)
assert.throws(() => view.diagnostic({ start: 3, length: 1 }), RangeError)
assert.throws(() => view.diagnostic({ start: text.length, length: 1 }), RangeError)

assert.throws(() => parseBytes('a.ts', text), TypeError)
for (const invalid of [
  [0x80], [0xc0, 0x80], [0xed, 0xa0, 0x80], [0xf0, 0x9f, 0x8c], [0xf4, 0x90, 0x80, 0x80],
]) {
  assert.throws(() => parseBytes('a.ts', Uint8Array.from(invalid)), TypeError)
}
for (const surrogate of ['\ud800', '\udc00']) {
  assert.throws(() => sourceView(parse('a.ts', surrogate)), TypeError)
}

const empty = parseBytes('empty.ts', new Uint8Array())
assert.deepEqual(sourceView(empty).span(empty), [0, 0])
console.log('TypeScript source span probes passed')
