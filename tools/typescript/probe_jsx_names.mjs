import assert from 'node:assert/strict'
import { parse, ts } from './oracle.mjs'
import { scannerOracle } from './scanner.mjs'
import { sourceView } from './source.mjs'

const k = ts.SyntaxKind

function element(text) {
  const file = parse('names.tsx', text)
  assert.deepEqual(file.parseDiagnostics, [], text)
  const tag = file.statements[0].expression
  assert.equal(tag.kind, k.JsxSelfClosingElement)
  const view = sourceView(file)
  const scan = scannerOracle(file, view)
  return [tag.tagName, tag.attributes.properties[0].name, view, scan]
}

for (const [source, parts] of [
  ['<ns-a:π-𐐀 xml:id-1="x"/>', ['ns-a', 'π-𐐀', 'xml', 'id-1']],
  ['<svg:path xml:lang="en"/>', ['svg', 'path', 'xml', 'lang']],
  ['<this:default this:this/>', ['this', 'default', 'this', 'this']],
  ['<a : data-x xml : x={0}/>', ['a', 'data-x', 'xml', 'x']],
]) {
  const [tag, attribute, view, scan] = element(source)
  for (const name of [tag, attribute]) {
    assert.equal(name.kind, k.JsxNamespacedName)
    assert.equal(scan(view.span(name.namespace)[1], 'jsxTag').split('\t')[0], 'colon')
    for (const id of [name.namespace, name.name]) {
      assert.equal(id.kind, k.Identifier)
      assert.equal(id.text, parts.shift())
      assert.equal(view.raw(id), id.text)
      const [start, end] = view.span(id)
      assert.equal(Number(scan(start, 'jsxTag').split('\t')[2]), end)
    }
  }
}

const [tag, attr, view] = element('<UI-a.Form.Input data-id="x"/>')
assert.equal(tag.kind, k.PropertyAccessExpression)
assert.equal(tag.expression.kind, k.PropertyAccessExpression)
assert.deepEqual([tag.expression.expression, tag.expression.name, tag.name, attr].map(view.raw),
  ['UI-a', 'Form', 'Input', 'data-id'])

for (const [text, code, from, to] of [
  ['<A.my-tag/>', 1003, 5, 6], ['<this.π-𐐀/>', 1003, 8, 9],
  ['<svg:my-path.x/>', 1003, 12, 13], ['<A x:foo:bar/>', 1003, 8, 9],
  ['<A.\\u0061/>', 17021, 3, 9], ['<A xml:\\u0061/>', 17021, 7, 13],
]) {
  const file = parse('names.tsx', text)
  const first = file.parseDiagnostics[0]
  assert.deepEqual([first.code, ...sourceView(file).diagnostic(first)], [code, from, to], text)
}

const dotted = parse('names.tsx', '<this.π-𐐀/>')
const scan = scannerOracle(dotted, sourceView(dotted))
assert.equal(scan(6, 'normal'), 'identifier\t6\t8\t0\t')
assert.equal(scan(6, 'jsxTag'), 'identifier\t6\t13\t0\t')

if (import.meta.main) console.log('TypeScript JSX name probes passed')
