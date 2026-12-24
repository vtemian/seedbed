import assert from 'node:assert/strict'
import { diagnostics, parse, ts } from './oracle.mjs'
import { sourceView } from './source.mjs'

const k = ts.SyntaxKind
const prefix = 'type D = function('
const suffix = ', number): void;'

for (const name of ['namepath.ts', 'namepath.tsx']) {
  function accepted(raw, kind = k.JSDocNamepathType) {
    const text = prefix + raw + suffix
    const file = parse(name, text)
    const view = sourceView(file)
    assert.deepEqual(file.parseDiagnostics, [], text)
    const fn = file.statements[0].type
    assert.equal(fn.kind, k.JSDocFunctionType)
    assert.equal(fn.parameters.length, 2)
    const [first, second] = fn.parameters
    assert.equal(first.name, undefined)
    assert.equal(first.type.kind, kind, text)
    assert.equal(view.raw(first.type), raw.trimStart(), text)
    assert.equal(view.raw(second.type), 'number')
    if (kind === k.JSDocNamepathType) {
      assert.equal(first.type.type, undefined)
      assert.deepEqual(view.span(first.type), [18, 18 + Buffer.byteLength(raw)])
      assert.deepEqual(first.type.getChildren(file), [])
    }
    const { syntactic, later } = diagnostics(file)
    assert.deepEqual(syntactic, [], text)
    const expected = [[8020, 9, Buffer.byteLength(text) - 1]]
    if (kind === k.JSDocAllType) expected.push([8020, 19, 20])
    assert.deepEqual(later.map(d => [d.code, ...view.diagnostic(d)]), expected, text)
  }

  for (const raw of [
    'module', 'module:pkg.T', 'module:pkg.T)', 'module:pkg-a#Foo`T`🍐', 'module:pkg/**/x',
    'module:\r\n\u0085\u00A0\u2028\u2029\uFFFD', 'module\n* :pkg.T', 'module:\n*pkg.T',
    'module:\\u{61}', 'module:x\\u{30}', 'module:\\u{110000', 'module:\\u00zz',
  ]) accepted(raw)
  accepted('\n*', k.JSDocAllType)
  accepted('number\n* | string', k.UnionType)
  accepted('number/*\n*/ * | string', k.UnionType)

  for (const [raw, expected, tail = suffix] of [
    ['\n* number', [[1005, 21, 27]]],
    ['number\n* * | string', [[1005, 27, 28]]],
    ['number\n*= string', [[1005, 25, 27]]],
    ['module\n** :pkg.T', [[1005, 27, 28], [1138, 28, 29]]],
    ['module:\n* pkg.T', [[1005, 27, 28]]],
    ['m\\u006fdule:pkg', [[1260, 18, 29]]],
    ['module:\\u{30}', [[1005, 30, 31], [1138, 31, 32]]],
    ['module:\\u{61', [[1199, 30, 30]]],
    ['module:\\u{61', [[1126, 30, 30]], ''],
    ['module:pkg.T', [[1005, 30, 30]], ''],
    ...Array.from(' \t\v\f', space => ['module:x' + space, [[1005, 26, 27], [1138, 27, 28]]]),
  ]) {
    const file = parse(name, prefix + raw + tail)
    const view = sourceView(file)
    assert.deepEqual(file.parseDiagnostics.map(d => [d.code, ...view.diagnostic(d)]), expected, raw)
  }
}

const tokens = [
  [k.Identifier, 'pkg-a\\u0061'], [k.Unknown, '-'], [k.Identifier, 'b'],
  [k.HashToken, '#'], [k.BacktickToken, '`'], [k.Unknown, '🍐'], [k.Unknown, '\uFFFD'],
  [k.NewLineTrivia, '\r\n'], [k.Unknown, '\u2028'], [k.Unknown, '\u00A0'],
  [k.WhitespaceTrivia, ' \u00A0'], [k.CommaToken, ','], [k.EndOfFileToken, ''],
]
const source = tokens.map(([, raw]) => raw).join('')
const scanner = ts.createScanner(ts.ScriptTarget.ESNext, true, ts.LanguageVariant.Standard, source)
scanner.setOnError(({ code }) => assert.fail('Unexpected TS' + code))
for (const [kind, raw] of tokens) {
  assert.equal(scanner.scanJsDocToken(), kind, raw)
  assert.equal(scanner.getTokenText(), raw)
}

if (import.meta.main) console.log('TypeScript module namepath probes passed')
