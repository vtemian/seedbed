import assert from 'node:assert/strict'
import { diagnostics, parse, ts } from './oracle.mjs'
import { sourceView } from './source.mjs'

const prefix = '/*🍐*/'
const start = Buffer.byteLength(prefix)
const k = ts.SyntaxKind

for (const name of ['regex.ts', 'regex.tsx']) {
  function check(raw, ...errors) {
    const file = parse(name, prefix + raw + ';')
    const view = sourceView(file)
    const span = [start, start + Buffer.byteLength(raw)]
    assert.deepEqual(file.parseDiagnostics, [], raw)
    assert.equal(file.statements.length, 1, raw)
    const literal = file.statements[0].expression
    assert.equal(literal.kind, k.RegularExpressionLiteral, raw)
    assert.equal(literal.text, raw)
    assert.deepEqual(view.span(literal), span, raw)

    for (const validate of [false, true]) {
      const s = ts.createScanner(ts.ScriptTarget.ESNext, true, file.languageVariant, file.text)
      s.setScriptKind(file.scriptKind)
      const reported = []
      s.setOnError(({ code }, length) => {
        const from = s.getTextPos()
        reported.push([code, view.offset(from), view.offset(from + length)])
      })
      assert.equal(s.scan(), k.SlashToken, raw)
      assert.equal(s.reScanSlashToken(validate), literal.kind, raw)
      assert.equal(s.getTokenText(), raw)
      assert.equal(s.getTokenValue(), raw)
      assert.deepEqual([view.offset(s.getTokenStart()), view.offset(s.getTokenEnd())], span, raw)
      assert.equal(s.scan(), k.SemicolonToken, raw)
      assert.deepEqual(reported, validate ? errors : [], raw)
    }

    const { syntactic, later } = diagnostics(file)
    assert.deepEqual(syntactic, [], raw)
    assert.deepEqual(later.map(d => [d.code, ...view.diagnostic(d)]),
      errors.toSorted((a, b) => a[1] - b[1]), raw)
  }

  for (const raw of [
    '/[[a]--[b]]/v', '/[[a]&&[b]]/v', '/[[a]\\/b]/v', '/\\uD800/u', '/\\u{DFFF}/u',
    '/x/dgimsuy', '/🍐/gu',
  ]) check(raw)
  check('/😀/𐐀', [1499, 14, 18])
  check('/x/\u0301\u200d', [1499, 11, 13], [1499, 13, 16])
  check('/x/π9_$', [1499, 11, 13], [1499, 13, 14], [1499, 14, 15], [1499, 15, 16])
  check('/x/gg', [1500, 12, 13])
  check('/a/g𐐀g', [1499, 12, 16], [1500, 16, 17])
  check('/x/uv', [1502, 12, 13])
  check('/x/vu', [1502, 12, 13])
  check('/(/g', [1005, 10, 10])
  check('/[]]/u', [1508, 11, 12])
  check('/[[]/v', [1005, 12, 12])
  check('/a{3,2}/', [1506, 11, 14])
  check('/a{3,2}/gg', [1500, 17, 18], [1506, 11, 14])
  check('/\\u{110000}/u', [1198, 12, 18])
}

if (import.meta.main) console.log('TypeScript regular expression diagnostics passed')
