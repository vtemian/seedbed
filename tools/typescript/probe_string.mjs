import assert from 'node:assert/strict'
import { parse, ts } from './oracle.mjs'
import { scannerOracle } from './scanner.mjs'
import { sourceView } from './source.mjs'
import { scanString } from './string.mjs'

const { HexEscape, UnicodeEscape, ExtendedUnicodeEscape } = ts.TokenFlags
const prefix = '/*🍐*/'
const start = Buffer.byteLength(prefix)
const cases = [
  ['', ''], ['a\0b', 'a\0b'], ['\\\0', '\0'], ['\\0', '\0'], ['\\0a', '\0a'],
  ['\\b\\t\\n\\v\\f\\r', '\b\t\n\v\f\r'], ['\\\\', '\\'], ['\\q', 'q'],
  ['\\🍐', '\ud83c\udf50'], ['a\u2028b\u2029c', 'a\u2028b\u2029c'],
  ...['\r', '\n', '\r\n', '\u2028', '\u2029'].map(line => ['a\\' + line + 'b', 'ab']),
  ['\\x00\\xFFB', '\0ÿB', HexEscape],
  ['\\u12345', '\u1234' + '5', UnicodeEscape],
  ['\\uD800', '\ud800', UnicodeEscape], ['\\uDFFF', '\udfff', UnicodeEscape],
  ['\\u{D800}', '\ud800', ExtendedUnicodeEscape], ['\\u{DFFF}', '\udfff', ExtendedUnicodeEscape],
  ['\\u{1F350}', '\ud83c\udf50', ExtendedUnicodeEscape],
  ['\\u{10FFFF}', '\udbff\udfff', ExtendedUnicodeEscape],
  ['\\u{' + '0'.repeat(4096) + '61}', 'a', ExtendedUnicodeEscape],
  ['\\uD83C\\uDF50', '🍐', UnicodeEscape],
  ['\\u0061b\\u{63}', 'abc', UnicodeEscape | ExtendedUnicodeEscape],
  ['\\x61\\u0062\\u{63}', 'abc', HexEscape | UnicodeEscape | ExtendedUnicodeEscape],
]

for (const name of ['literal.ts', 'literal.tsx']) {
  for (const quote of ["'", '"']) {
    const other = quote === '"' ? "'" : '"'
    const quotes = [['\\' + quote, quote], ['\\' + other, other], [other, other]]
    for (const [body, value, flags = 0] of [...cases, ...quotes]) {
      const raw = quote + body + quote
      const stop = start + Buffer.byteLength(raw)
      const file = parse(name, prefix + raw + ';')
      assert.deepEqual(file.parseDiagnostics.map(d => d.code), [], raw)
      assert.deepEqual(scanString(file, start), { raw, value, flags, start, stop, errors: [] }, raw)
      const node = file.statements[0].expression
      assert.equal(node.kind, ts.SyntaxKind.StringLiteral, raw)
      assert.equal(node.text, value, raw)
      assert.equal(node.hasExtendedUnicodeEscape, Boolean(flags & ExtendedUnicodeEscape), raw)
      const view = sourceView(file)
      assert.deepEqual(view.span(node), [start, stop], raw)
      const scan = scannerOracle(file, view)
      const row = ['stringLiteral', start, stop, 0, `blockComment@0:${start}:0`]
      const fixed = Number(Boolean(flags & UnicodeEscape))
      const braced = Number(Boolean(flags & ExtendedUnicodeEscape))
      if (fixed || braced) row.push(fixed, braced)
      for (const goal of ['normal', 'regex', 'typeDelimiter', 'jsxTag']) {
        assert.equal(scan(0, goal), row.join('\t'), `${name} ${goal} ${raw}`)
      }
    }
  }
}
