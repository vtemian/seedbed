import assert from 'node:assert/strict'
import { parse, ts } from './oracle.mjs'
import { scannerOracle } from './scanner.mjs'
import { sourceView } from './source.mjs'

const k = ts.SyntaxKind
const f = ts.TokenFlags
const prefix = '/*🍐*/<A p='
const full = Buffer.byteLength(prefix)

for (const [body, expected] of [
  ['"\\u0061\\u{62}"', 'stringLiteral\t13\t27\t0\t'],
  ['/*🍐\n*/"\\u0061\\u{62}"', 'stringLiteral\t22\t36\t1\tblockComment@13:22:1\t1\t1'],
  [' "\\8"', 'error\tnonOctalDecimalEscape\t15'],
  ['"🍐\n', 'error\tunterminatedString\t19'],
  ['if-x', 'kwIf\t13\t15\t0\t'],
  ['#if-x', 'privateIdentifier\t13\t16\t0\t'],
  ['>>=', 'greater\t13\t14\t0\t'],
]) {
  const file = parse('attribute.tsx', prefix + body)
  assert.equal(scannerOracle(file, sourceView(file))(full, 'jsxAttribute'), expected, body)
}

function check(gap, raw, value, flags = 0, issue, rest = '/>;') {
  const text = prefix + gap + raw + rest
  const start = full + Buffer.byteLength(gap)
  const stop = start + Buffer.byteLength(raw)
  const expected = issue ? [[issue[0], start + issue[1], start + issue[2]]] : []
  for (const name of ['attribute.ts', 'attribute.tsx']) {
    const file = parse(name, text)
    const view = sourceView(file)
    const s = ts.createScanner(ts.ScriptTarget.ESNext, true, file.languageVariant, text)
    s.setScriptKind(file.scriptKind)
    s.setTextPos(prefix.length)
    const errors = []
    s.setOnError(({ code }, length) => {
      errors.push([code, ...view.diagnostic({ start: s.getTextPos(), length })])
    })
    assert.equal(s.scanJsxAttributeValue(), k.StringLiteral, text)
    assert.equal(view.offset(s.getTokenFullStart()), full, text)
    assert.deepEqual([view.offset(s.getTokenStart()), view.offset(s.getTokenEnd())], [start, stop], text)
    assert.deepEqual([s.getTokenText(), s.getTokenValue(), s.getTokenFlags()], [raw, value, flags], text)
    assert.deepEqual(errors, expected, text)

    if (file.scriptKind !== ts.ScriptKind.TSX) continue
    const first = file.parseDiagnostics.slice(0, 1)
    assert.deepEqual(first.map(d => [d.code, ...view.diagnostic(d)]), expected, text)
    const node = file.statements[0].expression.attributes.properties[0].initializer
    assert.equal(node.kind, k.StringLiteral, text)
    assert.equal(view.offset(node.pos), full, text)
    assert.deepEqual(view.span(node), [start, stop], text)
    assert.deepEqual([view.raw(node), node.text, node.singleQuote], [raw, value, undefined], text)
    assert.equal(node.hasExtendedUnicodeEscape, Boolean(flags & f.ExtendedUnicodeEscape), text)
    assert.equal(Boolean(node.isUnterminated), Boolean(flags & f.Unterminated), text)
  }
}

for (const quote of ['"', "'"]) {
  const wrap = body => quote + body + quote
  const other = quote === '"' ? "'" : '"'
  const escapes = '\\u0041\\u{42}\\x43\\n'
  const escapedFlags = f.UnicodeEscape | f.ExtendedUnicodeEscape | f.HexEscape
  for (const body of [
    '', 'x', other, '🍐\0', '&gt;&#123;&#x7D;&unknown;', '<>{}/*a*/ //b',
    escapes, '\\8\\xG\\u{}', 'x\\', 'x\\\r\ny',
  ]) {
    check('', wrap(body), body)
  }
  for (const line of ['\n', '\r', '\r\n', '\u2028', '\u2029']) {
    const body = '🍐' + line + 'x'
    check('', wrap(body), body)
    check(line, wrap(escapes), 'ABC\n', f.PrecedingLineBreak | escapedFlags)
  }
  check(' ', wrap(escapes), 'ABC\n', escapedFlags)
  check('/*🍐\n*/', wrap('\\u{41}'), 'A', f.PrecedingLineBreak | f.ExtendedUnicodeEscape)
  check(' ', wrap('x\\' + quote), 'x' + quote)
  check('/*🍐*/', wrap('🍐\\8'), '🍐8', f.ContainsInvalidEscape, [1488, 5, 7])
  check(' ', wrap('🍐\\xG'), '🍐\\xG', f.ContainsInvalidEscape, [1125, 7, 7])
  check('', quote + '🍐\\', '🍐\\', f.Unterminated, [1002, 6, 6], '')
  check(' ', quote + '🍐', '🍐', f.Unterminated, [1002, 5, 5], '\r\nx' + quote + '/>;')
}

for (const [gap, raw, expected, spelling] of [
  ['', '{x}', k.OpenBraceToken, '{'], [' /*🍐*/', '<B/>', k.LessThanToken, '<'],
  ['', 'a-b', k.Identifier, 'a'], [' ', '>>', k.GreaterThanToken, '>'],
]) {
  const file = parse('attribute.tsx', prefix + gap + raw + '/>;')
  const view = sourceView(file)
  const s = ts.createScanner(ts.ScriptTarget.ESNext, true, file.languageVariant, file.text)
  s.setScriptKind(file.scriptKind)
  s.setTextPos(prefix.length)
  assert.equal(s.scanJsxAttributeValue(), expected, raw)
  assert.equal(s.getTokenText(), spelling, raw)
  assert.equal(view.offset(s.getTokenStart()), full + Buffer.byteLength(gap), raw)
  assert.equal(view.offset(s.getTokenEnd()), full + Buffer.byteLength(gap + spelling), raw)
}

if (import.meta.main) console.log('TypeScript JSX attribute probes passed')
