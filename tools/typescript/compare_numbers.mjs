import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { compareProbeRows } from './compare_scan.mjs'
import { scanNumber } from './number.mjs'
import { numberCases } from './number_cases.mjs'
import { parse, ts } from './oracle.mjs'
import { parseBytes, sourceView } from './source.mjs'

const errors = {
  1121: 'legacyOctal', 1124: 'digitExpected', 1125: 'hexDigitExpected',
  1126: 'unexpectedEndOfText', 1177: 'binaryDigitExpected', 1178: 'octalDigitExpected',
  1199: 'unterminatedUnicodeEscape', 1351: 'identifierAfterNumber', 1352: 'bigintExponent',
  1353: 'bigintFraction', 1489: 'leadingZero', 6188: 'numericSeparator',
  6189: 'consecutiveNumericSeparators',
}

function expected(file, pos) {
  const token = scanNumber(file, pos)
  assert.equal(token.start, pos)
  if (token.errors.length) {
    const [code, at] = token.errors[0]
    assert.ok(errors[code], 'Unexpected TS' + code + ' in ' + file.text)
    const error = errors[code] + ':' + at
    return [error, error]
  }
  const { kind, raw, stop, flags } = token
  const f = ts.TokenFlags
  const bases = { 0: 10, [f.BinarySpecifier]: 2, [f.OctalSpecifier]: 8, [f.HexSpecifier]: 16 }
  const radix = bases[flags & f.WithSpecifier]
  assert.ok(radix, raw)
  assert.equal(flags & ~(f.WithSpecifier | f.Scientific | f.ContainsSeparator), 0, raw)
  const separated = Number(Boolean(flags & f.ContainsSeparator))
  const fraction = Number(raw.includes('.'))
  let exponent = 'none'
  if (flags & f.Scientific) {
    assert.equal(radix, 10)
    const [, sign] = raw.match(/[eE]([+-]?)/)
    exponent = { '': 'unsigned', '+': 'plus', '-': 'minus' }[sign]
  }
  const bigint = kind === ts.SyntaxKind.BigIntLiteral
  const hit = [stop, radix, separated, fraction, exponent, Number(bigint)].join(':')
  return [hit, bigint ? hit : 'none']
}

const rows = []
function add(text, pos, fields) {
  const input = [pos, ...Buffer.from(text)].join(' ')
  rows.push({ label: JSON.stringify(text) + ' at byte ' + pos, input, expected: fields.join('\t') })
}

const prefix = '/*🍐*/'
const pos = Buffer.byteLength(prefix)
for (const raw of numberCases()) {
  const text = prefix + raw
  const fields = expected(parse('number.ts', text), pos)
  assert.deepEqual(expected(parse('number.tsx', text), pos), fields, text)
  add(text, pos, fields)
}
const count = rows.length
const observed = new Set(rows.map(row => row.expected.split(':')[0]))
for (const kind of Object.values(errors)) assert.ok(observed.has(kind), 'Missing diagnostic ' + kind)
for (const text of ['', '.', '..0', '._1', 'e2', '_1', '-1', '+1', ' 0', '０']) {
  add(text, 0, ['none', 'none'])
}

const root = new URL('../../crates/seedbed_typescript/resources/differences/number/', import.meta.url)
for (const [name, raw, code] of [
  ['numeric_literal__1.ts', '1.0n\\u{61}', 1353],
  ['numeric_literal__2.tsx', '1e0n\\u{61}', 1352],
]) {
  const file = parseBytes(name, readFileSync(new URL(name, root)))
  assert.equal(file.text, raw + ';\n')
  assert.deepEqual(scanNumber(file, 0).errors, [[code, 0, 4]])
  const view = sourceView(file)
  assert.deepEqual(file.parseDiagnostics.map(d => [d.code, ...view.diagnostic(d)]), [[code, 0, 4]])
  add(file.text, 0, ['identifierAfterNumber:3', 'identifierAfterNumber:3'])
}
compareProbeRows('numbers', rows, { leanOnly: true })
console.log('Compared ' + count + ' numeric literal scans with TS and TSX, plus 10 misses and 2 diagnostic differences')
