import assert from 'node:assert/strict'
import { compareProbeRows } from './compare_scan.mjs'
import { numberError, scanNumber } from './number.mjs'
import { numberCases } from './number_cases.mjs'
import { parse, ts } from './oracle.mjs'

const prefix = 'const n = /*🍐*/'
const pos = Buffer.byteLength(prefix)
const flags = ts.TokenFlags
const bases = [flags.BinarySpecifier, flags.OctalSpecifier, flags.HexSpecifier]
const rows = []

function add(text, offset, fields) {
  const input = [offset, ...Buffer.from(text)].join(' ')
  rows.push({ label: text + ' at byte ' + offset, input, expected: fields.join('\t') })
}

const cases = new Set(['0x', '0x;', '0xAB_CDn', '0b12', '0b2', '0o8', '0o7__7', '0X_F'])
for (const raw of numberCases()) if (/^0[box]/i.test(raw)) cases.add(raw)
for (const raw of cases) {
  const text = prefix + raw
  const token = scanNumber(parse('prefix.ts', text), pos)
  assert.deepEqual(scanNumber(parse('prefix.tsx', text), pos), token, text)
  assert.equal(token.start, pos)
  const fields = ['none', 'none', 'none']
  const base = token.flags & flags.WithSpecifier
  if (raw.length === 2) {
    assert.equal(base, 0, text)
    assert.deepEqual(token.errors, [[1351, pos + 1, 1]], text)
  } else {
    const index = bases.indexOf(base)
    assert.notEqual(index, -1, text)
    const stop = token.stop - Number(token.kind === ts.SyntaxKind.BigIntLiteral)
    const separated = Number(Boolean(token.flags & flags.ContainsSeparator))
    fields[index] = token.errors.length ? numberError(...token.errors[0]) : stop + ':' + separated
  }
  add(text, pos, fields)
}
for (const raw of ['', '0', '0n', '0q1', '1xA', ' 0b1']) add(raw, 0, ['none', 'none', 'none'])

compareProbeRows('prefixed', rows, { leanOnly: true })
console.log('Compared binary, octal and hex integer readers on ' + rows.length + ' inputs')
