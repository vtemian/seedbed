import assert from 'node:assert/strict'
import { compareProbeRows } from './compare_scan.mjs'
import { numberError, scanNumber } from './number.mjs'
import { parse, ts } from './oracle.mjs'

const prefix = 'const a = /*🍐*/'
const start = Buffer.byteLength(prefix)
const rows = []

function expected(name, text, part) {
  const fields = ['none', 'none', 'none', 'none']
  const token = scanNumber(parse(name, text), start)
  const { Octal, ContainsLeadingZero, ContainsSeparator, Scientific } = ts.TokenFlags
  const legacy = token.flags & (Octal | ContainsLeadingZero)
  if (legacy) {
    assert.equal(part, 0)
    assert.equal(token.errors[0][0], legacy === Octal ? 1121 : 1489)
    assert.match(token.raw, /^0[0-9]+$/)
    fields[0] = (start + 1) + ':0'
    fields[3] = token.stop + ':' + Number(legacy === Octal)
  } else if (token.errors.length) {
    const [code, at] = token.errors[0]
    assert.ok([6188, 6189, 1124].includes(code), text)
    fields[part] = numberError(code, at)
  } else {
    const separated = Number(Boolean(token.flags & ContainsSeparator))
    fields[part] = token.stop + ':' + separated
    if (part === 2) {
      assert.ok(token.flags & Scientific)
      const [, sign] = token.raw.match(/^1[eE]([+-]?)/)
      fields[part] += ':' + { '': 'unsigned', '+': 'plus', '-': 'minus' }[sign]
    }
  }
  return fields.join('\t')
}

function probe(part, raw) {
  const head = prefix + (part === 0 ? '' : '1')
  const text = head + raw + ';'
  const fields = expected('parts.ts', text, part)
  assert.equal(expected('parts.tsx', text, part), fields, text)
  rows.push({ label: text, input: [Buffer.byteLength(head), ...Buffer.from(text)].join(' '), expected: fields })
}

for (const raw of ['00', '01', '07_7', '077', '078', '08', '09_1', '000009', '00000', '0_0', '0__1']) {
  probe(0, raw)
}
for (const digits of ['', '_', '_1', '0', '9', '123', '1_2_3', '1_', '1__2', '1_2__3', '1_2_']) {
  if (/^[0-9]/.test(digits)) probe(0, digits)
  probe(1, '.' + digits)
  for (const mark of ['e', 'E']) {
    for (const sign of ['', '+', '-']) probe(2, mark + sign + digits)
  }
}
for (const text of ['', '_', '+1', '-1', 'π', '０', ' 0']) {
  rows.push({ label: JSON.stringify(text), input: [0, ...Buffer.from(text)].join(' '),
    expected: 'none\tnone\tnone\tnone' })
}
compareProbeRows('decimal', rows, { leanOnly: true })
console.log('Checked ' + rows.length + ' decimal component requests')
