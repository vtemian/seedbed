import assert from 'node:assert/strict'
import { compareProbeRows } from './compare_scan.mjs'
import { parse } from './oracle.mjs'
import { stringDiagnostics, stringExpected } from './string.mjs'
import { stringCases } from './string_cases.mjs'

const rows = []
function add(bytes, pos, expected, label = JSON.stringify(bytes)) {
  const input = [pos, ...bytes].join(' ')
  rows.push({ label: label + ' at byte ' + pos, input, expected })
}

const prefix = '/*🍐*/'
const pos = Buffer.byteLength(prefix)
for (const raw of stringCases()) {
  const text = prefix + raw
  const expected = stringExpected(parse('string.ts', text), pos)
  assert.equal(stringExpected(parse('string.tsx', text), pos), expected, text)
  add(Buffer.from(text), pos, expected, JSON.stringify(text))
}
const count = rows.length
const observed = new Set(rows.map(row => row.expected.split(':')[0]))
for (const kind of Object.values(stringDiagnostics)) assert.ok(observed.has(kind), 'Missing diagnostic ' + kind)
const flags = new Set(rows.filter(row => row.expected.startsWith(pos + ':'))
  .map(row => row.expected.split(':').slice(2, 6).join(':')))
for (const quote of [34, 39]) {
  for (let bits = 0; bits < 8; bits++) {
    const key = [quote, bits & 1, (bits >> 1) & 1, bits >> 2].join(':')
    assert.ok(flags.has(key), 'Missing string flags ' + key)
  }
}
for (const text of ['', 'a', '0', ' "x"', '/*"x"*/', '‘x’', '`x`', '\\x41', '\0']) {
  add(Buffer.from(text), 0, 'none', JSON.stringify(text))
}
add([39], 2, 'none')
const misses = rows.length - count
for (const quote of [34, 39]) {
  for (const bad of [[0x80], [0xc0, 0x80], [0xc2], [0xed, 0xa0, 0x80], [0xf4, 0x90, 0x80, 0x80]]) {
    add([quote, 97, ...bad, quote], 0, 'invalidUtf8:2')
    add([0, quote, 92, ...bad, quote], 1, 'invalidUtf8:3')
    add([quote, 92, 56, ...bad, quote], 0, 'nonOctalDecimalEscape:1')
    add([quote, quote, ...bad], 0, '0:2:' + quote + ':0:0:0:')
  }
}

compareProbeRows('strings', rows)
console.log('Compared ' + count + ' string literals with TS and TSX, plus ' + misses +
  ' misses and ' + (rows.length - count - misses) + ' malformed byte inputs')
