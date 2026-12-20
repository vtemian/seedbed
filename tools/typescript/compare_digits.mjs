import assert from 'node:assert/strict'
import { compareProbeRows } from './compare_scan.mjs'
import { numberError, scanNumber } from './number.mjs'
import { parse, ts } from './oracle.mjs'

const prefix = 'const x = /*🍐*/'
const start = Buffer.byteLength(prefix)
const pos = start + 2
const markers = [['0b', 1177], ['0o', 1178], ['1e', 1124], ['0x', 1125]]

function expected(name, fragment) {
  return markers.map(([marker, missing]) => {
    const file = parse(name, prefix + marker + fragment + ';')
    const token = scanNumber(file, start)
    assert.equal(token.start, start)
    assert.equal(token.kind, ts.SyntaxKind.NumericLiteral)
    const [code, at] = token.errors[0] ?? []
    if (code === missing) {
      assert.equal(at, pos, file.text)
      return 'none'
    }
    if (code === 6188 || code === 6189) return numberError(code, at)
    if (code !== undefined) {
      assert.equal(marker, '1e', file.text)
      assert.deepEqual([code, at], [1351, token.stop], file.text)
    }
    assert.ok(token.stop > pos, file.text)
    return token.stop + ':' + Number(Boolean(token.flags & ts.TokenFlags.ContainsSeparator))
  })
}

const rows = []
function add(label, offset, bytes, fields) {
  rows.push({ label, input: [offset, ...bytes].join(' '), expected: fields.join('\t') })
}

const fragments = new Set(['', '01_01_01', '1_2__3', '0_7_8', 'Af_cD', '9_0_1_', '1'.repeat(256)])
for (const head of '0123456789ABCDEFabcdefg_.π') {
  for (const tail of ['', '0', '2', '8', 'f', '_', '_1', '_2', '_8', '_A', '__1', '_π', '.5']) {
    fragments.add(head + tail)
  }
}
for (const fragment of fragments) {
  const fields = expected('digits.ts', fragment)
  assert.deepEqual(expected('digits.tsx', fragment), fields, fragment)
  add(JSON.stringify(fragment), pos, Buffer.from(prefix + '0b' + fragment + ';'), fields)
}
for (const [offset, bytes, field] of [
  [0, [], 'none'], [1, [48], 'none'], [2, [48], 'none'], [0, [255], 'none'],
  [0, [48, 95, 49, 255], '3:1'], [1, [0, 49, 95, 255], 'numericSeparator:2'],
]) {
  add(`bytes ${bytes} at ${offset}`, offset, bytes, markers.map(() => field))
}

compareProbeRows('digits', rows, { leanOnly: true })
console.log('Compared digit runs in four radices on ' + rows.length + ' inputs')
