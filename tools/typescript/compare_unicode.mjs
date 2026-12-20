import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'

const limit = 0x110000

function validate(ranges, ascii) {
  assert.ok(Array.isArray(ranges) && ranges.length, 'Missing identifier ranges')
  let end = -2
  for (const pair of ranges) {
    assert.ok(Array.isArray(pair) && pair.length === 2, 'Expected a pair of code points')
    const [lo, hi] = pair
    assert.ok(Number.isInteger(lo) && Number.isInteger(hi) && end + 1 < lo &&
      lo <= hi && hi < limit && (hi < 0xd800 || lo > 0xdfff), `Invalid identifier range ${pair}`)
    end = hi
  }
  assert.ok(Array.isArray(ascii) && ascii.length, 'Missing ASCII identifier positions')
  for (const [i, cp] of ascii.entries()) {
    assert.ok(Number.isInteger(cp) && cp >= 0 && cp < 128 && (!i || cp > ascii[i - 1]),
      `Invalid ASCII identifier position ${cp}`)
  }
}

export function unicodeData() {
  const output = execFileSync('env', [
    '-u', 'GIT_DIR', '-u', 'GIT_INDEX_FILE', '-u', 'GIT_WORK_TREE',
    'lake', 'env', 'lean', '--run', '../tools/typescript/Unicode.lean',
  ], { cwd: new URL('../../lean/', import.meta.url), encoding: 'utf8' })
  const data = JSON.parse(output)
  assert.equal(data.version, '15.1.0')
  validate(data.start, data.asciiStart)
  validate(data.part, data.asciiPart)
  return data
}

if (import.meta.main) {
  const { ts } = await import('./oracle.mjs')
  const data = unicodeData()
  function compare(test, ranges, ascii) {
    const included = new Uint8Array(limit)
    for (const [lo, hi] of ranges) included.fill(1, Math.max(128, lo), hi + 1)
    for (const cp of ascii) included[cp] = 1
    let count = 0
    for (let cp = 0; cp < limit; cp++) {
      const actual = test(cp, ts.ScriptTarget.ESNext, ts.LanguageVariant.Standard)
      const expected = included[cp] === 1
      if (actual !== expected) assert.equal(actual, expected, `${test.name} U+${cp.toString(16).toUpperCase()}`)
      count += included[cp]
    }
    return count
  }
  const start = compare(ts.isIdentifierStart, data.start, data.asciiStart)
  const part = compare(ts.isIdentifierPart, data.part, data.asciiPart)
  console.log(`Lean and TypeScript agree on ${limit} code points (${start} starts, ${part} parts)`)
}
