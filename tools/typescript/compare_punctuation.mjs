import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'

export function punctuationData() {
  const output = execFileSync('env', [
    '-u', 'GIT_DIR', '-u', 'GIT_INDEX_FILE', '-u', 'GIT_WORK_TREE',
    'lake', 'env', 'lean', '--run', '../tools/typescript/Punctuators.lean',
  ], { cwd: new URL('../../lean/', import.meta.url), encoding: 'utf8' })
  const { spellings, collisions } = JSON.parse(output)
  assert.equal(spellings.length, 61)
  assert.equal(spellings.filter(p => p.ordinary).length, 59)
  assert.equal(new Set(spellings.map(p => p.kind)).size, spellings.length, 'Duplicate Lean kind')
  assert.equal(new Set(spellings.map(p => p.text)).size, spellings.length, 'Duplicate Lean spelling')
  for (const { kind, text, ordinary } of spellings) {
    assert.match(kind, /^[a-z][A-Za-z]+$/)
    assert.match(text, /^[!-~]{1,4}$/)
    assert.equal(typeof ordinary, 'boolean')
  }
  assert.equal(collisions.length, 45)
  return { spellings, collisions }
}

if (import.meta.main) {
  const { ts } = await import('./oracle.mjs')
  const { kindInfo } = await import('./kinds.mjs')
  const { punctuationKind } = await import('./scanner.mjs')
  const { punctuationCases } = await import('./punctuation_cases.mjs')
  const { compareProbeRows } = await import('./compare_scan.mjs')
  const { spellings, collisions } = punctuationData()
  const k = ts.SyntaxKind
  const expected = new Map()
  for (let id = k.FirstPunctuation; id <= k.LastPunctuation; id++) {
    const text = ts.tokenToString(id)
    assert.equal(kindInfo(id).role, 'punctuation')
    assert.equal(ts.stringToToken(text), id)
    expected.set(text, id !== k.HashToken && id !== k.BacktickToken)
  }
  assert.deepEqual(new Map(spellings.map(p => [p.text, p.ordinary])), expected)
  const texts = new Map(spellings.map(p => [p.kind, p.text]))
  for (const text of expected.keys()) assert.equal(texts.get(punctuationKind(ts.stringToToken(text))), text)
  const pairs = []
  for (const short of expected.keys()) {
    for (const long of expected.keys()) {
      if (long !== short && long.startsWith(short)) pairs.push([short, long])
    }
  }
  const actual = collisions.map(pair => pair.map(kind => texts.get(kind)))
  assert.deepEqual(actual.sort(), pairs.sort())
  console.log(`Lean and TypeScript agree on ${spellings.length} punctuators and ${pairs.length} prefix collisions`)
  const cases = punctuationCases(spellings)
  compareProbeRows('punct', cases.rows, { leanOnly: true })
  console.log(`Compared ${cases.rows.length} punctuation reads across ${cases.pairs} TS and TSX pairs and edge cases`)
}
