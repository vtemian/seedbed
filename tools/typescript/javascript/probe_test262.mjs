import assert from 'node:assert/strict'
import { decode, encode } from './batch.mjs'
import { originalRange, outcome } from './test262.mjs'
import { featureGroups, variants } from './test262_cases.mjs'

const groups = featureGroups(`## Proposed language features
import-defer
## Standard language features
class  # inline
explicit-resource-management
## Test-Harness Features
IsHTMLDDA
`)
const input = header => Buffer.from(`\uFEFF/*---\r\n${header}\r\n---*/π;\r\n`)
const cases = header => variants('test/example.js', input(header), groups)
const metadata = `description: |
  flags: [onlyStrict]
features:
  - class
negative:
  phase: parse
  type: SyntaxError`
const [original, strict] = cases(metadata)
assert.deepEqual(original.bytes, input(metadata))
assert.equal(original.goal, 'script')
assert.equal(original.group, 'standard')
assert.deepEqual(original.negative, { phase: 'parse', type: 'SyntaxError' })
assert.deepEqual(strict.bytes.subarray(strict.added), original.bytes)
assert.equal(strict.bytes.subarray(0, strict.added).toString(), '"use strict";\n')
for (const line of ['\r', '\u2028', '\u2029']) {
  const bytes = Buffer.from(['/*---', 'flags: [raw]', 'features: [class]', '---*/', 'π'].join(line))
  const rows = variants('terminators', bytes, groups)
  assert.equal(rows.length, 1)
  assert.deepEqual(rows[0].bytes, bytes)
}

for (const [flags, goal, variant] of [
  ['raw', 'script', 'original'], ['module, raw', 'module', 'original'],
  ['module', 'module', 'original'], ['onlyStrict', 'script', 'strict'], ['noStrict', 'script', 'original'],
]) {
  const results = cases(`flags: [${flags}]`)
  assert.deepEqual(results.map(x => [x.goal, x.variant]), [[goal, variant]])
}
assert.equal(cases('features: [import-defer, class]')[0].group, 'proposal')
assert.equal(cases('features: [explicit-resource-management]')[0].group, 'later')
assert.equal(cases('features: [future]')[0].group, 'unknown')
assert.equal(cases('features: [IsHTMLDDA]')[0].group, 'standard')
for (const header of ['flags: [onlyStrict, noStrict]', 'flags: [module, onlyStrict]',
  'flags: raw', 'flags: []\nflags: [raw]', 'negative: {phase: runtime}', 'negative: {phase: link, type: E}',
  'features: [1]', 'features: &a [class]\nflags: *a']) {
  assert.throws(() => cases(header))
}
assert.throws(() => variants('missing', Buffer.from('1'), groups))
assert.throws(() => variants('utf8', Buffer.from([255]), groups))

const source = { id: 'case.js', goal: 'script', bytes: Buffer.from('π\n') }
assert.equal(Buffer.concat(encode(source)).toString(), 'case.js\tscript\t3\nπ\n')
assert.throws(() => encode({ ...source, id: 'case.ts' }))
assert.throws(() => encode({ ...source, id: 'a\nb.js' }))
assert.throws(() => encode({ ...source, goal: 'auto' }))
assert.deepEqual(decode('ok\t3\t2\nsyntax\t2\n', [source, source]), [
  { kind: 'ok', stop: 3, tokens: 2 }, { kind: 'syntax', start: 2 },
])
for (const line of ['ok\t3\t0\n', 'ok\t2\t1\n', 'syntax\t4\n', 'syntax\t2',
  'check\t352\t2\t1\n', 'syntax\t1\nmiss\n', 'unknown\n', '']) {
  assert.throws(() => decode(line, [source]))
}
for (const line of ['lexical\tinvalidUtf8\t1', 'syntax\t3', 'check\t352\t1\t2']) {
  const [answer] = decode(line + '\n', [source])
  assert.equal(outcome(original.negative, answer), 'rejected')
  for (const phase of ['runtime', 'resolution']) assert.equal(outcome({ phase }, answer), 'unexpectedRejection')
}
for (const kind of ['driver', 'limit', 'miss', 'pending']) {
  assert.equal(outcome(original.negative, { kind }), 'unresolved')
  assert.equal(outcome(null, { kind }), 'unresolved')
}
assert.equal(outcome(original.negative, { kind: 'ok' }), 'unexpectedAcceptance')
assert.equal(outcome({ phase: 'runtime' }, { kind: 'ok' }), 'accepted')
assert.deepEqual(originalRange(14, { start: 16, stop: 17 }), [2, 3])
assert.deepEqual(originalRange(14, { start: 14 }), [0, 0])
assert.equal(originalRange(14, { start: 0 }), null)
