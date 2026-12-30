import assert from 'node:assert/strict'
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
