import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { jumpCases } from './cases_jumps.mjs'
import { strictCases } from './cases_strict.mjs'
import { loopCases } from './cases_loop.mjs'
import { variableCases } from './cases_variable.mjs'
import { dialectCases } from './cases_dialect.mjs'
import { diagnostics, parse } from './oracle.mjs'
import { sourceView } from './source.mjs'

const pairs = [...dialectCases, ...variableCases, ...loopCases, ...strictCases, ...jumpCases]
const cases = []
for (const [id, code, bad, selected, good, suffixes = ['ts', 'tsx']] of pairs) {
  let range = selected
  if (typeof selected === 'string') {
    const bytes = Buffer.from(bad)
    const start = bytes.indexOf(selected)
    assert.ok(start >= 0 && start === bytes.lastIndexOf(selected), id)
    range = [start, start + Buffer.byteLength(selected)]
  }
  for (const suffix of suffixes) {
    const name = 'check.' + suffix
    cases.push({ id, code, name, text: bad, range })
    cases.push({ id, code, name, text: good, range: null })
  }
}

const input = cases.map(({ name, text }) => [name, ...Buffer.from(text)].join(' ') + '\n').join('')
const results = execFileSync('env', [
  '-u', 'GIT_DIR', '-u', 'GIT_INDEX_FILE', '-u', 'GIT_WORK_TREE',
  'lake', 'env', 'lean', '--run', '../tools/typescript/CheckProbe.lean',
], { cwd: new URL('../../lean/', import.meta.url), input, encoding: 'utf8' }).trimEnd().split('\n')
assert.equal(results.length, cases.length)
const errors = []
for (const [i, { id, code, name, text, range }] of cases.entries()) {
  try {
    assert.doesNotMatch(text, /@ts-(?:expect-error|ignore|nocheck)\b/i)
    const file = parse(name, text)
    const { syntactic, later } = diagnostics(file)
    assert.deepEqual(syntactic.map(d => d.code), [])
    const view = sourceView(file)
    const spans = later.filter(d => d.code === code).map(d => view.diagnostic(d))
    assert.deepEqual(spans, range ? [range] : [])
    const result = JSON.parse(results[i])
    assert.notEqual(result, 'parse error')
    if (range && id === 'directives.directive_statement') {
      assert.equal(result.first[0], 'directives.non_simple_parameter')
      assert.deepEqual(result.all.filter(([key]) => key === id), [[id, range]])
    } else assert.deepEqual(result.first, range && [id, range])
  } catch (error) {
    errors.push([id, code, name, text, error.message].join(' '))
  }
}
assert.equal(errors.length, 0, errors.join('\n'))
console.log(`Matched ${pairs.length} syntax check pairs in ${cases.length} files`)
