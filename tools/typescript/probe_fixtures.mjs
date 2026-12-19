import assert from 'node:assert/strict'
import { scanCases, treeCases } from './fixtures.mjs'

const alternatives = new Map([
  ['primary_expression.name', ['ts', 'tsx']],
  ['primary_expression.regex', ['ts', 'tsx']],
  ['primary_expression.jsx', ['tsx']],
])
const header = 'path\tmode\tbyte\tgoal\talternative\texpected\n'
const paths = ['expr/primary_expression__1.d.mts', 'expr/primary_expression__10.d.foo.ts',
  'jsx/primary_expression__1.tsx']
const first = `${paths[0]}\tts\t0\tnormal\tprimary_expression.name\tidentifier@1:2\n`
const last = `${paths[2]}\ttsx\t1\tjsxTag\tprimary_expression.jsx\tidentifier@1:2\n`
const table = header + first + first.replace(paths[0], paths[1]) +
  `${paths[1]}\tts\t3\tregex\tprimary_expression.regex\terror:unterminatedRegex@3\n` + last
const select = only => scanCases(table, paths, alternatives, only)
const selected = only => [...select(only).keys()]

assert.deepEqual(selected(), paths)
assert.deepEqual(selected('expr'), paths.slice(0, 2))
assert.deepEqual(selected('expr/primary_expression'), paths.slice(0, 2))
assert.deepEqual(selected('expr/primary_expression__1'), [paths[0]])
assert.deepEqual(selected('expr/primary_expression__10'), [paths[1]])
assert.deepEqual(select('expr').get(paths[1]), [
  [0, 'normal', 'identifier@1:2'], [3, 'regex', 'error:unterminatedRegex@3'],
])
for (const only of ['ex', 'expr/primary', 'expr/primary_expression__2']) {
  assert.throws(() => select(only))
}
assert.throws(() => scanCases(header, [], alternatives))
assert.throws(() => scanCases(table, paths.slice(1), alternatives))
assert.throws(() => scanCases(table, [...paths, 'expr/primary_expression__2.ts'], alternatives))
assert.throws(() => scanCases(table + first, paths, alternatives))
assert.throws(() => scanCases(table.slice(0, -1), paths, alternatives))
for (const path of ['bad.ts', 'expr/name__0.ts', 'expr/name__1.js']) {
  assert.throws(() => scanCases(header + first.replace(paths[0], path), [path], alternatives))
}
for (const [from, to] of [
  ['byte', 'pos'], ['\tts\t', '\ttsx\t'], ['\t0\t', '\t-1\t'], ['\t0\t', '\t1.5\t'],
  ['\t0\t', '\t9007199254740992\t'], ['\t0\t', '\t00\t'],
  ['normal', 'unknown'], ['primary_expression.name', 'primary_expression.jsx'],
  ['primary_expression.name', 'unknown.name'], ['identifier@1:2', 'identifier'],
]) {
  assert.throws(() => scanCases(table.replace(from, to), paths, alternatives))
}
assert.throws(() => scanCases(table.replace(last, ''), paths, alternatives, 'expr'))

const ast = `ast/${paths[0]}`
const reject = `reject/${paths[2]}`
const sources = new Map([[ast, Buffer.from('/*α*/a;')], [reject, Buffer.from('/x')]])
const good = `${ast}\tts\tprimary_expression.name\t0:7\t-\n`
const bad = `${reject}\ttsx\tprimary_expression.regex\tunterminatedRegex@0\t1161\n`
const trees = 'path\tmode\talternative\texpected\tdiagnostic\n' + bad + good
const read = (input, only) => treeCases(input, sources, alternatives, only)
assert.deepEqual(read(trees).map(x => [x.path, x.code]), [[ast, null], [reject, 1161]])
assert.equal(read(trees, 'expr/primary_expression__1').length, 1)
assert.deepEqual(read(trees, 'jsx').map(x => x.path), [reject])
assert.throws(() => read(trees, 'missing'))
assert.throws(() => read(trees + good))
assert.throws(() => read(trees.replace(good, '')))
assert.throws(() => read(trees.slice(0, -1)))
assert.throws(() => treeCases(trees.replace(bad, ''), new Map([[ast, sources.get(ast)]]), alternatives))
const other = new Map(alternatives).set('other.name', ['ts'])
assert.throws(() => treeCases(trees.replace('primary_expression.name', 'other.name'), sources, other))
for (const [from, to] of [
  ['diagnostic', 'code'], [ast, 'ast/unknown/name__1.ts'], ['\tts\t', '\ttsx\t'],
  ['primary_expression.name', 'primary_expression.jsx'], ['primary_expression.name', 'primary_expression.bad'],
  ['0:7', '3:7'], ['0:7', '7:6'], ['0:7', '0:9'], ['0:7', '0:01'], ['0:7', '0:1:2'],
  ['\t-\n', '\t1161\n'], ['1161', '-'], ['1161', '0'], ['1161', '9007199254740992'],
  ['unterminatedRegex', 'unexpectedByte'], ['unterminatedRegex', 'exhausted'], ['@0', '@3'],
]) {
  assert.throws(() => read(trees.replace(from, to), 'jsx'))
}
