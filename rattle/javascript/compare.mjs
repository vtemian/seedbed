import { spawnSync } from 'node:child_process'
import { mkdtempSync, readdirSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { compare, reference } from '../typescript/oracle.mjs'

const [group, bin] = process.argv.slice(2)
if (!bin) throw Error('Expected fixtures, corpus or bench and a binary directory')
const totals = [0, 0]
let differences = 0

function test(path, status) {
  for (const mode of ['tokens', 'tree']) {
    const expected = reference(path, mode)
    if (!compare(path, mode, join(bin, mode), status, expected)) differences++
    if (mode === 'tree') totals[expected.status]++
  }
}

function fixtures(dir) {
  let index = 0
  function example(source, status = 0, ext = 'js') {
    const path = join(dir, 'case-' + index++ + '.' + ext)
    writeFileSync(path, source)
    const before = differences
    test(path, status)
    if (before !== differences) console.error(JSON.stringify(source))
  }

  for (const source of [
    '', '\ufeff// line\r\n', '#!/usr/bin/env node\nconsole.log("hi")',
    '/* π */ const 𐐀 = 0xA_Fn; let \\u0061 = 1_000.0e2;',
    'const type = ({readonly: 3, public: true}); type.readonly ??= 4;',
    'const div = x / y / z; if (div) /a[\\/]b/giu.test(s);',
    'const t = tag`a${`b${x}`}c`; const r = /[a-z]+/v;',
    'function f(x = a ? b : c, ...ys) { return () => ({x, ys}) }',
    'function* g(xs) { yield* xs; yield\n42 }',
    'async function* f(xs) { for await (const x of xs) yield await x }',
    'class C extends B { #x = 0; static { init() } get x() { return this.#x } }',
    'const {x, y: z = 2, ...rest} = obj; let [first,,...tail] = xs;',
    'try { throw new Error() } catch { debugger } finally { close() }',
    'for (let i=0; i<10; i++) { if (i%2) continue; sum += i }',
    'switch(x) { case 1: break; default: x >>>= 2 }',
    'obj?.[key]?.(x) ?? fallback; f<T>(x); a << b >> c;',
    'const view = <X/>; export {}; await f<T>(x)',
    'import type from "m"; export {type as T};',
    'import * as ns from "m"; export default ns.type',
    'import {type as t} from "m"; const x = t.private;',
    'const value = /* a */ 1\u2028value\u2029++value'
  ]) example(source)
  example('import x from "./m.js"; export default await x();', 0, 'mjs')
  example('module.exports = require("./x")?.value;', 0, 'cjs')
  example('const x = <><A b="&amp;" {...p}>{/x/.test(s)}</A>π</>;', 0, 'jsx')
  example('const x = <X/>===y;', 0, 'jsx')
  for (const source of [
    'const x = ;', 'function f(', 'function f( {', 'function f();',
    'let x = "unterminated', '/* open', 'const x = /abc',
    'let π: number = 1', 'function f(x: A.B<C>){}', 'function f<T>(x) {}',
    'interface X {}', 'enum E {}', 'namespace M {}', 'type T = string',
    'class X implements I {}', 'class X { private x }', 'function f(a);',
    'function f(x?) {}', 'a!', 'x as T', 'x satisfies T', 'export = x',
    'import type T from "m"', 'import {type T} from "m"', 'export type {x}', 'export {type x}'
  ]) example(source, 1)
  example('<X></Y>', 1, 'jsx')
  const ops = '|| ?? && | ^ & == != === !== < > <= >= in instanceof << >> >>> + - * / % **'.split(' ')
  for (const a of ops) for (const b of ops) example('x ' + a + ' y ' + b + ' z')
}

function corpus() {
  const dist = '../typescript/node_modules/rxjs/dist'
  const paths = ['esm', 'cjs'].flatMap(format => {
    const root = join(dist, format)
    return readdirSync(root, { recursive: true }).filter(file => file.endsWith('.js'))
      .sort().map(file => join(root, file))
  })
  if (!paths.length) throw Error('No RxJS files')
  return paths
}

function bench(paths) {
  const run = spawnSync(join(bin, 'bench'), [], { encoding: 'utf8', input: paths.join('\n') + '\n' })
  if (run.error) throw run.error
  if (run.status !== 0) throw Error('Benchmark failed ' + run.stderr)
  const rows = run.stdout.trimEnd().split('\n')
  for (const [i, path] of paths.entries()) {
    const tokens = reference(path, 'tokens').rows
    const tree = reference(path, 'tree')
    const bytes = tokens.at(-1).split(' ')[2]
    const row = ['file', path, bytes, tokens.length, tree.rows.length].join('\t')
    if (tree.status || rows[i] !== row) throw Error('Unexpected counts for ' + path)
  }
  const times = rows.slice(paths.length).map(row => {
    const [label, scan, tree] = row.split('\t')
    if (label !== 'rep' || !(scan > 0 && tree > 0)) throw Error('Invalid sample ' + row)
    return [scan / 1e6, tree / 1e6]
  })
  if (times.length !== 8) throw Error('Missing samples')
  const best = i => Math.min(...times.slice(1).map(pair => pair[i])).toFixed(3)
  console.log(paths.length, 'files, best of 7 in ms, tokenize', best(0), 'parse_checked', best(1))
}

if (group === 'bench') {
  bench(corpus())
} else {
  if (group === 'fixtures') {
    const dir = mkdtempSync(join(tmpdir(), 'seedbed-js-'))
    try { fixtures(dir) } finally { rmSync(dir, { recursive: true, force: true }) }
  } else if (group === 'corpus') {
    for (const path of corpus()) test(path, 0)
  } else throw Error('Unknown group ' + group)
  console.log(group, totals[0], 'accepted,', totals[1], 'rejected,', differences, 'token or tree mismatches')
  if (differences) process.exitCode = 1
}
