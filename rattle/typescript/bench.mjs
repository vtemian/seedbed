import { spawnSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { performance } from 'node:perf_hooks'
import ts from 'typescript'
import { corpus, parse } from './oracle.mjs'

const paths = corpus()
const inputs = paths.map(path => ({ path, source: readFileSync(path, 'utf8') }))

function tokenCount(source) {
  const scanner = ts.createScanner(ts.ScriptTarget.Latest, false, ts.LanguageVariant.Standard, source)
  let count = 1
  while (scanner.scan() !== ts.SyntaxKind.EndOfFileToken) count++
  return count
}

function accepted(path, source) {
  const root = parse(path, source)
  if (root.parseDiagnostics.length) throw Error(`TypeScript rejected ${path}`)
  return root
}

let expectedTokens = 0
let expectedNodes = 0
let bytes = 0
const manifest = inputs.map(({ path, source }) => {
  const size = Buffer.byteLength(source)
  const count = tokenCount(source)
  let nodes = 0
  function visit(node) {
    nodes++
    ts.forEachChild(node, visit)
  }
  visit(accepted(path, source))
  bytes += size
  expectedTokens += count
  expectedNodes += nodes
  return ['file', path, size, count, nodes].join('\t')
})

function compiler() {
  const samples = []
  for (let i = 0; i < 8; i++) {
    let count = 0
    const start = performance.now()
    for (const { source } of inputs) count += tokenCount(source)
    const scanned = performance.now()
    for (const { source, path } of inputs) accepted(path, source)
    const end = performance.now()
    if (count !== expectedTokens) throw Error('Scanner count changed')
    samples.push([scanned - start, end - scanned])
  }
  return samples
}

function rattle() {
  const run = spawnSync(process.argv[2], [], { input: paths.join('\n') + '\n', encoding: 'utf8' })
  if (run.error) throw run.error
  if (run.status !== 0) throw Error(`Benchmark failed ${run.status} ${run.signal} ${run.stderr}`)
  const rows = run.stdout.trimEnd().split('\n')
  for (const [i, expected] of manifest.entries()) {
    if (rows[i] !== expected) throw Error(`Expected ${expected}, received ${rows[i]}`)
  }
  if (rows.length !== paths.length + 8) throw Error('Incorrect sample count')
  return rows.slice(paths.length).map(row => {
    const [label, ...values] = row.split('\t')
    if (label !== 'rep' || values.length !== 4) throw Error(row)
    const times = values.map(ns => Number(ns) / 1e6)
    if (!times.every(ms => Number.isFinite(ms) && ms > 0)) throw Error(row)
    return times
  })
}

function best(samples) {
  return samples[0].map((_, i) => Math.min(...samples.slice(1).map(row => row[i])))
}

function median(rounds) {
  return rounds[0].map((_, i) => {
    const xs = rounds.map(row => row[i]).sort((a, b) => a - b)
    return ((xs[2] + xs[3]) / 2).toFixed(3)
  })
}

if (!paths.length || !process.argv[2]) throw Error('Expected corpus and benchmark executable')
console.log(process.version, ts.version, paths.length, 'files', bytes, 'bytes', expectedTokens,
  'tokens', expectedNodes, 'nodes')
const native = []
const js = []
for (let i = 0; i < 6; i++) {
  if (i % 2 === 0) native.push(best(rattle()))
  js.push(best(compiler()))
  if (i % 2 === 1) native.push(best(rattle()))
  console.log('round', i + 1, ...[...native[i], ...js[i]].map(ms => ms.toFixed(3)))
}
console.log('Rattle ms     scan, parse, check, parse_checked', ...median(native))
console.log('TypeScript ms scan, createSourceFile', ...median(js))
