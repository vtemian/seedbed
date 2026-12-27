import { execFileSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { resolve } from 'node:path'
import { ts } from './oracle.mjs'
import { walk } from './corpus.mjs'

const root = resolve(import.meta.dirname, '../..')
const driver = resolve(root, process.env.TS_BENCH_DRIVER ?? 'target/release/examples/ts_corpus')
const repetitions = 7
const folders = process.argv.slice(2)
const files = folders.flatMap(folder => [...walk(resolve(folder))])
const out = execFileSync(driver, [String(repetitions)],
  { input: files.join('\n') + '\n', encoding: 'utf8', maxBuffer: 1 << 28 })
const rows = out.trimEnd().split('\n').map(line => line.split('\t'))
const sources = rows.filter(([kind]) => kind === 'accepted').map(([, path]) => [path, readFileSync(path, 'utf8')])
const size = sources.reduce((sum, [, text]) => sum + Buffer.byteLength(text), 0)
const times = rows.filter(([kind]) => kind === 'rep').map(([, ...cells]) => cells.map(Number))
if (times.length !== repetitions || !size) throw new Error('Empty or incomplete TypeScript benchmark')
const samples = [0, 1, 2].map(i => times.map(row => row[i] / 1e6))

function compiler() {
  const started = performance.now()
  for (const [path, text] of sources) {
    ts.createSourceFile(path, text, {
      languageVersion: ts.ScriptTarget.ESNext,
      jsDocParsingMode: ts.JSDocParsingMode.ParseNone,
    }, false, path.endsWith('.tsx') ? ts.ScriptKind.TSX : ts.ScriptKind.TS)
  }
  return performance.now() - started
}

compiler()
const parse = Array.from({ length: repetitions }, compiler)
console.log(`Driver ${driver}`)
console.log(`${files.length} files listed, ${sources.length} accepted, ${(size / 1e6).toFixed(2)} MB, median of ${repetitions}`)
const table = [['seedbed parse', samples[0]], ['seedbed checks', samples[1]], ['seedbed parse and checks', samples[2]],
  ['TypeScript createSourceFile', parse]]
for (const [name, values] of table) {
  values.sort((a, b) => a - b)
  const ms = values[Math.floor(values.length / 2)]
  const range = `${values[0].toFixed(1)}–${values.at(-1).toFixed(1)} ms`
  console.log(`${name.padEnd(28)}${ms.toFixed(1).padStart(10)} ms${(size / 1e3 / ms).toFixed(2).padStart(10)} MB/s   ${range}`)
}
