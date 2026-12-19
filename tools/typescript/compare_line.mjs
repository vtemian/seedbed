import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { resolve } from 'node:path'
import { lineCases } from './probe_line.mjs'

assert.ok(lineCases.length > 0, 'No line terminator probes')
const input = lineCases.map(({ text, pos }) => [pos, ...Buffer.from(text)].join(' ')).join('\n') + '\n'
const root = resolve(import.meta.dirname, '../..')
const suffix = process.platform === 'win32' ? '.exe' : ''
const env = { ...process.env }
for (const key of ['GIT_DIR', 'GIT_INDEX_FILE', 'GIT_WORK_TREE']) delete env[key]

function compare(name, command, args, cwd) {
  const result = execFileSync(command, args, { cwd, env, encoding: 'utf8', input, timeout: 60000 })
  const lines = result.split(/\r?\n/)
  assert.equal(lines.pop(), '', `${name} missing final newline`)
  assert.equal(lines.length, lineCases.length, `${name} result count`)
  for (const [i, { text, pos, end }] of lineCases.entries()) {
    assert.equal(lines[i], String(end ?? 'none'), `${name} at byte ${pos} of ${JSON.stringify(text)}`)
  }
}

const leanArgs = ['env', 'lean', '--run', '../tools/typescript/ScanProbe.lean', 'line']
compare('Lean', `lake${suffix}`, leanArgs, resolve(root, 'lean'))
compare('Rust', resolve(root, `target/debug/examples/ts_scan${suffix}`), ['line'], root)
console.log(`${lineCases.length} line terminator probes agree between Lean, Rust and TypeScript`)
