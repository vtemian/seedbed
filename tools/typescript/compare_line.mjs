import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { lineCases } from './probe_line.mjs'

assert.ok(lineCases.length > 0, 'No line terminator probes')
const input = lineCases.map(({ text, pos }) => [pos, ...Buffer.from(text)].join(' ')).join('\n') + '\n'
const result = execFileSync('env', [
  '-u', 'GIT_DIR', '-u', 'GIT_INDEX_FILE', '-u', 'GIT_WORK_TREE',
  'lake', 'env', 'lean', '--run', '../tools/typescript/LineProbe.lean',
], { cwd: new URL('../../lean/', import.meta.url), encoding: 'utf8', input, timeout: 60000 })
const lines = result.split('\n')
assert.equal(lines.pop(), '')
assert.equal(lines.length, lineCases.length)
for (const [i, { text, pos, end }] of lineCases.entries()) {
  assert.equal(lines[i], String(end ?? 'none'), `Lean at byte ${pos} of ${JSON.stringify(text)}`)
}
console.log(`${lines.length} line terminator probes agree between Lean and TypeScript`)
