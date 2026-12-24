import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { inventory } from './fixtures.mjs'
import { witnessInputs } from './witness_inputs.mjs'

const lean = (script, input) => execFileSync('env', [
  '-u', 'GIT_DIR', '-u', 'GIT_INDEX_FILE', '-u', 'GIT_WORK_TREE',
  'lake', 'env', 'lean', '--run', '../tools/typescript/' + script + '.lean',
], { cwd: new URL('../../lean/', import.meta.url), input, encoding: 'utf8', maxBuffer: 256 * 1024 * 1024 })

export function requirements() {
  const keys = new Set()
  for (const [id, modes] of inventory('full')) {
    for (const mode of modes) keys.add(id + ':' + mode)
  }
  return keys
}

export function collect(inputs) {
  if (!inputs.length) return []
  const bytes = inputs.map(([ext, text]) => ['source.' + ext, ...Buffer.from(text)].join(' ') + '\n')
  const rows = lean('WitnessMarks', bytes.join('')).trimEnd().split('\n')
  assert.equal(rows.length, inputs.length)
  return inputs.map(([ext, text], i) => ({ ext, text, marks: JSON.parse(rows[i]) }))
}

export function discover() {
  return collect(witnessInputs(JSON.parse(lean('FullTreeProbe'))))
}

export function coverage(rows) {
  const missing = requirements()
  let failed = 0
  for (const { ext, marks } of rows) {
    if (!marks) {
      failed++
      continue
    }
    const mode = ext === 'tsx' ? 'tsx' : 'ts'
    for (const [id] of marks) missing.delete(id + ':' + mode)
  }
  return { files: rows.length, failed, missing: [...missing] }
}

if (import.meta.main) {
  const rows = discover()
  console.error(JSON.stringify(coverage(rows)))
  process.stdout.write(JSON.stringify(rows) + '\n')
}
