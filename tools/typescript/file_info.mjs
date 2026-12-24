import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { resolve } from 'node:path'

export function rustFileInfo(operation, samples) {
  const suffix = process.platform === 'win32' ? '.exe' : ''
  const driver = resolve(import.meta.dirname, `../../target/debug/examples/ts_scan${suffix}`)
  const input = samples.map(s => [operation, ...Buffer.from(s)].join(' ')).join('\n') + '\n'
  const rows = execFileSync(driver, ['file-info'], { input, encoding: 'utf8' }).split(/\r?\n/)
  assert.equal(rows.pop(), '', 'Rust file probe missing final newline')
  assert.equal(rows.length, samples.length, 'Rust file probe result count')
  return rows
}
