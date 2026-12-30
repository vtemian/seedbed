import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { resolve } from 'node:path'

const driver = resolve(import.meta.dirname, '../../../target/release/examples/ts_scan')

function natural(text, maximum = Number.MAX_SAFE_INTEGER) {
  const n = Number(text)
  assert.ok(/^\d+$/.test(text) && Number.isSafeInteger(n) && n <= maximum, 'Invalid driver number')
  return n
}

function result(line, size) {
  const [kind, ...rest] = line.split('\t')
  if (kind === 'ok' && rest.length === 2) {
    const stop = natural(rest[0])
    const tokens = natural(rest[1])
    assert.ok(stop === size && tokens > 0, 'Missing EOF')
    return { kind, stop, tokens }
  }
  if (kind === 'lexical' && rest.length === 2 && /^[a-z][A-Za-z0-9]*$/.test(rest[0])) {
    return { kind, name: rest[0], start: natural(rest[1], size) }
  }
  if (kind === 'syntax' && rest.length === 1) return { kind, start: natural(rest[0], size) }
  if (kind === 'check' && rest.length === 3) {
    const stop = natural(rest[2], size)
    return { kind, priority: natural(rest[0]), start: natural(rest[1], stop), stop }
  }
  if (kind === 'limit' && rest.length === 1 && ['depth', 'nesting', 'size'].includes(rest[0])) {
    return { kind, reason: rest[0] }
  }
  if (['miss', 'pending'].includes(kind) && !rest.length) return { kind }
  throw new Error(`Invalid js-corpus response ${line}`)
}

export function decode(text, batch) {
  const rows = text.split('\n')
  assert.equal(rows.pop(), '', 'Truncated driver output')
  assert.equal(rows.length, batch.length, 'Incorrect number of results')
  return rows.map((row, i) => result(row, batch[i].bytes.length))
}

export function encode({ id, goal, bytes }) {
  assert.ok(/\.(?:[cm]?js|jsx)$/.test(id) && !/[\r\n\t]/.test(id), 'Invalid JavaScript path')
  assert.ok(['script', 'module'].includes(goal) && Buffer.isBuffer(bytes))
  return [Buffer.from(`${id}\t${goal}\t${bytes.length}\n`), bytes]
}

function answers(batch) {
  const input = Buffer.concat(batch.flatMap(encode))
  const run = spawnSync('bash', ['-c', 'ulimit -v 2097152 && exec "$0" js-corpus', driver], {
    input, encoding: 'utf8', timeout: batch.length === 1 ? 20000 : 90000, killSignal: 'SIGKILL',
  })
  if (run.error && run.error.code !== 'ETIMEDOUT') throw run.error
  if (!run.error && run.status === 0) return decode(run.stdout, batch)
  if (run.status !== null) throw new Error(`Driver failed (${run.status}) ${run.stderr}`)
  if (batch.length === 1) {
    return [{ kind: 'driver', reason: run.error?.code ?? run.signal }]
  }
  const mid = Math.floor(batch.length / 2)
  return [...answers(batch.slice(0, mid)), ...answers(batch.slice(mid))]
}

function* completed(batch) {
  const rows = answers(batch)
  for (const [i, source] of batch.entries()) yield { source, result: rows[i] }
}

export function* parseCases(sources) {
  let batch = []
  let size = 0
  for (const source of sources) {
    if (batch.length && (batch.length >= 256 || size + source.bytes.length > 4 * 1024 * 1024)) {
      yield* completed(batch)
      batch = []
      size = 0
    }
    batch.push(source)
    size += source.bytes.length
  }
  if (batch.length) yield* completed(batch)
}
