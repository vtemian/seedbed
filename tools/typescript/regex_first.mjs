import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'

const driver = new URL('../../target/debug/examples/ts_scan', import.meta.url).pathname
const encode = lines => lines.join('\n') + '\n'

export function leanReports(literals) {
  const out = execFileSync('env', [
    '-u', 'GIT_DIR', '-u', 'GIT_INDEX_FILE', '-u', 'GIT_WORK_TREE',
    'lake', 'env', 'lean', '--run', '../tools/typescript/RegexIssues.lean',
  ], { cwd: new URL('../../lean/', import.meta.url), encoding: 'utf8', maxBuffer: 1 << 28,
    input: encode(literals.map(raw => Buffer.from(raw).join(' '))) })
  const rows = out.trimEnd().split('\n').map(line => JSON.parse(line))
  assert.equal(rows.length, literals.length)
  return rows
}

function first(reports) {
  let best = null
  let previous = -1
  for (const [, start, stop, rank] of reports) {
    if (start === previous) continue
    previous = start
    if (!best || start < best[0] || (start === best[0] && rank < best[2])) best = [start, stop, rank]
  }
  return best
}

export function compareFirst(literals, reports) {
  const out = execFileSync(driver, ['rule'], { encoding: 'utf8', maxBuffer: 1 << 28,
    input: encode(literals.map(raw => ['ts', 'full/checks/ts', 0, ...Buffer.from(raw + ';')].join(' '))) })
  const rows = out.trimEnd().split('\n')
  assert.equal(rows.length, literals.length)
  const differences = []
  for (const [i, raw] of literals.entries()) {
    const hit = JSON.parse(rows[i].split('\x1f')[0]).first
    const actual = hit && [...hit[1], hit[2]]
    const expected = first(reports[i])
    if (JSON.stringify(actual) !== JSON.stringify(expected)) {
      differences.push(JSON.stringify({ raw, expected, actual }))
    }
  }
  assert.equal(differences.length, 0, differences.length + '\n' + differences.slice(0, 20).join('\n'))
}
