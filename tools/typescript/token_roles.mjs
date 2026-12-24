import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'

const output = execFileSync('env', [
  '-u', 'GIT_DIR', '-u', 'GIT_INDEX_FILE', '-u', 'GIT_WORK_TREE',
  'lake', 'env', 'lean', '--run', '../tools/typescript/Tokens.lean',
], { cwd: new URL('../../lean/', import.meta.url), encoding: 'utf8' })
const data = JSON.parse(output)
assert.ok(data && typeof data === 'object' && !Array.isArray(data), 'Invalid Lean token data')
export const { goals, rows } = data
export const roles = ['Ordinary', 'Property', 'GenericType']
assert.ok(Array.isArray(goals) && goals.length, 'Missing Lean scanner goals')
for (const goal of goals) assert.match(goal, /^[a-z][a-zA-Z0-9]*$/)
assert.equal(new Set(goals).size, goals.length, 'Duplicate Lean scanner goal')
assert.ok(Array.isArray(rows) && rows.length, 'Missing Lean token kinds')
const byKind = new Map()
for (const row of rows) {
  assert.ok(Array.isArray(row) && row.length === 2, 'Invalid Lean token row')
  const [token, flags] = row
  assert.match(token, /^[a-z][a-zA-Z0-9]*$/)
  assert.ok(!byKind.has(token), 'Duplicate Lean token kind')
  assert.ok(Array.isArray(flags) && flags.length === roles.length, token)
  assert.ok(flags.every(value => typeof value === 'boolean'), token)
  byKind.set(token, flags)
}

export function acceptsName(kind, role) {
  return byKind.get(kind)?.[roles.indexOf(role)] === true
}

export function checkNameToken({ goal, kind }, role, label, expectedGoal = 'normal') {
  assert.equal(goal, expectedGoal, label)
  assert.ok(acceptsName(kind, role), `${label} invalid ${role} name ${kind}`)
}
