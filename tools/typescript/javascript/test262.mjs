import assert from 'node:assert/strict'
import { closeSync, openSync, writeFileSync } from 'node:fs'
import { parseCases } from './batch.mjs'
import { suite } from './test262_cases.mjs'

export function outcome(negative, result) {
  const reject = negative?.phase === 'parse'
  if (result.kind === 'ok') return reject ? 'unexpectedAcceptance' : 'accepted'
  if (['lexical', 'syntax', 'check'].includes(result.kind)) {
    return reject ? 'rejected' : 'unexpectedRejection'
  }
  return 'unresolved'
}

export function originalRange(added, result) {
  if (result.start === undefined || result.start < added) return null
  return [result.start - added, (result.stop ?? result.start) - added]
}

function run({ rev, files, fixtures, cases }, destination) {
  const counts = {}
  let unresolved = 0
  let total = 0
  for (const { source, result } of parseCases(cases())) {
    const { bytes, ...test } = source
    const decision = outcome(test.negative, result)
    const range = originalRange(test.added, result)
    const row = { ...test, size: bytes.length, result, range, decision }
    if (destination !== undefined) writeFileSync(destination, JSON.stringify(row) + '\n')
    const group = counts[test.group] ??= {}
    group[decision] = (group[decision] ?? 0) + 1
    if (decision === 'unresolved' || test.group === 'unknown') unresolved++
    total++
  }
  assert.ok(total >= files, 'Missing test cases')
  const report = { rev, files, fixtures, total, counts, unresolved }
  console.log(JSON.stringify(report))
  assert.equal(unresolved, 0, 'Unresolved test262 cases')
}

if (import.meta.main) {
  const [root, report] = process.argv.slice(2)
  assert.ok(root, 'Expected a test262 checkout')
  const inputs = suite(root)
  const destination = report ? openSync(report, 'wx') : undefined
  try {
    run(inputs, destination)
  } finally {
    if (destination !== undefined) closeSync(destination)
  }
}
