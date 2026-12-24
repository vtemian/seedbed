import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { isDeepStrictEqual } from 'node:util'
import { treeFixtures } from './fixtures.mjs'
import { compareRules, ruleRows } from './rules.mjs'
import { compareTrace } from './scanner.mjs'
import { parseBytes, sourceView } from './source.mjs'
import { projectTree } from './tree.mjs'

export function leanTrees(files, checks = false, depth) {
  assert.ok(files.length, 'Empty tree selection')
  const env = { ...process.env }
  for (const key of ['GIT_DIR', 'GIT_INDEX_FILE', 'GIT_WORK_TREE']) delete env[key]
  const args = ['env', 'lean', '--run', '../tools/typescript/TreeProbe.lean']
  if (checks) args.push('--checks')
  if (depth !== undefined) {
    assert.ok(checks && Number.isSafeInteger(depth) && depth >= 0, 'Expected a checked depth probe')
    args.push('--depth', String(depth))
  }
  const output = execFileSync('lake', args, {
    cwd: new URL('../../lean/', import.meta.url), encoding: 'utf8', env, timeout: 60000,
    maxBuffer: 32 * 1024 * 1024,
    input: files.map(({ mode, bytes }) => [mode, ...bytes].join(' ')).join('\n') + '\n',
  })
  const lines = output.split(/\r?\n/)
  assert.equal(lines.pop(), '', 'Lean tree probe missing final newline')
  assert.equal(lines.length, files.length, 'Lean tree result count')
  return lines.map(line => JSON.parse(line))
}

function compareProjection({ tree, trace }, expected, bytes) {
  let actual = tree
  let path = 'SourceFile'
  let span = expected.span
  while (!isDeepStrictEqual(actual, expected)) {
    if (expected?.span) span = expected.span
    const key = actual && expected && typeof actual === 'object' && typeof expected === 'object'
      ? Object.keys(expected).find(k => !isDeepStrictEqual(actual[k], expected[k]))
      : undefined
    if (key === undefined) {
      const [start, end] = span
      const token = trace.find(([, row]) => Number(row.split('\t')[1]) >= start)
      const excerpt = bytes.subarray(Math.max(start - 16, 0), start + 48).toString('utf8')
      assert.deepEqual(actual, expected,
        `${path} at ${start}..${end}, goal ${token?.[0]} near ${JSON.stringify(excerpt)}`)
    }
    if (key === 'fields' && Array.isArray(actual.fields)) {
      const i = expected.fields.findIndex((f, j) => !isDeepStrictEqual(f, actual.fields[j]))
      if (i >= 0 && Array.isArray(actual.fields[i]) && actual.fields[i].length === 2 &&
          expected.fields[i][0] === actual.fields[i][0]) {
        path += '.' + expected.fields[i][0]
        actual = actual.fields[i][1]
        expected = expected.fields[i][1]
        continue
      }
    }
    path += Array.isArray(expected) ? `[${key}]` : '.' + key
    actual = actual[key]
    expected = expected[key]
  }
}

export function compareAccepted(file, result, bytes) {
  assert.deepEqual(file.parseDiagnostics.map(d => d.code), [])
  assert.deepEqual(Object.keys(result).sort(), ['marks', 'trace', 'tree'])
  compareTrace(file, result.trace)
  compareProjection(result, projectTree(file), bytes)
  assert.ok(Array.isArray(result.marks), 'Missing derivation marks')
}

export function checkTree(fixture, result, alternatives) {
  const { path, bytes, mode, alternative, expected, code } = fixture
  const file = parseBytes(path, bytes)
  assert.equal(mode, path.endsWith('.tsx') ? 'tsx' : 'ts')
  assert.ok(alternatives.get(alternative)?.includes(mode), `Unknown ${mode} alternative ${alternative}`)
  if (path.startsWith('reject/')) {
    const first = file.parseDiagnostics.find(d => d.code === code)
    assert.ok(first, `Expected TS${code}, got [${file.parseDiagnostics.map(d => d.code)}]`)
    const [error, offset] = expected.split('@')
    assert.deepEqual(result, { error, offset: Number(offset) })
    if (error === 'conflictMarker') {
      assert.equal(code, 1185, 'Expected TS1185 for a conflict marker')
      assert.deepEqual(sourceView(file).diagnostic(first), [result.offset, result.offset + 7],
        'First TS1185 must span the seven marker bytes')
    }
    const escapedName = code === 1260 || code === 17021
    const incompleteEscape = error === 'unexpectedEndOfText' || error === 'unterminatedUnicodeEscape'
    if (escapedName || error !== 'syntaxError') {
      const view = sourceView(file)
      const start = code === 1351 ? view.offset(first.start) : view.diagnostic(first)[0]
      assert.equal(start, result.offset, `First TS${code} diagnostic byte offset`)
      if (escapedName) assert.equal(error, 'syntaxError')
      if (incompleteEscape) assert.equal(first.length, 0, 'Expected an empty escape diagnostic')
    }
    return
  }
  assert.ok(path.startsWith('ast/') && code === null, `Invalid acceptance case ${path}`)
  compareAccepted(file, result, bytes)
  let matched = false
  for (const mark of result.marks) {
    assert.ok(Array.isArray(mark) && mark.length === 3, 'Malformed derivation mark')
    const [id, start, end] = mark
    assert.ok(alternatives.get(id)?.includes(mode), `Unknown ${mode} mark ${id}`)
    assert.ok(Number.isInteger(start) && Number.isInteger(end) &&
      0 <= start && start <= end && end <= bytes.length, `Invalid mark range ${mark}`)
    if (id === alternative && `${start}:${end}` === expected) matched = true
  }
  assert.ok(matched, `Missing committed ${alternative} at ${expected}`)
}

export function fileRow({ path, mode, bytes }, result, id = 'run_file') {
  const input = [mode, id, 0, ...bytes].join(' ')
  const row = { label: `${path} (${mode}) ${id}`, mode, id, parts: [], input }
  if ('error' in result) return { ...row, tree: result, trace: [] }
  return { ...row, tree: result.tree, trace: result.trace }
}

export function fileComparisons(fixture, result) {
  const { checked, ...raw } = result
  assert.equal(Object.hasOwn(result, 'checked'), !('error' in raw), `Unexpected check phase for ${fixture.path}`)
  const rows = [fileRow(fixture, raw), fileRow(fixture, checked ?? raw, 'run_checks')]
  return { raw, checked, rows }
}

export function checkCoverage(files, results, alternatives) {
  const missing = new Set()
  for (const [id, modes] of alternatives) {
    for (const mode of modes) missing.add(`${mode} ${id}`)
  }
  const required = missing.size
  assert.ok(required, 'No active grammar alternatives')
  for (const [i, { mode, code }] of files.entries()) {
    if (code !== null) continue
    for (const [id] of results[i].marks) missing.delete(`${mode} ${id}`)
  }
  assert.equal(missing.size, 0, `Uncovered grammar alternatives include ${[...missing].join(', ')}`)
  return required
}

if (import.meta.main) {
  const { files, alternatives } = treeFixtures(process.env.ONLY)
  const results = leanTrees(files, true)
  const rows = []
  for (const [i, fixture] of files.entries()) {
    try {
      const { raw, rows: whole } = fileComparisons(fixture, results[i])
      checkTree(fixture, raw, alternatives)
      rows.push(...whole)
      if (fixture.code === null) rows.push(...ruleRows(fixture, raw))
    } catch (cause) {
      const only = fixture.path.split('/').slice(1).join('/').split('.')[0]
      const excerpt = JSON.stringify(fixture.bytes.toString('utf8').slice(0, 160))
      throw new Error(`${fixture.path} (${fixture.mode}) ${excerpt}\nRun make ts-ast ONLY=${only}`, { cause })
    }
  }
  compareRules(rows, alternatives)
  if (!process.env.ONLY) {
    const count = checkCoverage(files, results, alternatives)
    console.log(`Accepted files exercise ${count} combinations of grammar alternative and dialect`)
  }
  const rejected = files.filter(f => f.code !== null).length
  const noun = files.length === 1 ? 'file' : 'files'
  console.log(`Compared ${files.length} whole ${noun} across Rust, Lean and TypeScript (${rejected} rejected)`)
}
