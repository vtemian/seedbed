import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { resolve } from 'node:path'
import { isDeepStrictEqual } from 'node:util'
import { treeFixtures } from './fixtures.mjs'
import { compareTrace } from './scanner.mjs'
import { parseBytes } from './source.mjs'
import { projectTree } from './tree.mjs'

export function leanTrees(files) {
  assert.ok(files.length, 'Empty tree selection')
  const env = { ...process.env }
  for (const key of ['GIT_DIR', 'GIT_INDEX_FILE', 'GIT_WORK_TREE']) delete env[key]
  const output = execFileSync('lake', ['env', 'lean', '--run', '../tools/typescript/TreeProbe.lean'], {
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

export function checkTree(fixture, result, alternatives) {
  const { path, bytes, mode, alternative, expected, code } = fixture
  const file = parseBytes(path, bytes)
  assert.equal(mode, path.endsWith('.tsx') ? 'tsx' : 'ts')
  assert.ok(alternatives.get(alternative)?.includes(mode), `Unknown ${mode} alternative ${alternative}`)
  const diagnostics = file.parseDiagnostics.map(d => d.code)
  if (path.startsWith('reject/')) {
    assert.ok(diagnostics.includes(code), `Expected TS${code}, got [${diagnostics}]`)
    const [error, offset] = expected.split('@')
    assert.deepEqual(result, { error, offset: Number(offset) })
    return
  }
  assert.ok(path.startsWith('ast/') && code === null, `Invalid acceptance case ${path}`)
  assert.deepEqual(diagnostics, [])
  assert.deepEqual(Object.keys(result).sort(), ['marks', 'trace', 'tree'])
  compareTrace(file, result.trace)
  compareProjection(result, projectTree(file), bytes)
  assert.ok(Array.isArray(result.marks), 'Missing derivation marks')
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

function typeParameterRows({ path, mode, bytes }, { tree, trace, marks }) {
  const nodes = []
  function visit(node) {
    if (!node || typeof node !== 'object') return
    if (node.kind === 'TypeParameter') nodes.push(node)
    for (const [, child] of node.fields ?? []) visit(child)
    for (const child of node.values ?? []) visit(child)
  }
  visit(tree)
  const rows = []
  for (const [id, pos, end] of marks) {
    if (id !== 'type_parameter.plain') continue
    const label = `${path} (${mode}) ${id} at ${pos}..${end}`
    const matches = nodes.filter(({ span }) => span[0] >= pos && span[1] === end)
    assert.equal(matches.length, 1, `${label} TypeParameter count`)
    const [parent] = matches
    const [start] = parent.span
    assert.ok(start < end, label)
    const child = parent.fields.find(([name]) => name === 'name')?.[1]
    assert.deepEqual(child, { kind: 'Identifier', span: parent.span,
      fields: [['spelling', bytes.subarray(start, end).toString('utf8')]] }, label)
    assert.deepEqual(parent.fields, [['modifiers', null], ['name', child],
      ['constraint', null], ['default', null], ['expression', null]], label)
    const tokens = trace.filter(([goal, row], i) => {
      const [kind, from, to] = row.split('\t')
      return goal === 'normal' && (kind === 'identifier' || kind === 'kwNumber') &&
        Number(from) === start && Number(to) === end &&
        (i === 0 ? 0 : Number(trace[i - 1][1].split('\t')[2])) === pos
    })
    assert.equal(tokens.length, 1, `${label} normal trace count`)
    const expected = [...parent.span, ...child.span, tokens[0][1]].join('\t')
    rows.push({ label, mode, expected, input: [mode, pos, ...bytes].join(' ') })
  }
  return rows
}

function compareTypeParameters(rows) {
  if (!process.env.ONLY) assert.deepEqual(new Set(rows.map(r => r.mode)), new Set(['ts', 'tsx']))
  if (!rows.length) return
  const suffix = process.platform === 'win32' ? '.exe' : ''
  const driver = resolve(import.meta.dirname, `../../target/debug/examples/ts_scan${suffix}`)
  const input = rows.map(r => r.input).join('\n') + '\n'
  const output = execFileSync(driver, ['type_parameter'], { input, encoding: 'utf8', timeout: 60000 })
  const lines = output.split(/\r?\n/)
  assert.equal(lines.pop(), '', 'Rust type_parameter missing final newline')
  assert.equal(lines.length, rows.length, 'Rust type_parameter result count')
  for (const [i, row] of rows.entries()) {
    assert.equal(lines[i], row.expected, `${row.label}\nRust ${lines[i]}\nLean ${row.expected}`)
  }
  const noun = rows.length === 1 ? 'parameter' : 'parameters'
  console.log(`Compared ${rows.length} plain type ${noun} between Rust, Lean and TypeScript`)
}

if (import.meta.main) {
  const { files, alternatives } = treeFixtures(process.env.ONLY)
  const results = leanTrees(files)
  const rows = []
  for (const [i, fixture] of files.entries()) {
    try {
      checkTree(fixture, results[i], alternatives)
      if (fixture.code === null) rows.push(...typeParameterRows(fixture, results[i]))
    } catch (cause) {
      const only = fixture.path.split('/').slice(1).join('/').split('.')[0]
      const excerpt = JSON.stringify(fixture.bytes.toString('utf8').slice(0, 160))
      throw new Error(`${fixture.path} (${fixture.mode}) ${excerpt}\nRun make ts-ast ONLY=${only}`, { cause })
    }
  }
  compareTypeParameters(rows)
  if (!process.env.ONLY) {
    const count = checkCoverage(files, results, alternatives)
    console.log(`Accepted files exercise ${count} combinations of grammar alternative and dialect`)
  }
  console.log(`Compared ${files.length} tree fixtures between Lean and TypeScript`)
}
