import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { readFileSync, readdirSync } from 'node:fs'
import { join, relative, resolve, sep } from 'node:path'
import { scannerDiagnostics, scannerGoals } from './scanner.mjs'

const root = resolve(import.meta.dirname, '../../crates/seedbed_typescript')
const fixture = /^([a-z][a-z0-9_]*)\/([a-z][a-z0-9_]*)__([1-9][0-9]*)\.(tsx?|[mc]ts|d\.[mc]?ts|d\.[a-z0-9_-]+\.ts)$/

export function selected(path, only) {
  const match = fixture.exec(path)
  assert.ok(match, `Invalid fixture name ${path}`)
  const [, group, rule, index] = match
  const key = `${group}/${rule}`
  return !only || only === group || only === key || only === `${key}__${index}`
}

export function scanCases(table, paths, alternatives, only = '') {
  const files = new Map(paths.map(path => [path, []]))
  const seen = new Set()
  const lines = table.split('\n')
  assert.equal(lines.shift(), 'path\tmode\tbyte\tgoal\talternative\texpected')
  assert.equal(lines.pop(), '', 'Missing final newline in cases.tsv')
  for (const line of lines) {
    const fields = line.split('\t')
    assert.equal(fields.length, 6, line)
    const [path, mode, byte, goal, alternative, expected] = fields
    assert.ok(files.has(path), `Missing scanner fixture ${path}`)
    assert.equal(mode, path.endsWith('.tsx') ? 'tsx' : 'ts', path)
    assert.ok(alternatives.get(alternative)?.includes(mode), `Unknown alternative for ${mode} in ${line}`)
    assert.match(byte, /^(?:0|[1-9][0-9]*)$/)
    assert.ok(Number.isSafeInteger(Number(byte)), line)
    assert.ok(scannerGoals.includes(goal), line)
    assert.match(expected, /^(?:[a-z][a-zA-Z]*@[0-9]+:[0-9]+|error:[a-z][a-zA-Z]*@[0-9]+)$/)
    const key = `${path}:${byte}:${goal}`
    assert.ok(!seen.has(key), `Duplicate scanner request ${key}`)
    seen.add(key)
    files.get(path).push([Number(byte), goal, expected])
  }
  for (const [path, requests] of files) {
    assert.ok(requests.length, `Unlisted scanner fixture ${path}`)
    if (!selected(path, only)) files.delete(path)
  }
  assert.ok(files.size, `Empty scanner selection ${only}`)
  return files
}

function suitePaths(directory) {
  const paths = []
  for (const entry of readdirSync(directory, { recursive: true, withFileTypes: true })) {
    if (entry.isDirectory()) continue
    assert.ok(entry.isFile(), `Invalid fixture ${entry.name}`)
    const path = relative(directory, join(entry.parentPath, entry.name)).split(sep).join('/')
    paths.push(path)
  }
  const tracked = execFileSync('git', ['ls-files', '-z', '--', '.'], { cwd: directory, encoding: 'utf8' })
  assert.deepEqual(paths.sort(), tracked.split('\0').filter(Boolean).sort(), 'Untracked or missing fixtures')
  return paths
}

export function alternativesFor(catalog, ...bodies) {
  const alternatives = new Map()
  const stages = new Set(bodies)
  if (stages.has('initial') || stages.has('full')) stages.add('shared')
  for (const row of catalog.trimEnd().split('\n').slice(1)) {
    const [id, modes, , body] = row.split('\t')
    if (stages.has(body)) alternatives.set(id, modes.split(','))
  }
  return alternatives
}

export function inventory(...bodies) {
  return alternativesFor(readFileSync(join(root, 'grammar/manifest.tsv'), 'utf8'), ...bodies)
}

export function scannerFixtures(only) {
  const directory = join(root, 'resources/scan')
  const paths = suitePaths(directory).filter(path => path !== 'cases.tsv')
  const alternatives = inventory('lexical', 'initial', 'full', 'pending')
  const cases = scanCases(readFileSync(join(directory, 'cases.tsv'), 'utf8'), paths, alternatives, only)
  return Array.from(cases, ([path, requests]) => ({
    path, bytes: readFileSync(join(directory, path)), requests,
  }))
}

export function offset(text, bytes) {
  assert.match(text, /^(0|[1-9][0-9]*)$/)
  const pos = Number(text)
  assert.ok(pos <= bytes.length && (pos === bytes.length || (bytes[pos] & 0xc0) !== 0x80),
    `Invalid UTF-8 byte boundary ${text}`)
  return pos
}

export function treeCases(table, sources, alternatives, only = '') {
  const lines = table.split('\n')
  assert.equal(lines.shift(), 'path\tmode\talternative\texpected\tdiagnostic')
  assert.equal(lines.pop(), '', 'Missing final newline in trees.tsv')
  const files = []
  const suites = new Set()
  const unseen = new Set(sources.keys())
  for (const line of lines) {
    const fields = line.split('\t')
    assert.equal(fields.length, 5, line)
    const [path, mode, alternative, expected, diagnostic] = fields
    assert.ok(unseen.delete(path), `Missing or duplicate fixture ${path}`)
    const bytes = sources.get(path)
    const [suite, ...parts] = path.split('/')
    assert.ok(suite === 'ast' || suite === 'reject', line)
    suites.add(suite)
    const name = parts.join('/')
    const include = selected(name, only)
    assert.equal(fixture.exec(name)[2], alternative.split('.')[0], line)
    assert.equal(mode, path.endsWith('.tsx') ? 'tsx' : 'ts', line)
    assert.ok(alternatives.get(alternative)?.includes(mode), line)
    let code = null
    if (suite === 'ast') {
      assert.equal(diagnostic, '-', line)
      const bounds = expected.split(':')
      assert.equal(bounds.length, 2, line)
      assert.ok(offset(bounds[0], bytes) <= offset(bounds[1], bytes), line)
    } else {
      const location = expected.split('@')
      assert.equal(location.length, 2, line)
      const [error, pos] = location
      offset(pos, bytes)
      assert.match(diagnostic, /^[1-9][0-9]*$/)
      code = Number(diagnostic)
      assert.ok(Number.isSafeInteger(code), line)
      if (error !== 'syntaxError') assert.equal(scannerDiagnostics[code], error, line)
    }
    if (include) files.push({ path, mode, alternative, expected, code, bytes })
  }
  assert.equal(unseen.size, 0, `Unlisted tree fixtures ${[...unseen].join(', ')}`)
  assert.equal(suites.size, 2, 'Expected both ast and reject fixtures')
  assert.ok(files.length, `Empty tree selection ${only}`)
  return files.sort((a, b) => a.path < b.path ? -1 : 1)
}

export function treeFixtures(only) {
  const directory = join(root, 'resources')
  execFileSync('git', ['ls-files', '--error-unmatch', '--', 'trees.tsv'], { cwd: directory })
  const sources = new Map()
  for (const suite of ['ast', 'reject']) {
    const folder = join(directory, suite)
    for (const path of suitePaths(folder)) sources.set(`${suite}/${path}`, readFileSync(join(folder, path)))
  }
  const alternatives = inventory('initial')
  const files = treeCases(readFileSync(join(directory, 'trees.tsv'), 'utf8'), sources, alternatives, only)
  return { files, alternatives }
}

export const checks = new Map([
  ['duplicateJsxAttribute', {
    id: 'duplicate_jsx_attribute.repeated_name', mark: 'jsx_attribute.expression', initial: true,
  }],
  ['enum_member_check.private_name', {
    id: 'enum_member_check.private_name', mark: 'enum_member.named', code: 18024,
  }],
])

export function activeChecks(registered) {
  const initial = new Set([...checks.values()].filter(x => x.initial).map(x => x.id))
  return [...registered.keys()].filter(id => !initial.has(id))
}

export function implementedChecks(modes, ledger) {
  const lines = ledger.trimEnd().split('\n')
  assert.equal(lines.shift(), 'id\tfunction')
  const active = new Map()
  for (const row of lines) {
    const [id, fn, ...tail] = row.split('\t')
    if (!modes.has(id)) continue
    assert.equal(tail.length, 0, row)
    assert.match(fn, /^seedbed_typescript\.check\./, id)
    assert.equal(fn.split('.').at(-1), 'check_' + id.split('.')[0], id)
    assert.ok(!active.has(id), `Duplicate check in registry: ${id}`)
    active.set(id, modes.get(id))
  }
  return active
}

export function checkCases(table, sources, alternatives, only, checkModes) {
  const lines = table.split('\n')
  assert.equal(lines.shift(), 'path\tmode\talternative\tcheck\texpected')
  assert.equal(lines.pop(), '', 'Missing final newline in cases.tsv')
  const unseen = new Set(sources.keys())
  const outcomes = new Set()
  const files = []
  for (const line of lines) {
    const fields = line.split('\t')
    assert.equal(fields.length, 5, line)
    const [path, mode, alternative, check, expected] = fields
    assert.ok(unseen.delete(path), `Missing or duplicate fixture ${path}`)
    const bytes = sources.get(path)
    const include = selected(path, only)
    assert.equal(mode, path.endsWith('.tsx') ? 'tsx' : 'ts', line)
    assert.ok(alternatives.get(alternative)?.includes(mode), line)
    const entry = checks.get(check)
    assert.ok(entry && checkModes.get(entry.id)?.includes(mode), line)
    assert.equal(fixture.exec(path)[2], entry.id.split('.')[0], line)
    assert.equal(alternative, entry.mark, line)
    if (expected !== 'pass') {
      const bounds = expected.split(':')
      assert.equal(bounds.length, 2, line)
      const start = offset(bounds[0], bytes)
      const stop = offset(bounds[1], bytes)
      assert.ok(start < stop || (entry.zeroWidth && start === stop), line)
    }
    outcomes.add(`${entry.id}:${mode}:${expected === 'pass' ? 'pass' : 'fail'}`)
    if (include) files.push({ path, mode, alternative, check, expected, bytes })
  }
  assert.equal(unseen.size, 0, `Unlisted check fixtures ${[...unseen].join(', ')}`)
  for (const [id, modes] of checkModes) {
    for (const mode of modes) {
      const key = `${id}:${mode}`
      assert.ok(outcomes.has(`${key}:pass`) && outcomes.has(`${key}:fail`), `Missing pair for ${key}`)
    }
  }
  assert.ok(files.length, `Empty check selection ${only}`)
  return files.sort((a, b) => a.path < b.path ? -1 : 1)
}

export function suiteCases(suite, stage = 'initial') {
  const directory = join(root, 'resources', suite)
  const sources = new Map()
  for (const path of suitePaths(directory)) {
    if (path !== 'cases.tsv') sources.set(path, readFileSync(join(directory, path)))
  }
  return { table: readFileSync(join(directory, 'cases.tsv'), 'utf8'), sources, alternatives: inventory(stage) }
}

export function checkFixtures(only) {
  const { table, sources } = suiteCases('checks')
  const alternatives = inventory('initial', 'full')
  const ledger = readFileSync(join(root, 'grammar/implementations.tsv'), 'utf8')
  const modes = implementedChecks(inventory('check'), ledger)
  const files = checkCases(table, sources, alternatives, only, modes)
  return { files, alternatives, enabled: activeChecks(modes) }
}

export function limitCases(table, sources, alternatives, only = '') {
  const lines = table.split('\n')
  assert.equal(lines.shift(), 'pass\texhausted\tmode\talternative\tcount')
  assert.equal(lines.pop(), '', 'Missing final newline in cases.tsv')
  const unseen = new Set(sources.keys())
  const files = []
  for (const line of lines) {
    const fields = line.split('\t')
    assert.equal(fields.length, 5, line)
    const [pass, exhausted, mode, alternative, text] = fields
    assert.ok(alternatives.get(alternative)?.includes(mode), line)
    assert.match(text, /^[1-9][0-9]*$/)
    const count = Number(text)
    assert.ok(Number.isSafeInteger(count + 1), line)
    const paths = [pass, exhausted]
    const [first, second] = paths.map(path => selected(path, only))
    const [, group, rule, , suffix] = fixture.exec(pass)
    const [, otherGroup, otherRule, , otherSuffix] = fixture.exec(exhausted)
    assert.equal(rule, alternative.split('.')[0], line)
    assert.equal(mode, suffix === 'tsx' ? 'tsx' : 'ts', line)
    assert.deepEqual([otherGroup, otherRule, otherSuffix], [group, rule, suffix], line)
    const pair = paths.map((path, i) => {
      assert.ok(unseen.delete(path), `Missing or duplicate fixture ${path}`)
      return { path, mode, alternative, count: count + i, exhausted: i === 1, bytes: sources.get(path) }
    })
    assert.notDeepEqual(pair[0].bytes, pair[1].bytes, `Identical limit fixtures ${line}`)
    if (first || second) files.push(...pair)
  }
  assert.equal(unseen.size, 0, `Unlisted limit fixtures ${[...unseen].join(', ')}`)
  assert.ok(files.length, `Empty limit selection ${only}`)
  return files
}

export function limitFixtures(only) {
  const { table, sources, alternatives } = suiteCases('limits')
  return limitCases(table, sources, alternatives, only)
}

export function checkNesting({ path, alternative, count, bytes }, marks) {
  const levels = marks.filter(([id]) => id === alternative)
  assert.equal(levels.length, count, `${path} expected ${count} nested ${alternative} marks`)
  let outerStart = -1
  let outerEnd = bytes.length
  for (const [, start, end] of levels) {
    const nested = outerStart < start && start < end && end <= outerEnd
    assert.ok(Number.isInteger(start) && Number.isInteger(end) && nested,
      `${path} expected a nested ${alternative} at ${start}..${end}`)
    outerStart = start
    outerEnd = end
  }
}
