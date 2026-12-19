import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { readFileSync, readdirSync } from 'node:fs'
import { join, relative, resolve, sep } from 'node:path'

const root = resolve(import.meta.dirname, '../../crates/seedbed_typescript')
const fixture = /^([a-z][a-z0-9_]*)\/([a-z][a-z0-9_]*)__([1-9][0-9]*)\.(?:tsx?|[mc]ts|d\.[mc]?ts|d\.[a-z0-9_-]+\.ts)$/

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
    assert.ok(['normal', 'regex', 'typeDelimiter', 'jsxTag'].includes(goal), line)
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
  return paths.filter(path => path !== 'cases.tsv')
}

export function scannerFixtures(only) {
  const directory = join(root, 'resources/scan')
  const paths = suitePaths(directory)
  const catalog = readFileSync(join(root, 'grammar/manifest.tsv'), 'utf8')
  const alternatives = new Map(catalog.trimEnd().split('\n').slice(1).map(row => {
    const [id, modes] = row.split('\t')
    return [id, modes.split(',')]
  }))
  const cases = scanCases(readFileSync(join(directory, 'cases.tsv'), 'utf8'), paths, alternatives, only)
  return Array.from(cases, ([path, requests]) => ({
    path, bytes: readFileSync(join(directory, path)), requests,
  }))
}
