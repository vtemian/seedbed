import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { join } from 'node:path'
import { parseDocument } from 'yaml'

const utf8 = new TextDecoder('utf-8', { fatal: true, ignoreBOM: true })
const directive = Buffer.from('"use strict";\n')
const phases = new Set(['parse', 'resolution', 'runtime'])

function strings(metadata, key) {
  const entries = Object.hasOwn(metadata, key) ? metadata[key] : []
  assert.ok(Array.isArray(entries) && entries.every(x => typeof x === 'string' && x.length > 0),
    `Invalid test262 ${key}`)
  return entries
}

function frontmatter(bytes) {
  const text = utf8.decode(bytes)
  const start = text.indexOf('/*---')
  const end = text.indexOf('---*/', start + 5)
  assert.ok(start >= 0 && end >= 0, 'Missing test262 frontmatter')
  const doc = parseDocument(text.slice(start + 5, end).replace(/\r\n?|[\u2028\u2029]/g, '\n'))
  if (doc.errors.length) throw doc.errors[0]
  if (doc.warnings.length) throw doc.warnings[0]
  const metadata = doc.toJS({ maxAliasCount: 0 })
  assert.ok(metadata && typeof metadata === 'object' && !Array.isArray(metadata))
  const flags = strings(metadata, 'flags')
  const features = strings(metadata, 'features')
  let negative = null
  if (Object.hasOwn(metadata, 'negative')) {
    const value = metadata.negative
    assert.ok(phases.has(value?.phase) && typeof value.type === 'string' && value.type.length > 0,
      'Invalid test262 negative')
    negative = { phase: value.phase, type: value.type }
  }
  return { flags, features, negative }
}

export function featureGroups(table) {
  const groups = new Map()
  let group
  for (const line of table.split(/\r?\n/)) {
    if (line === '## Proposed language features') group = 'proposal'
    if (line === '## Standard language features') group = 'standard'
    if (line === '## Test-Harness Features') group = 'harness'
    const feature = line.split('#', 1)[0].trim()
    if (!feature) continue
    assert.ok(group && !groups.has(feature), `Unexpected feature ${feature}`)
    groups.set(feature, feature === 'explicit-resource-management' ? 'later' : group)
  }
  return groups
}

function classify(features, groups) {
  const tags = features.map(name => groups.get(name))
  if (tags.includes(undefined)) return 'unknown'
  if (tags.includes('proposal')) return 'proposal'
  if (tags.includes('later')) return 'later'
  return 'standard'
}

export function variants(id, bytes, groups) {
  const { flags, features, negative } = frontmatter(bytes)
  const module = flags.includes('module')
  const raw = flags.includes('raw')
  const strict = flags.includes('onlyStrict')
  const plain = flags.includes('noStrict')
  assert.ok(!(strict && (module || raw || plain)) && !(module && plain), 'Conflicting test262 flags')
  const group = classify(features, groups)
  const goal = module ? 'module' : 'script'
  const entry = { id, goal, flags, features, group, negative }
  const cases = []
  if (!strict) cases.push({ ...entry, variant: 'original', bytes, added: 0 })
  if (!(module || raw || plain)) {
    cases.push({ ...entry, variant: 'strict', bytes: Buffer.concat([directive, bytes]), added: directive.length })
  }
  return cases
}

export function suite(root) {
  const env = { ...process.env }
  for (const key of ['GIT_DIR', 'GIT_WORK_TREE', 'GIT_INDEX_FILE']) delete env[key]
  const git = (...args) => execFileSync('git', ['-C', root, ...args],
    { env, encoding: 'utf8', maxBuffer: 1 << 26 }).trimEnd()
  const rev = git('rev-parse', 'HEAD')
  assert.equal(git('status', '--porcelain', '--', 'test', 'features.txt'), '', 'Modified test262 inputs')
  const paths = git('ls-files', '-z', '--', 'test/*.js').split('\0').filter(Boolean)
  const ids = paths.filter(id => !id.endsWith('_FIXTURE.js'))
  assert.ok(ids.length, 'Empty test262 checkout')
  const groups = featureGroups(readFileSync(join(root, 'features.txt'), 'utf8'))
  function* cases() {
    for (const id of ids) {
      try {
        yield* variants(id, readFileSync(join(root, id)), groups)
      } catch (cause) {
        throw new Error(`Invalid test262 case ${id}`, { cause })
      }
    }
  }
  return { rev, files: ids.length, fixtures: paths.length - ids.length, cases }
}
