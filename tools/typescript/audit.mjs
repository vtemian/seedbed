import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { readFileSync, writeFileSync } from 'node:fs'
import { compilerAnchors } from './anchors.mjs'
import { driverEntries } from './driver_entries.mjs'
import { ruleIds } from './rule_ids.mjs'
import { scannerGoals } from './scanner.mjs'
import { auditTypeCallers } from './type_callers.mjs'

const compilerPhases = new Map([
  ['scanner.ts', 'lexical'], ['sys.ts', 'lexical'], ['parser.ts', 'parser'],
  ['binder.ts', 'check'], ['checker.ts', 'check'],
])
const parserBodies = new Map([
  ['initial', ['initial']], ['full', ['full']], ['shared', ['initial', 'full']],
])

function rows(text, header) {
  const lines = text.split('\n')
  assert.equal(lines.shift(), header)
  assert.equal(lines.pop(), '', 'Missing final newline')
  assert.ok(lines.length > 0, 'Empty inventory')
  const seen = new Set()
  return lines.map(line => {
    const fields = line.split('\t')
    assert.equal(fields.length, header.split('\t').length, line)
    assert.ok(!seen.has(fields[0]), `Duplicate entry ${fields[0]}`)
    seen.add(fields[0])
    return fields
  })
}

const parserResults = new Set(['node', 'items', 'delimited', 'terminator', 'access', 'chain'])

export function readResultKinds(text) {
  const results = new Map()
  let previous = ''
  for (const [rule, kind] of rows(text, 'rule\tresult')) {
    assert.match(rule, /^[a-z][a-z0-9_]*$/)
    assert.ok(rule > previous, `Unsorted result at ${rule}`)
    previous = rule
    assert.ok(parserResults.has(kind) || ['lexical', 'check', 'file'].includes(kind),
      `Unknown result kind ${kind} for ${rule}`)
    results.set(rule, kind)
  }
  return results
}

export function auditResults(manifest, text) {
  const results = readResultKinds(text)
  const unseen = new Set(results.keys())
  for (const [id, , , body] of rows(manifest, 'id\tmodes\towner\tbody\tedges')) {
    const [rule] = id.split('.')
    assert.ok(results.has(rule), `Missing result for ${rule}`)
    unseen.delete(rule)
    const kind = results.get(rule)
    if (body === 'pending') continue
    assert.ok(parserBodies.has(body) ? parserResults.has(kind) : body === kind,
      `Wrong result kind ${kind} for ${id} in ${body}`)
  }
  assert.equal(unseen.size, 0, `Unexpected results for ${[...unseen].join(', ')}`)
}

function checkEdges(id, modes, edges, rules, grammar) {
  for (const edge of edges.split(',')) {
    const parts = edge.split(':')
    const target = parts.pop()
    assert.ok(parts.every(part =>
      ['look', 'attempt', 'cut', 'many', 'through', 'guard', 'validate', 'suffix', 'scopedSeq'].includes(part) ||
      /^scope\([a-z][a-zA-Z0-9]*\)$/.test(part)),
      `Invalid edge prefix ${edge} in ${id}`)
    if (target.includes('.')) {
      const token = /^([a-z][a-zA-Z0-9]*)\.[a-z][a-zA-Z0-9]*$/.exec(target)
      assert.ok(token && scannerGoals.includes(token[1]), `Invalid token edge ${edge} in ${id}`)
      continue
    }
    assert.match(target, /^[a-z][a-z0-9_]*$/, `Invalid rule edge ${edge} in ${id}`)
    const supported = rules.get(target)
    assert.ok(supported, `Unknown rule ${target} in ${id}`)
    for (const mode of modes.split(',')) {
      assert.ok(supported[grammar].has(mode), `Missing ${mode} body for ${target} in ${id} (${grammar})`)
    }
  }
}

export function audit(manifest, sources, anchors) {
  const alternatives = new Map()
  const rules = new Map()
  const phases = new Map()
  const calls = []
  const entries = rows(manifest, 'id\tmodes\towner\tbody\tedges')
  let previous = ''
  for (const [id, modes, owner, body, edges] of entries) {
    assert.match(id, /^[a-z][a-z0-9_]*\.[a-z][a-z0-9_]*$/)
    assert.ok(id > previous, `Unsorted inventory at ${id}`)
    previous = id
    assert.ok(['ts', 'tsx', 'ts,tsx'].includes(modes), id)
    assert.match(owner, /^(?:[1-9]|[1-7][0-9]|80)$/)
    const grammars = parserBodies.get(body)
    const phase = grammars ? 'parser' : body
    alternatives.set(id, { modes, owner, phase })
    const [rule] = id.split('.')
    if (!rules.has(rule)) rules.set(rule, { initial: new Set(), full: new Set() })
    if (grammars) {
      const lists = edges.split('|')
      assert.equal(lists.length, grammars.length, `Invalid grammar edges for ${id}`)
      for (const [i, grammar] of grammars.entries()) {
        for (const mode of modes.split(',')) rules.get(rule)[grammar].add(mode)
        calls.push({ id, modes, edges: lists[i], grammar })
      }
    } else {
      assert.ok(['pending', 'lexical', 'check', 'file'].includes(body), `Invalid body for ${id}`)
      assert.equal(edges, '-', `Unexpected edges for ${id}`)
    }
    if (phase !== 'pending') {
      if (!phases.has(rule)) phases.set(rule, phase)
      assert.equal(phases.get(rule), phase, `Mixed phases for ${rule}`)
    }
  }
  for (const { id, modes, edges, grammar } of calls) {
    checkEdges(id, modes, edges, rules, grammar)
  }
  const missing = new Set(alternatives.keys())
  for (const [source, anchor, modes, owner, id] of rows(sources, 'source\tanchor\tmodes\towner\tid')) {
    assert.match(source, /^[a-z][a-z0-9_]*$/)
    assert.ok(anchors.has(anchor), `Unknown compiler anchor ${anchor}`)
    assert.ok(alternatives.has(id), `Unknown Lean alternative ${id}`)
    const entry = alternatives.get(id)
    assert.equal(modes, entry.modes, source)
    assert.equal(owner, entry.owner, source)
    if (entry.phase !== 'pending') {
      const phase = entry.phase === 'file' ? 'parser' : entry.phase
      assert.equal(compilerPhases.get(anchor.split('#')[0]), phase, `Wrong phase for ${source}`)
    }
    missing.delete(id)
  }
  assert.equal(missing.size, 0, `Missing source entries for ${[...missing].join(', ')}`)
  return { rules: rules.size, alternatives: alternatives.size }
}

if (import.meta.main) {
  const folder = new URL('../../crates/seedbed_typescript/grammar/', import.meta.url)
  const sources = readFileSync(new URL('sources.tsv', folder), 'utf8')
  const output = execFileSync('env', [
    '-u', 'GIT_DIR', '-u', 'GIT_INDEX_FILE', '-u', 'GIT_WORK_TREE',
    'lake', 'env', 'lean', '--run', '../tools/typescript/Manifest.lean',
  ], { cwd: new URL('../../lean/', import.meta.url), encoding: 'utf8' })
  assert.ok(output.endsWith('\n'), 'Missing final newline')
  const sections = output.slice(0, -1).split('\n\n').map(section => section + '\n')
  assert.equal(sections.length, 4, 'Expected inventory, theorem list, implementations and results')
  const [manifest, theorems, implementations, results] = sections
  const anchors = compilerAnchors(file => auditTypeCallers(file, sources, manifest))
  const { rules, alternatives } = audit(manifest, sources, anchors)
  auditResults(manifest, results)
  for (const [file, contents] of [
    ['manifest.tsv', manifest], ['results.tsv', results],
    ['../src/parser/rule.rs', ruleIds(manifest, readResultKinds(results))],
    ...driverEntries(manifest, readResultKinds(results), implementations),
    ['theorems.txt', theorems], ['implementations.tsv', implementations],
  ]) {
    const snapshot = new URL(file, folder)
    if (process.argv[2] === '--write') writeFileSync(snapshot, contents)
    else assert.equal(readFileSync(snapshot, 'utf8'), contents, `Stale ${file}. Run make ts-generate`)
  }
  console.log(`TypeScript inventory covers ${rules} rules and ${alternatives} alternatives`)
}
