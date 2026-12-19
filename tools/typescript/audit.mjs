import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { readFileSync, writeFileSync } from 'node:fs'
import { compilerAnchors } from './anchors.mjs'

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

export function audit(manifest, sources, anchors) {
  const alternatives = new Map()
  const rules = new Set()
  let previous = ''
  for (const [id, modes, owner] of rows(manifest, 'id\tmodes\towner')) {
    assert.match(id, /^[a-z][a-z0-9_]*\.[a-z][a-z0-9_]*$/)
    assert.ok(id > previous, `Unsorted inventory at ${id}`)
    previous = id
    assert.ok(['ts', 'tsx', 'ts,tsx'].includes(modes), id)
    assert.match(owner, /^(?:[1-9]|[1-7][0-9]|80)$/)
    alternatives.set(id, { modes, owner })
    rules.add(id.split('.')[0])
  }
  const missing = new Set(alternatives.keys())
  for (const [source, anchor, modes, owner, id] of rows(sources, 'source\tanchor\tmodes\towner\tid')) {
    assert.match(source, /^[a-z][a-z0-9_]*$/)
    assert.ok(anchors.has(anchor), `Unknown compiler anchor ${anchor}`)
    assert.ok(alternatives.has(id), `Unknown Lean alternative ${id}`)
    assert.deepEqual({ modes, owner }, alternatives.get(id), source)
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
  const sections = output.split('\n\n')
  assert.equal(sections.length, 2, 'Expected inventory and theorem list')
  const manifest = sections[0] + '\n'
  const { rules, alternatives } = audit(manifest, sources, compilerAnchors())
  for (const [file, contents] of [['manifest.tsv', manifest], ['theorems.txt', sections[1]]]) {
    const snapshot = new URL(file, folder)
    if (process.argv[2] === '--write') writeFileSync(snapshot, contents)
    else assert.equal(readFileSync(snapshot, 'utf8'), contents, `Stale ${file}. Run make ts-generate`)
  }
  console.log(`TypeScript inventory covers ${rules} rules and ${alternatives} alternatives`)
}
