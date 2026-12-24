import assert from 'node:assert/strict'

export const categories = ['node', 'items', 'delimited', 'terminator', 'access', 'chain']

export function variant(rule) {
  const name = rule.split('_').map(part => part.charAt(0).toUpperCase() + part.slice(1)).join('')
  assert.match(name, /^[A-Z][a-zA-Z0-9]*$/)
  assert.notEqual(name, 'Self')
  return name
}

function enumeration(name, variants) {
  assert.equal(new Set(variants).size, variants.length, `Ambiguous ${name} constructor`)
  return ['#[derive(Clone, Copy)]', `pub enum ${name} {`, ...variants.map(v => `    ${v},`), '}', '']
}

export function ruleIds(manifest, results) {
  const full = new Set()
  for (const row of manifest.trimEnd().split('\n').slice(1)) {
    const [id, , , stage] = row.split('\t')
    if (stage === 'full' || stage === 'shared') full.add(id.split('.')[0])
  }
  const groups = new Map(categories.map(kind => [kind, []]))
  for (const [rule, kind] of results) {
    if (!full.delete(rule)) continue
    assert.ok(groups.has(kind), `Unexpected parser result ${kind} for ${rule}`)
    groups.get(kind).push(variant(rule))
  }
  assert.equal(full.size, 0, `Missing parser results for ${[...full]}`)
  const active = categories.filter(kind => groups.get(kind).length)
  assert.ok(active.length, 'Empty full grammar')
  const ids = active.map(kind => `${variant(kind)}(${variant(kind)}Rule)`)
  const lines = enumeration('Rule', ids)
  for (const kind of active) lines.push(...enumeration(variant(kind) + 'Rule', groups.get(kind)))
  return lines.join('\n')
}
