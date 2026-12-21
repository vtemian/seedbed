import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { projectFull } from './full_tree.mjs'
import { parse } from './oracle.mjs'

const output = execFileSync('env', [
  '-u', 'GIT_DIR', '-u', 'GIT_INDEX_FILE', '-u', 'GIT_WORK_TREE',
  'lake', 'env', 'lean', '--run', '../tools/typescript/FullTreeProbe.lean',
], { cwd: new URL('../../lean/', import.meta.url), encoding: 'utf8' })
const { schema, cases } = JSON.parse(output)
const layouts = new Map(schema)
const fixtures = new Map(cases.map(sample => [sample.name, sample]))
assert.equal(layouts.size, schema.length)
assert.equal(fixtures.size, cases.length)

function compare({ name, text, tree }, change) {
  const file = parse(name, text)
  assert.deepEqual(file.parseDiagnostics, [], name)
  if (change) change(file.statements[0])
  assert.deepEqual(projectFull(file, layouts), tree, name)
}

for (const sample of cases) compare(sample)

let mutations = 0
function reject(name, change) {
  const sample = fixtures.get(name)
  assert.ok(sample, name)
  assert.throws(() => compare(sample, change), assert.AssertionError, name)
  mutations++
}

reject('access.ts', n => { n.expression.expression.questionDotToken = undefined })
reject('access.ts', n => { n.expression.expression.end-- })
reject('access.ts', n => { n.expression.expression.flags = 0 })
reject('tuple.ts', n => {
  const member = n.type.elements[0]
  const name = member.name
  delete member.name
  member.name = name
})
reject('tuple.ts', n => { n.type.elements[0].name = undefined })
reject('tuple.ts', n => { n.type.elements[0].extra = n.name })
reject('array.ts', n => { n.expression.elements.shift() })
reject('array.ts', n => { n.expression.elements.hasTrailingComma = false })
reject('array.ts', n => { n.expression.elements[0].end++ })
reject('overload.ts', n => { n.modifiers = undefined })
reject('overload.ts', n => { n.parameters.pos++ })
reject('attributes.tsx', n => { n.expression.attributes.properties = undefined })
reject('text.tsx', n => { n.expression.children[0].text = ' ' })
reject('text.tsx', n => { n.expression.children[0].containsOnlyTriviaWhiteSpaces = false })

console.log(`Matched ${cases.length} Lean trees with TypeScript and rejected ${mutations} compiler tree mutations`)
