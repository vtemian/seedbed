import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { projectFlags, projectFull } from './full_tree.mjs'
import { parse, ts } from './oracle.mjs'
import { compareTrace } from './scanner.mjs'
import { sourceView } from './source.mjs'

const output = execFileSync('env', [
  '-u', 'GIT_DIR', '-u', 'GIT_INDEX_FILE', '-u', 'GIT_WORK_TREE',
  'lake', 'env', 'lean', '--run', '../tools/typescript/FullTreeProbe.lean',
], { cwd: new URL('../../lean/', import.meta.url), encoding: 'utf8' })
const { schema, cases, contexts, literals } = JSON.parse(output)
const layouts = new Map(schema)
const fixtures = new Map(cases.map(sample => [sample.name, sample]))
assert.equal(layouts.size, schema.length)
assert.equal(fixtures.size, cases.length)

function compare({ name, text, tree }, change) {
  const file = parse(name, text)
  assert.deepEqual(file.parseDiagnostics, [], name)
  if (change) change(file.statements[0])
  assert.deepEqual(projectFull(file, layouts), tree, name)
  return file
}

for (const sample of cases) compare(sample)

const k = ts.SyntaxKind
const literalKinds = new Map([
  ['null', k.NullKeyword], ['true', k.TrueKeyword], ['false', k.FalseKeyword],
  ['number', k.NumericLiteral], ['bigint', k.BigIntLiteral], ['string', k.StringLiteral],
  ['regex', k.RegularExpressionLiteral],
])
const missing = new Set([...literalKinds.keys()].flatMap(label => [label + '.ts', label + '.tsx']))
for (const sample of literals) {
  const { name, label, trace } = sample
  const file = compare(sample)
  assert.equal(file.statements.length, 1, name)
  const [statement] = file.statements
  assert.ok(ts.isExpressionStatement(statement), name)
  assert.equal(statement.expression.kind, literalKinds.get(label), `${name} literal ${label}`)
  compareTrace(file, trace)
  for (const [i, [goal]] of trace.entries()) {
    assert.equal(goal, i === 0 && label === 'regex' ? 'regex' : 'normal', `${name} token ${i} goal`)
  }
  if (!file.isDeclarationFile) missing.delete(label + name.slice(name.lastIndexOf('.')))
}
assert.equal(missing.size, 0, `Missing literal comparisons for ${[...missing].join(', ')}`)

assert.ok(contexts.length, 'Missing flag comparisons')
for (const { name, text, flags } of contexts) {
  const file = parse(name, text)
  assert.deepEqual(file.parseDiagnostics, [], text)
  const subjects = []
  function visit(node) {
    if (ts.isIdentifier(node) && node.text === 'subject') subjects.push(node)
    ts.forEachChild(node, visit)
  }
  visit(file)
  assert.equal(subjects.length, 1, text)
  assert.deepEqual(projectFlags(subjects[0], sourceView(file)), flags, text)
}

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
for (const bit of [
  ts.NodeFlags.DisallowInContext, ts.NodeFlags.YieldContext, ts.NodeFlags.DecoratorContext,
  ts.NodeFlags.AwaitContext, ts.NodeFlags.DisallowConditionalTypesContext, ts.NodeFlags.InWithStatement,
  ts.NodeFlags.IdentifierHasExtendedUnicodeEscape, ts.NodeFlags.Synthesized,
]) reject('access.ts', n => { n.expression.expression.name.flags ^= bit })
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
reject('overload.ts', n => { n.name.flags &= ~ts.NodeFlags.Ambient })
reject('overload.ts', n => { n.parameters.pos++ })
reject('attributes.tsx', n => { n.expression.attributes.properties = undefined })
reject('text.tsx', n => { n.expression.children[0].text = ' ' })
reject('text.tsx', n => { n.expression.children[0].containsOnlyTriviaWhiteSpaces = false })
for (const [index, key, value] of [
  [0, 'kind', ts.SyntaxKind.FalseKeyword], [1, 'kind', ts.SyntaxKind.NullKeyword],
  [2, 'kind', ts.SyntaxKind.TrueKeyword], [3, 'text', '0xF_F'], [3, 'numericLiteralFlags', 0],
  [4, 'text', '0b1_0n'], [5, 'text', '🍐\uFFFD'], [5, 'singleQuote', true],
  [5, 'hasExtendedUnicodeEscape', false], [6, 'text', '/x/g'],
]) reject('literals.ts', n => { n.expression.elements[index][key] = value })

console.log(`Matched ${cases.length} Lean trees, ${literals.length} literals and ${contexts.length} contexts, ` +
  `rejected ${mutations} mutations`)
