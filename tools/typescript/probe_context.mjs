import assert from 'node:assert/strict'
import { diagnostics, parse, ts } from './oracle.mjs'
import { sourceView } from './source.mjs'

const k = ts.SyntaxKind
const { AwaitContext, YieldContext, DisallowInContext, DecoratorContext } = ts.NodeFlags
const both = AwaitContext | YieldContext
const calls = [[k.CallExpression, 0], [k.CallExpression, 0]]
const asyncGenerator = [[k.AwaitExpression, both], [k.YieldExpression, both]]
const asyncOnly = [[k.AwaitExpression, AwaitContext], [k.CallExpression, AwaitContext]]

function probe(name, text, expected = []) {
  const file = parse(name, text)
  const view = sourceView(file)
  assert.deepEqual(file.parseDiagnostics.map(d => [d.code, ...view.diagnostic(d)]), expected, text)
  return file
}

function contexts(file, kinds, expected) {
  const rows = []
  function visit(node) {
    if (kinds.includes(node.kind)) rows.push([node.kind, node.flags & (both | DisallowInContext | DecoratorContext)])
    ts.forEachChild(node, visit)
  }
  visit(file)
  assert.deepEqual(rows, expected, file.text)
}

const expressions = [k.CallExpression, k.AwaitExpression, k.YieldExpression]
for (const name of ['context.ts', 'context.tsx']) {
  contexts(probe(name, 'function f(){await(x); yield(y)}'), expressions, calls)
  contexts(probe(name, 'function f(){await x; yield y}'), expressions,
    [[k.AwaitExpression, 0], [k.YieldExpression, 0]])
  contexts(probe(name, 'async function f(){await(x); yield(y)}'), expressions, asyncOnly)
  contexts(probe(name, 'function* f(){await(x); yield(y)}'), expressions,
    [[k.CallExpression, YieldContext], [k.YieldExpression, YieldContext]])
  contexts(probe(name, 'async function* f(a=await(x), b=yield(y)){' +
    'function g(){await(x); yield(y)} await(x); yield(y)}'), expressions,
    [...asyncGenerator, ...calls, ...asyncGenerator])
  contexts(probe(name, 'async function* f(){' +
    'const g=()=>[await(x),yield(y)], h=async()=>[await(x),yield(y)]; await(x); yield(y)}'),
    expressions, [...calls, ...asyncOnly, ...asyncGenerator])
  contexts(probe(name, 'async function* f(){type T = A extends B ? C : D;}'),
    [k.TypeAliasDeclaration, k.ConditionalType, k.TypeReference], [
      [k.TypeAliasDeclaration, both], [k.ConditionalType, 0],
      [k.TypeReference, 0], [k.TypeReference, 0], [k.TypeReference, 0], [k.TypeReference, 0],
    ])
  contexts(probe(name, 'for (x = a ? x in y : b;;);'), [k.ConditionalExpression, k.InKeyword, k.ColonToken],
    [[k.ConditionalExpression, DisallowInContext], [k.InKeyword, 0], [k.ColonToken, DisallowInContext]])
  contexts(probe(name, '@(x ? a : b) class A {}'), [k.ParenthesizedExpression, k.ConditionalExpression],
    [[k.ParenthesizedExpression, DecoratorContext], [k.ConditionalExpression, 0]])
  contexts(probe(name, 'class C { [await(x)] = await(y) }'), expressions, calls)
  contexts(probe(name, 'export class C { [await(x)] = await(y) }'), expressions,
    [[k.AwaitExpression, AwaitContext], [k.CallExpression, 0]])

  const cls = probe(name, 'async function* f(){class C {' +
    '[await(x)] = await(y); [yield(x)] = yield(y); static a = await(x);' +
    'static {await(x); yield(y)} } await(x); yield(y)}')
  contexts(cls, expressions, [
    [k.AwaitExpression, both], [k.CallExpression, 0],
    [k.YieldExpression, both], [k.CallExpression, 0], [k.CallExpression, 0],
    ...asyncOnly, ...asyncGenerator,
  ])
  for (const [member, expected] of [
    ['static { await(1); }', [[18037, 19, 27]]],
    ['static async f() { await(1); }', []],
    ['static { return; }', [[18041, 19, 25]]],
    ['static f() { return; }', []],
  ]) {
    const file = probe(name, 'class C { ' + member + ' }')
    const { syntactic, later } = diagnostics(file)
    const view = sourceView(file)
    assert.deepEqual(syntactic, [], member)
    assert.deepEqual(later.map(d => [d.code, ...view.diagnostic(d)]), expected, member)
  }
  contexts(probe(name, 'for (x = class { p = x in y; };;);'),
    [k.PropertyDeclaration, k.BinaryExpression], [
      [k.BinaryExpression, DisallowInContext], [k.PropertyDeclaration, DisallowInContext],
      [k.BinaryExpression, 0],
    ])
}

const nested = probe('context.tsx',
  'async function* f(){return <A p={await(x)}><B>{yield(y)}</B>{await(z)}</A>}')
contexts(nested, [...expressions, k.JsxExpression], [
  [k.JsxExpression, both], [k.AwaitExpression, both],
  [k.JsxExpression, both], [k.YieldExpression, both],
  [k.JsxExpression, both], [k.AwaitExpression, both],
])
for (const [element, errors] of [
  ['<A>{x in y}</A>', [[1005, 15, 17], [1381, 19, 20]]],
  ['<A p={x in y}/>', [[1005, 17, 19], [1003, 21, 22]]],
]) {
  const text = 'for (x = ' + element + ';;);'
  probe('context.tsx', text, errors)
  const file = probe('context.tsx', text.replace('x in y', '(x in y)'))
  contexts(file, [k.BinaryExpression, k.JsxExpression, k.ParenthesizedExpression], [
    [k.BinaryExpression, DisallowInContext], [k.JsxExpression, DisallowInContext],
    [k.ParenthesizedExpression, DisallowInContext], [k.BinaryExpression, 0],
  ])
}

if (import.meta.main) console.log('TypeScript parser context probes passed')
