import assert from 'node:assert/strict'
import { kindInfo, projectKind } from './kinds.mjs'
import { parse, ts } from './oracle.mjs'
import { sourceView } from './source.mjs'

const typescript = [
  '\uFEFFinterface I<in T, out U> extends M.Parent<T> {',
  '  a: string; b(x: T): U; [s: string]: U; (): void; new(): C;',
  '}',
  '@dec class C extends Base {',
  '  ; x = 1; static {} constructor(public x: T) {}',
  '  get a(){return 1} set a(v: T){} [name](){}',
  '}',
  'type Q = A.B; type F = (x: T) => x is S; type G = new (...args: Args) => C;',
  'type H = typeof f; type L = {}; type B = A[];',
  'type A = [T?, ...U[]] | [k?: K]; type U = A & B;',
  'type T = V extends infer W ? (W) : never; type C = this;',
  'type M = {readonly [K in keyof T]?: T[K]}; type X = `π${T}`;',
  'type P = import("m", {with:{type:"json"}}).X;',
  'const {a,b} = v, [x,,y,...rest] = w; const q = [1,, ...v, {a:1,b,...c}], r=x.y[z](q);',
  'new C(); tag`foo`; const a = (<T>b), f = function(){}, g = () => x;',
  'delete obj.a; typeof v; void w; async function* h(){yield await f()}',
  '++a; b--; x+y; a ? b : c; `z${v}`; const b = class {}; const f = q<T>;',
  'x as T; x!; import.meta; x satisfies T;',
  '; if (c) f(); do {} while (p); while (q) break; for (;;) continue;',
  'for (x in xs){} for (x of xs){} with (o){}',
  'label: switch (x){ case 1: throw "z"; default: debugger; } try {} catch (e) {} finally {}',
  'enum E{A=0,B} namespace A.B { export const z = 1; } export as namespace X;',
  'import m = require("n"); import * as p from "x"; import {x as y} from "z";',
  'export {x}; export * as M from "m"; export = y;',
  'type A = *; type B = ?T; type C = !T; type D = function(module:pkg.T, ?, ...T=): void;',
].join('\r\n')

const tsx = 'const element = <><a:b a:b={x} {...props}> 𝄞\n <C/></a:b></>;'

const spellings = new Map([
  ['ComputedPropertyName', '[name]'],
  ['TypePredicate', 'x is S'],
  ['TemplateLiteralType', '`π${T}`'],
  ['OmittedExpression', ''],
  ['TypeAssertionExpression', '<T>b'],
  ['MetaProperty', 'import.meta'],
  ['JSDocNamepathType', 'module:pkg.T'],
  ['JSDocOptionalType', '...T='],
  ['JsxText', ' 𝄞\n '],
  ['JsxSelfClosingElement', '<C/>'],
])

const seen = new Set()
function probeNodes(fileName, text) {
  const file = parse(fileName, text)
  assert.deepEqual(file.parseDiagnostics, [], fileName)
  const view = sourceView(file)
  const size = Buffer.byteLength(text)
  assert.deepEqual(view.span(file), [0, size])
  assert.equal(view.raw(file), text)
  function visit(node) {
    const name = projectKind(node.kind)
    const [start, end] = view.span(node)
    assert.ok(Number.isInteger(start) && Number.isInteger(end), name)
    assert.ok(0 <= start && start <= end && end <= size, name)
    if (node.kind >= ts.SyntaxKind.FirstNode) seen.add(name)
    if (spellings.has(name)) assert.equal(view.raw(node), spellings.get(name), name)
    ts.forEachChild(node, visit)
  }
  visit(file)
}

probeNodes('nodes.ts', typescript)
probeNodes('nodes.tsx', tsx)
const expected = new Set()
for (let i = 0; i < ts.SyntaxKind.Count; i++) {
  const { name, role } = kindInfo(i)
  if (role === 'node') expected.add(name)
}
assert.equal(expected.size, 147)
assert.deepEqual(seen, expected)
