import assert from 'node:assert/strict'
import { kindInfo, projectKind } from './kinds.mjs'
import { diagnostics, parse, ts } from './oracle.mjs'
import './probe_assertions.mjs'
import './probe_conflict.mjs'
import './probe_context.mjs'
import './probe_directives.mjs'
import './probe_identifier.mjs'
import './probe_jsx_attributes.mjs'
import './probe_jsx_names.mjs'
import './probe_jsx_text.mjs'
import './probe_mixed.mjs'
import './probe_namepath.mjs'
import './probe_nodes.mjs'
import './probe_number.mjs'
import './probe_number_suffix.mjs'
import './probe_punctuation.mjs'
import './probe_regex.mjs'
import './probe_regex_checks.mjs'
import './probe_source.mjs'
import './probe_string.mjs'
import './probe_string_errors.mjs'
import './probe_template_escapes.mjs'
import './probe_template_spans.mjs'
import './probe_trivia.mjs'
import './probe_type_context.mjs'
import './probe_type_splits.mjs'

function locations(diagnostics) {
  return diagnostics
    .map(({ code, start, length }) => [code, start, length])
    .sort((a, b) => a[1] - b[1] || a[0] - b[0])
}

function probe(name, text, syntax = [], later = []) {
  const file = parse(name, text)
  const label = `${name} ${JSON.stringify(text)}`
  assert.deepEqual(locations(file.parseDiagnostics), syntax, `parse ${label}`)
  const result = diagnostics(file)
  assert.deepEqual(locations(result.syntactic), syntax, `syntactic ${label}`)
  assert.deepEqual(locations(result.later), later, `later ${label}`)
  return file
}

function statement(name, text) {
  const file = parse(name, text)
  assert.deepEqual(locations(file.parseDiagnostics), [], text)
  assert.equal(file.statements.length, 1)
  return file.statements[0]
}

function subtreeKinds(node) {
  const result = []
  function visit(child) {
    result.push(child.kind)
    ts.forEachChild(child, visit)
  }
  visit(node)
  return result
}

const kind = ts.SyntaxKind
for (let id = 0; id < kind.Count; id++) {
  const { name, role, reason } = kindInfo(id)
  assert.equal(ts.tokenToString(id) !== undefined, role === 'keyword' || role === 'punctuation', name)
  if (role === 'diagnostic' || role === 'excluded') {
    assert.ok(reason, name)
    assert.throws(() => projectKind(id), TypeError)
  } else if (id !== kind.JsxTextAllWhiteSpaces) {
    assert.equal(kind[projectKind(id)], id)
  }
}
for (const id of [-1, kind.Count, null, '1']) assert.throws(() => projectKind(id), RangeError)
assert.equal(projectKind(statement('a.ts', 'let x').kind), 'VariableStatement')
assert.deepEqual([kind.VariableStatement, kind.FirstStatement], [244, 244])

const pathText = '`foo#bar`'
const pathScanner = ts.createScanner(ts.ScriptTarget.ESNext, false, ts.LanguageVariant.Standard, pathText)
assert.deepEqual(Array.from({ length: 5 }, () => pathScanner.scanJsDocToken()), [62, 80, 63, 80, 62])
for (const [type, expected] of [
  ['*', [313]], ['(?)', [314]], ['?string', [315]], ['string!', [316]],
  ['function(string=):void', [318, 317]], ['function(...string):void', [318, 319]],
  [`function(module:${pathText}, string):void`, [318, 320]],
]) {
  const node = statement('a.ts', `type T = ${type}`).type
  const kinds = subtreeKinds(node).filter(k => k >= kind.FirstJSDocNode)
  assert.deepEqual(kinds, expected, type)
  for (const id of kinds) assert.equal(ts.SyntaxKind[projectKind(id)], id)
}

assert.throws(() => projectKind(kind.ImportTypeAssertionContainer))
for (const keyword of ['assert', 'with']) {
  const node = statement('a.ts', `type T = import("m", { ${keyword}: { type: "json" } }).X`).type
  assert.equal(projectKind(node.attributes.kind), 'ImportAttributes')
  assert.equal(projectKind(node.attributes.elements[0].kind), 'ImportAttribute')
  assert.ok(!subtreeKinds(node).includes(kind.ImportTypeAssertionContainer))
}

for (const [text, token] of [[' ', kind.JsxText], [' \n ', kind.JsxTextAllWhiteSpaces]]) {
  const jsx = `<a>${text}</a>`
  const scanner = ts.createScanner(ts.ScriptTarget.ESNext, false, ts.LanguageVariant.JSX, jsx)
  scanner.setTextPos(3)
  assert.equal(scanner.scanJsxToken(), token)
  assert.equal(projectKind(token), 'JsxText')
  const child = statement('a.tsx', jsx).expression.children[0]
  assert.equal(projectKind(child.kind), 'JsxText')
  assert.equal(child.containsOnlyTriviaWhiteSpaces, token === kind.JsxTextAllWhiteSpaces)
  assert.equal(jsx.slice(child.pos, child.end), text)
}

for (const name of ['x.js', 'x.jsx', 'x.ts.bak', 'x']) {
  assert.throws(() => parse(name, ''), /Unsupported TypeScript filename/)
}

probe('a.ts', 'const x = ;', [[1109, 10, 1]])
probe('a.ts', 'const x;', [], [[1155, 6, 1]])
probe('a.ts', 'const x: string = 1', [], [[2322, 6, 1]])
probe('a.ts', 'throw\nx', [], [[1142, 5, 0], [2304, 6, 1]])
probe('a.ts', 'let eval;')
probe('a.ts', '"use strict"; let eval;', [], [[1100, 18, 4]])
probe('a.ts', 'const r = /[/', [[1161, 10, 3]])
probe('a.ts', 'const r = /(/', [], [[1005, 12, 0]])
probe('a.ts', 'const r = /a/gg;', [], [[1500, 14, 1]])
probe('a.ts', '/// <reference bad="bad"/>\nlet a;', [[1084, 0, 26]])
probe('a.ts', '/// <amd-module name="one"/>\n/// <amd-module name="two"/>', [[2458, 29, 28]])

probe('a.tsx', '<A></B>', [[17002, 5, 1]])
probe('a.tsx', '<A p p/>', [], [[2304, 1, 1], [17001, 5, 1]])
probe('a.tsx', '<A p={}/>', [], [[2304, 1, 1], [17000, 5, 2]])
probe('a.tsx', '<A>{}</A>', [], [[2304, 1, 1], [2304, 7, 1]])

const arrow = 'const f = <T>(x:T)=>x'
probe('a.ts', arrow)
probe('a.tsx', arrow, [[17008, 11, 1], [1382, 19, 1], [1005, 21, 0]])
probe('a.tsx', 'const f = <T,>(x:T)=>x')
for (const name of ['a.mts', 'a.cts']) {
  probe(name, arrow, [], [[7060, 11, 1]])
  probe(name, 'const x = <T>y', [], [[7059, 10, 4], [2304, 11, 1], [2304, 13, 1]])
}

for (const name of ['a.d.ts', 'a.d.mts', 'a.d.cts', 'style.d.css.ts']) {
  const file = probe(name, 'let x: number', [], [[1046, 0, 3]])
  assert.ok(file.isDeclarationFile)
  probe(name, 'declare let x: number')
}

const script = probe('a.ts', 'await(x);', [], [[2311, 0, 5], [2304, 6, 1]])
const module = probe('a.ts', 'await(x); export {};', [], [[2304, 6, 1]])
const ambient = probe('a.d.ts', 'await(x); export {};', [], [[1036, 0, 5], [2311, 0, 5], [2304, 6, 1]])
assert.equal(ts.isExternalModule(script), false)
assert.equal(ts.isExternalModule(module), true)
assert.equal(ts.isExternalModule(ambient), true)
assert.ok(ts.isCallExpression(script.statements[0].expression))
assert.ok(ts.isAwaitExpression(module.statements[0].expression))
assert.ok(ts.isCallExpression(ambient.statements[0].expression))
assert.equal(module.statements[0].parent, module)
assert.equal(module.jsDocParsingMode, ts.JSDocParsingMode.ParseNone)
assert.equal(module.languageVersion, ts.ScriptTarget.ESNext)
console.log(`TypeScript ${ts.version} oracle probes passed on Node ${process.versions.node}`)
