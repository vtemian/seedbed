import assert from 'node:assert/strict'
import { diagnostics, parse, ts } from './oracle.mjs'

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

const kinds = Object.values(ts.SyntaxKind)
  .filter(value => Number.isInteger(value) && value !== ts.SyntaxKind.Count)
assert.equal(new Set(kinds).size, 359)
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
