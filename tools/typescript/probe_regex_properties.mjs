import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { ts } from './oracle.mjs'

const lean = JSON.parse(execFileSync('env', [
  '-u', 'GIT_DIR', '-u', 'GIT_INDEX_FILE', '-u', 'GIT_WORK_TREE',
  'lake', 'env', 'lean', '--run', '../tools/typescript/RegexProperties.lean',
], { cwd: new URL('../../lean/', import.meta.url), encoding: 'utf8' }))

const bundle = readFileSync(new URL(import.meta.resolve('typescript')), 'utf8')
const start = bundle.indexOf('var nonBinaryUnicodeProperties = ')
const end = bundle.indexOf('\n// src/compiler/utilitiesPublic.ts\n', start)
assert.ok(start > 0 && end > start)
const file = ts.createSourceFile('properties.js', bundle.slice(start, end), ts.ScriptTarget.ESNext, true)
assert.equal(file.parseDiagnostics.length, 0)
assert.equal(file.statements.length, 5)

function initializer(i, name) {
  const declarations = file.statements[i].declarationList.declarations
  assert.equal(declarations.length, 1)
  assert.equal(declarations[0].name.text, name)
  return declarations[0].initializer
}

function argument(n, name) {
  assert.ok(ts.isNewExpression(n) || ts.isCallExpression(n))
  assert.equal(n.expression.getText(file), name)
  assert.equal(n.arguments.length, 1)
  return n.arguments[0]
}

function fields(n) {
  assert.ok(ts.isObjectLiteralExpression(n))
  return n.properties.map(p => {
    assert.ok(ts.isPropertyAssignment(p) && ts.isIdentifier(p.name))
    return [p.name.text, p.initializer]
  })
}

function string(n) {
  assert.ok(ts.isStringLiteral(n))
  return n.text
}

function compareSet(n, values) {
  const array = argument(n, 'Set')
  assert.ok(ts.isArrayLiteralExpression(array))
  assert.deepEqual(values.toSorted(), [...new Set(array.elements.map(string))].sort())
}

const names = argument(initializer(0, 'nonBinaryUnicodeProperties'), 'Map')
const entries = fields(argument(names, 'Object.entries')).map(([name, value]) => [name, string(value)])
assert.deepEqual(lean.names.toSorted(), entries.sort())
compareSet(initializer(1, 'binaryUnicodeProperties'), lean.binary)
compareSet(initializer(2, 'binaryUnicodePropertiesOfStrings'), lean.strings)
const tables = fields(initializer(3, 'valuesOfNonBinaryUnicodeProperties'))
assert.deepEqual(tables.map(([name]) => name), ['General_Category', 'Script', 'Script_Extensions'])
compareSet(tables[0][1], lean.categories)
compareSet(tables[1][1], lean.scripts)
assert.equal(tables[2][1].getText(file), 'void 0')
assert.equal(file.statements[4].getText(file),
  'valuesOfNonBinaryUnicodeProperties.Script_Extensions = valuesOfNonBinaryUnicodeProperties.Script;')

let count = 0
function probe(property, flag = 'u', expected) {
  const source = '/\\p{' + property + '}/' + flag
  const scanner = ts.createScanner(ts.ScriptTarget.ESNext, true, ts.LanguageVariant.Standard, source)
  const errors = []
  scanner.setOnError(({ code, category }) => {
    if (category === ts.DiagnosticCategory.Error) errors.push(code)
  })
  assert.equal(scanner.scan(), ts.SyntaxKind.SlashToken)
  assert.equal(scanner.reScanSlashToken(true), ts.SyntaxKind.RegularExpressionLiteral, source)
  assert.equal(scanner.getTokenText(), source)
  assert.deepEqual(errors, expected ? [expected] : [], source)
  count++
}

for (const value of [...lean.binary, ...lean.categories]) probe(value)
for (const value of lean.strings) probe(value, 'v')
for (const [name, target] of lean.names) {
  for (const value of target === 'General_Category' ? lean.categories : lean.scripts) probe(name + '=' + value)
}
probe('ascii', 'u', 1529)
probe('sc=latin', 'u', 1526)
probe('GC=Letter', 'u', 1524)
probe('RGI_Emoji', 'u', 1528)
console.log('Lean regex property tables agree with TypeScript across ' + count + ' scanner probes')
