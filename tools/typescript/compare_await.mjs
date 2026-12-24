import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { parse, ts } from './oracle.mjs'
import { sourceView } from './source.mjs'

const active = node => Number(Boolean(node.flags & ts.NodeFlags.AwaitContext))
const possible = node => Number(Boolean(node.transformFlags & ts.TransformFlags.ContainsPossibleTopLevelAwait))
const cases = []

function probe(name, text, diagnostics = [], inspect) {
  const file = parse(name, text)
  const first = ts.createSourceFile(name, text, {
    languageVersion: ts.ScriptTarget.ESNext,
    jsDocParsingMode: ts.JSDocParsingMode.ParseNone,
    setExternalModuleIndicator() {},
  }, true, file.scriptKind)
  const before = sourceView(first)
  const after = sourceView(file)
  assert.equal(ts.isExternalModule(first), false)
  assert.deepEqual(first.parseDiagnostics, [], text)
  assert.deepEqual(file.parseDiagnostics.map(d => [d.code, ...after.diagnostic(d)]), diagnostics, text)
  const indicator = ts.isFileProbablyExternalModule(first)
  if (inspect) inspect(first, file, indicator)
  const originals = new Map()
  const marks = first.statements.map(node => {
    const start = before.offset(node.pos)
    originals.set(start, node)
    return [start, possible(node), active(node)].join(':')
  })
  const ends = file.statements.map(node => after.offset(node.end))
  const decisions = file.statements.map(node => {
    if (active(node)) return 'a'
    const start = after.offset(node.pos)
    const original = originals.get(start)
    assert.ok(original, text)
    assert.equal(node.kind, original.kind, text)
    assert.deepEqual(after.span(node), before.span(original), text)
    return 'k' + start
  })
  const input = [name, Number(Boolean(indicator)), marks.join(','), ends.join(',')].join('|')
  const expected = decisions.join(',')
  cases.push({ input, expected, text })
  return expected
}

function slashProbe(name, property, next, marker) {
  const text = 'await /import.' + property + '/ + x; ' + next
  const k = ts.SyntaxKind
  return probe(name, text, [], (first, file, indicator) => {
    assert.equal(indicator?.kind, marker, text)
    const original = first.statements[0].expression
    assert.equal(original.operatorToken.kind, k.SlashToken, text)
    assert.equal(original.left.operatorToken.kind, k.SlashToken, text)
    assert.equal(original.left.right.kind, k.MetaProperty, text)
    const replay = Boolean(indicator) && !file.isDeclarationFile
    const retained = replay && marker === k.MetaProperty ? undefined : marker
    assert.equal(file.externalModuleIndicator?.kind, retained, text)
    assert.ok(file.flags & ts.NodeFlags.PossiblyContainsImportMeta, text)
    const result = file.statements[0].expression
    if (replay) {
      assert.equal(result.operatorToken.kind, k.PlusToken, text)
      assert.equal(result.left.kind, k.AwaitExpression, text)
      assert.equal(result.left.expression.kind, k.RegularExpressionLiteral, text)
      assert.equal(result.left.expression.text, '/import.' + property + '/', text)
    } else assert.equal(result.operatorToken.kind, k.SlashToken, text)
  })
}

for (const suffix of ['ts', 'tsx', 'mts', 'cts', 'd.ts', 'd.mts', 'd.cts', 'd.css.ts']) {
  const name = 'await.' + suffix
  const ambient = suffix.startsWith('d.')
  probe(name, '')
  probe(name, 'await(x); y;')
  probe(name, 'x; export {};')
  assert.equal(probe(name, 'await(x);y;export {};'), ambient ? 'k0,k9,k11' : 'a,k9,k11')
  probe(name, 'export {}; await(x);')
  probe(name, 'await(x); await(y); z; export {};')
  probe(name, 'π; /*🍐*/ await(x); y; await(z); w; export {};')
  probe(name, 'await(x); f<await>(x); export {};')
  assert.equal(probe(name, 'await\nx;y;export {};'), ambient ? 'k0,k5,k8,k10' : 'a,a,a')
  probe(name, 'await\nx\nawait\ny; export {};')
  probe(name, 'class C{p=await(x)}export{}')
  probe(name, 'async function f(){await(x);} export {};')
  probe(name, 'await(x); function f(){ return import.meta.url; }')
  assert.equal(slashProbe(name, 'meta', 'await(y);', ts.SyntaxKind.MetaProperty), ambient ? 'k0,k24' : 'a,a')
  assert.equal(slashProbe(name, 'm\\u0065ta', 'y;', ts.SyntaxKind.MetaProperty), ambient ? 'k0,k29' : 'a,k29')
  assert.equal(slashProbe(name, 'foo', 'await(y);', undefined), 'k0,k23')
  assert.equal(slashProbe(name, 'meta', 'export {};', ts.SyntaxKind.ExportDeclaration),
    ambient ? 'k0,k24' : 'a,k24')
}

for (const name of ['await.ts', 'await.tsx']) {
  probe(name, 'await\nx; await(y); z; export {};')
  probe(name, 'await\nx; await\ny; z; export {};')
  probe(name, 'await\nx; f<await>(x); export {};', [[1109, 16, 17]])
}
probe('await.tsx', '<await/>;export{}')
probe('await.tsx', '<A p={await(x)}/>; <B/>; export {};')

const output = execFileSync('env', [
  '-u', 'GIT_DIR', '-u', 'GIT_INDEX_FILE', '-u', 'GIT_WORK_TREE',
  'lake', 'env', 'lean', '--run', '../tools/typescript/Await.lean', ...cases.map(c => c.input),
], { cwd: new URL('../../lean/', import.meta.url), encoding: 'utf8' })
const lines = output.split(/\r?\n/)
assert.equal(lines.pop(), '', 'Missing final newline')
assert.equal(lines.length, cases.length, 'Await decision count')
for (const [i, { input, expected, text }] of cases.entries()) {
  assert.equal(lines[i], expected, input + ' in ' + JSON.stringify(text))
}
console.log('Lean and TypeScript agree on top-level await reparsing for ' + cases.length + ' files')
