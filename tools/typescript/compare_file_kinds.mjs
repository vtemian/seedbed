import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { rustFileInfo } from './file_info.mjs'
import { diagnostics, parse, ts } from './oracle.mjs'

const profiles = {
  ts: ['file.ts', 'file.D.ts', 'file.D.css.ts', 'd.css.ts', 'a.d.dir/file.ts', 'a.d.dir\\file.ts',
    'a.d.ts/../file.ts', 'file.d.ts/file.ts', 'π.ts', 'dir/.ts'],
  tsx: ['file.tsx', 'file.d.tsx', 'style.d.css.tsx', 'view.d.ts/file.tsx'],
  mts: ['file.mts', 'file.D.mts', 'style.d.css.mts', 'dir/.mts'],
  cts: ['file.cts', 'file.D.cts', 'style.d.css.cts', 'dir/.cts'],
  dts: ['file.d.ts', '.d.ts', 'style.d.css.ts', 'a.d..ts', '.d.foo.ts', 'a.d.BIN.more.ts',
    'a.d.π.ts', 'a.d.foo.d.css.ts', 'a.d.mts.ts', 'dir\\style.d.css.ts'],
  dmts: ['file.d.mts', '.d.mts', 'dir/file.d.mts'],
  dcts: ['file.d.cts', '.d.cts', 'dir\\file.d.cts'],
}
const unsupported = [
  'file', 'file.js', 'file.jsx', 'file.mtsx', 'file.d.tsx.bak', 'file.ts/', 'file.ts?x',
  'file.TS', 'file.TSX', 'file.MTS', 'file.CTS', 'file.d.TS', 'file.d.Mts', 'file.d.cTs',
]
const names = []
const expected = []

function later(file) {
  assert.deepEqual(file.parseDiagnostics, [], file.fileName)
  const { syntactic, later } = diagnostics(file)
  assert.deepEqual(syntactic, [], file.fileName)
  return later.map(d => [d.code, d.start, d.length])
}

function awaitKinds(name) {
  return [false, true].map(external => {
    const file = parse(name, 'await(x);' + (external ? ' export {};' : ''))
    assert.deepEqual(file.parseDiagnostics, [], name)
    assert.equal(ts.isExternalModule(file), external, name)
    const expression = file.statements[0].expression
    const awaited = external && !file.isDeclarationFile
    assert.equal(expression.kind, awaited ? ts.SyntaxKind.AwaitExpression : ts.SyntaxKind.CallExpression, name)
    return ts.isAwaitExpression(expression)
  })
}

for (const [kind, paths] of Object.entries(profiles)) {
  for (const name of paths) {
    const file = parse(name, 'let x: number')
    const mode = file.scriptKind === ts.ScriptKind.TSX ? 'tsx' : 'ts'
    assert.equal(file.scriptKind, ts.getScriptKindFromFileName(name), name)
    assert.equal(file.languageVariant, mode === 'tsx' ? ts.LanguageVariant.JSX : ts.LanguageVariant.Standard)
    const ambient = file.isDeclarationFile
    assert.deepEqual(later(file), ambient ? [[1046, 0, 3]] : [], name)
    const restricted = ['mts', 'cts', 'dmts', 'dcts'].includes(kind)
    if (mode === 'ts') {
      const sample = parse(name, 'const f = <T>(x:T)=>x; const y = <number>1;')
      const issues = later(sample).filter(([code]) => code === 7059 || code === 7060)
      assert.deepEqual(issues, restricted ? [[7060, 11, 1], [7059, 33, 9]] : [], name)
    } else {
      const jsx = parse(name, '<A/>')
      assert.deepEqual(jsx.parseDiagnostics, [], name)
      assert.ok(ts.isJsxSelfClosingElement(jsx.statements[0].expression), name)
    }
    names.push(name)
    expected.push([kind, mode, ambient, restricted, ...awaitKinds(name)].join('\t'))
  }

  const name = paths[0]
  for (const [text, external] of [
    ['import X = require("pkg");', true], ['import X = A.B;', false],
    ['function f() { return import.meta.url; }', true], ['import("pkg");', false],
    ['export = x;', true], ['export as namespace X;', false],
    ['type T = import("pkg").T;', false], ['namespace N { export const x = 1; }', false],
  ]) {
    const file = parse(name, text)
    assert.deepEqual(file.parseDiagnostics, [], name)
    assert.equal(ts.isExternalModule(file), external, text)
  }
}

const { PossiblyContainsDynamicImport: dynamic, PossiblyContainsImportMeta: meta } = ts.NodeFlags
for (const name of ['module.ts', 'module.tsx']) {
  for (const [text, flags, indicator] of [
    ['import.meta', meta, 'import.meta'],
    ['import.\\u006deta', meta, 'import.\\u006deta'],
    ['import.unknown', meta], ['import.#meta', meta], ['new.meta', 0],
    ['import("m")', dynamic], ['type T = import("m").T', dynamic],
    ['import.defer', 0], ['import.defer("m")', dynamic], ['import.d\\u{65}fer("m")', dynamic],
    ['import.defer?.("m")', 0], ['import.defer<T>("m")', dynamic],
    ['import.defer<<T>()=>T>("m")', 0], ['import.defer< <T>()=>T>("m")', dynamic],
    ['import < x', dynamic], ['import.defer < x', dynamic],
    ['x < import.meta', dynamic | meta, 'import.meta'], ['x < import.defer', dynamic],
    ['x++ < import.meta', meta, 'import.meta'], ['(x++) < import.meta', dynamic | meta, 'import.meta'],
    ['x < T; y > import.meta', meta, 'import.meta'],
    ['x.y<T>() < import.meta', dynamic | meta, 'import.meta'],
    ['x<typeof import("m").T>()', dynamic], ['import.meta; import("m")', dynamic | meta, 'import.meta'],
    ['import.meta; export {}', meta, 'export {}'],
  ]) {
    const file = parse(name, text)
    assert.deepEqual(file.parseDiagnostics, [], text)
    assert.equal(file.flags, flags, text)
    assert.equal(ts.isExternalModule(file), indicator !== undefined, text)
    assert.equal(file.externalModuleIndicator?.getText(file), indicator, text)
    assert.equal(ts.isFileProbablyExternalModule(file), file.externalModuleIndicator, text)
  }
}

for (const name of ['//host.d.ts', '//host.d.css.ts', '\\\\host.d.css.ts', 'file://host.d.css.ts',
  'C://host.d.css.ts', '//host/style.d.css.ts', 'file://host/style.d.css.ts']) {
  const file = parse(name, '')
  const ambient = file.isDeclarationFile
  names.push(name)
  expected.push([ambient ? 'dts' : 'ts', 'ts', ambient, false, ...awaitKinds(name)].join('\t'))
}

for (const name of unsupported) {
  assert.throws(() => parse(name, ''), /Unsupported TypeScript filename/, name)
  if (/\.(?:tsx?|mts|cts)$/i.test(name)) {
    const inferred = name.endsWith('.TSX') ? ts.ScriptKind.TSX : ts.ScriptKind.TS
    assert.equal(ts.getScriptKindFromFileName(name), inferred, name)
  }
  names.push(name)
  expected.push('-')
}

const output = execFileSync('env', [
  '-u', 'GIT_DIR', '-u', 'GIT_INDEX_FILE', '-u', 'GIT_WORK_TREE',
  'lake', 'env', 'lean', '--run', '../tools/typescript/FileKinds.lean', ...names,
], { cwd: new URL('../../lean/', import.meta.url), encoding: 'utf8' })
const lines = output.split(/\r?\n/)
assert.equal(lines.pop(), '', 'Missing final newline')
assert.equal(lines.length, names.length, 'File kind result count')
const rust = rustFileInfo('kind', names)
for (const [i, name] of names.entries()) {
  assert.equal(lines[i], expected[i], name)
  assert.equal(rust[i], lines[i].split('\t')[0], name)
}
console.log('Rust, Lean and the TypeScript adapter agree on ' + names.length + ' filename cases across seven file kinds')
