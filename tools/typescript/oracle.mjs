import assert from 'node:assert/strict'
import ts from 'typescript'
import profile from './package.json' with { type: 'json' }

export { ts }

assert.equal(process.versions.node, profile.engines.node, 'Unexpected Node version')
assert.equal(ts.version, profile.dependencies.typescript, 'Unexpected TypeScript version')
assert.equal(ts.SyntaxKind.Count, 359, 'Review the TypeScript syntax inventory')

const options = {
  target: ts.ScriptTarget.ESNext,
  module: ts.ModuleKind.ESNext,
  moduleDetection: ts.ModuleDetectionKind.Legacy,
  jsx: ts.JsxEmit.Preserve,
  noResolve: true,
  noEmit: true,
  noLib: true,
  types: [],
  strict: false,
  alwaysStrict: false,
  skipLibCheck: false,
}

export function parse(fileName, text) {
  if (!/\.(?:tsx?|mts|cts)$/.test(fileName)) {
    throw new TypeError(`Unsupported TypeScript filename ${fileName}`)
  }
  const kind = fileName.endsWith('.tsx') ? ts.ScriptKind.TSX : ts.ScriptKind.TS
  const file = ts.createSourceFile(fileName, text, {
    languageVersion: options.target,
    jsDocParsingMode: ts.JSDocParsingMode.ParseNone,
  }, true, kind)
  assert.ok(Array.isArray(file.parseDiagnostics), 'Missing TypeScript parse diagnostics')
  return file
}

function isolatedHost(file) {
  const path = ts.getNormalizedAbsolutePath(file.fileName, '/')
  const exists = name => ts.getNormalizedAbsolutePath(name, '/') === path
  return {
    fileExists: exists,
    readFile: name => exists(name) ? file.text : undefined,
    getSourceFile: name => exists(name) ? file : undefined,
    getCanonicalFileName: name => name,
    getDefaultLibFileName: () => 'lib.d.ts',
    getCurrentDirectory: () => '/',
    getNewLine: () => '\n',
    useCaseSensitiveFileNames: () => true,
    writeFile: () => assert.fail('Unexpected compiler output'),
  }
}

export function diagnostics(file) {
  const { fileName, scriptKind, isDeclarationFile } = file
  const external = ts.isExternalModule(file)
  const program = ts.createProgram([fileName], options, isolatedHost(file))
  assert.equal(program.getSourceFiles().length, 1)
  assert.equal(program.getSourceFile(fileName), file)
  assert.equal(file.scriptKind, scriptKind)
  assert.equal(file.isDeclarationFile, isDeclarationFile)
  assert.equal(ts.isExternalModule(file), external)
  const syntactic = program.getSyntacticDiagnostics(file)
  const later = syntactic.length === 0 ? program.getSemanticDiagnostics(file) : []
  return { syntactic, later }
}
