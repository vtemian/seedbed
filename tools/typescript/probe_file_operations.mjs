import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { inventory } from './fixtures.mjs'
import { parse, ts } from './oracle.mjs'
import { sourceView } from './source.mjs'

const rows = JSON.parse(execFileSync('env', [
  '-u', 'GIT_DIR', '-u', 'GIT_INDEX_FILE', '-u', 'GIT_WORK_TREE',
  'lake', 'env', 'lean', '--run', '../tools/typescript/FileOperations.lean',
], { cwd: new URL('../../lean/', import.meta.url), encoding: 'utf8' }))

const expected = new Set([...inventory('file')].flatMap(([id, modes]) => modes.map(m => id + ':' + m)))
const possible = n => Boolean(n.transformFlags & ts.TransformFlags.ContainsPossibleTopLevelAwait)
const active = n => Boolean(n.flags & ts.NodeFlags.AwaitContext)

for (const row of rows) {
  const { id, suffix, text } = row
  const key = id + ':' + suffix
  assert.ok(expected.delete(key), `Unexpected or repeated file operation ${key}`)
  const name = 'operation.' + suffix
  const file = parse(name, text)
  const original = ts.createSourceFile(name, text, {
    languageVersion: ts.ScriptTarget.ESNext,
    jsDocParsingMode: ts.JSDocParsingMode.ParseNone,
    setExternalModuleIndicator() {},
  }, true, file.scriptKind)
  assert.equal(ts.isExternalModule(original), false, key)
  const view = sourceView(file)
  const span = ({ pos, end }) => [view.offset(pos), view.offset(end)]
  const pragmas = []
  let noDefaultLib = false
  for (const [kind, entries] of file.pragmas) {
    for (const item of [entries].flat()) {
      pragmas.push([kind, span(item.range)])
      if (kind === 'reference' && item.arguments['no-default-lib'] === 'true') noDefaultLib = true
    }
  }
  pragmas.sort((a, b) => a[1][0] - b[1][0])
  const diagnostics = file.parseDiagnostics.map(d => [d.code, view.diagnostic(d)])
  const indicator = file.externalModuleIndicator
  const reparsed = Boolean(ts.isFileProbablyExternalModule(original) && !original.isDeclarationFile && possible(original))
  const first = original.statements.map(n => [...span(n), possible(n), active(n)])
  const selected = file.statements.map(n => [...span(n), active(n)])
  assert.deepEqual(row, {
    id, suffix, text, pragmas, noDefaultLib, diagnostics, reparsed, first, selected,
    files: file.referencedFiles.map(span), types: file.typeReferenceDirectives.map(span),
    libs: file.libReferenceDirectives.map(span), moduleName: file.moduleName ?? null,
    dependencies: file.amdDependencies.map(d => [d.path, d.name ?? null]),
    indicator: indicator ? view.span(indicator) : null,
  }, key)
  const [rule, label] = id.split('.')
  const choices = {
    pragma: pragmas[0]?.[0].replaceAll('-', '_'),
    reference_directive: noDefaultLib ? 'no_default_lib' : file.typeReferenceDirectives.length ? 'types'
      : file.libReferenceDirectives.length ? 'lib' : file.referencedFiles.length ? 'path'
        : diagnostics[0]?.[0] === 1084 ? 'invalid' : undefined,
    amd_directive: file.moduleName != null ? 'module' : file.amdDependencies.length ? 'dependency' : undefined,
    external_module_indicator: !indicator ? 'script' : ts.isMetaProperty(indicator) ? 'import_meta' : 'explicit',
    reparse_module: reparsed && selected.length && (selected[0][2] ? 'replace' : 'retain'),
    source_file: reparsed ? 'reparsed' : 'single',
  }
  assert.equal(choices[rule], label, key)
}
assert.deepEqual([...expected], [], 'Missing file operations')
console.log(`Matched ${rows.length} file operations across both TypeScript dialects`)
