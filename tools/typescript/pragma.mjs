import assert from 'node:assert/strict'
import { rustFileInfo } from './file_info.mjs'
import { parse, ts } from './oracle.mjs'
import { sourceView } from './source.mjs'

const modes = new Map([
  [undefined, null], [ts.ModuleKind.ESNext, 'import'], [ts.ModuleKind.CommonJS, 'require'],
])

export function comparePragmas(cases) {
  const codes = [1084, 1453, 2458]
  const missing = new Set(codes)
  let mixed = false
  const rust = rustFileInfo('issues', cases.map(c => c.text))
  const raw = rustFileInfo('single', cases.map(c => c.text))
  for (const [i, expected] of cases.entries()) {
    const { name, text } = expected
    const { single, ...publicFields } = expected
    assert.deepEqual(JSON.parse(raw[i]), single, name)
    assert.deepEqual(JSON.parse(rust[i]), expected.diagnostics, name)
    const file = parse(name, text)
    const view = sourceView(file)
    const span = ({ pos, end }) => [view.offset(pos), view.offset(end)]
    const pragmas = []
    for (const [key, entries] of file.pragmas) {
      if (!['reference', 'amd-module', 'amd-dependency'].includes(key)) continue
      for (const { range } of Array.isArray(entries) ? entries : [entries]) {
        pragmas.push([key, span(range)])
      }
    }
    pragmas.sort((a, b) => a[1][0] - b[1][0])
    function reference(item) {
      assert.ok(modes.has(item.resolutionMode), name)
      return { span: span(item), value: item.fileName, mode: modes.get(item.resolutionMode),
        preserve: item.preserve ?? false }
    }
    const diagnostics = []
    for (const d of file.parseDiagnostics) {
      if (codes.includes(d.code)) {
        missing.delete(d.code)
        diagnostics.push([d.code, view.diagnostic(d)])
      } else assert.equal(diagnostics.length, 0, `Parser error after pragma in ${name}`)
    }
    if (diagnostics.length && diagnostics.length < file.parseDiagnostics.length) mixed = true
    assert.deepEqual({
      name, text, pragmas, files: file.referencedFiles.map(reference),
      types: file.typeReferenceDirectives.map(reference), libs: file.libReferenceDirectives.map(reference),
      moduleName: file.moduleName ?? null,
      dependencies: file.amdDependencies.map(d => [d.path, d.name ?? null]), diagnostics,
    }, publicFields, name)
  }
  assert.deepEqual([...missing], [], 'Missing pragma diagnostics')
  assert.ok(mixed, 'Missing mixed parser and pragma errors')
}
