import assert from 'node:assert/strict'
import { projectFull } from './full_tree.mjs'
import { parse, ts } from './oracle.mjs'
import { compareTrace } from './scanner.mjs'
import { sourceView } from './source.mjs'

const possible = n => Boolean(n.transformFlags & ts.TransformFlags.ContainsPossibleTopLevelAwait)
const active = n => Boolean(n.flags & ts.NodeFlags.AwaitContext)

export function compareSourceFile(sample, layouts) {
  let recovered = false
  let changed = false
  const { name, text } = sample
  const file = parse(name, text)
  const first = ts.createSourceFile(name, text, {
    languageVersion: ts.ScriptTarget.ESNext,
    jsDocParsingMode: ts.JSDocParsingMode.ParseNone,
    setExternalModuleIndicator() {},
  }, true, file.scriptKind)
  assert.equal(ts.isExternalModule(first), false, name)
  assert.deepEqual(file.parseDiagnostics, [], name)
  const view = sourceView(file)
  const span = n => [view.offset(n.pos), view.offset(n.end)]
  const end = view.offset(file.statements.end)
  const reparsed = Boolean(ts.isFileProbablyExternalModule(first) && !first.isDeclarationFile && possible(first))
  assert.equal(sample.moduleName, file.moduleName ?? null, name)
  assert.equal(sample.reparsed, reparsed, name)
  if (first.parseDiagnostics.length) {
    assert.equal(sample.first, null, name)
    assert.ok(reparsed, name)
    recovered = true
  } else {
    const original = first.statements.map(n => [...span(n), possible(n), active(n)])
    assert.deepEqual(sample.first, original, name)
    const inactive = new Set(first.statements.filter(n => !active(n)).map(n => n.pos))
    if (reparsed && file.statements.some(n => active(n) && inactive.has(n.pos))) changed = true
  }
  assert.deepEqual(sample.selected, file.statements.map(n => [...span(n), active(n)]), name)
  assert.deepEqual(sample.indicator, file.externalModuleIndicator ? view.span(file.externalModuleIndicator) : null, name)
  assert.deepEqual(sample.marks.slice(0, 2), [['file.elements', 0, end], ['statement_list.items', 0, end]], name)
  try {
    assert.deepEqual(projectFull(file, layouts), sample.tree)
    compareTrace(file, sample.trace)
  } catch (error) {
    throw new Error(`Source file mismatch in ${name} for ${JSON.stringify(text)}`, { cause: error })
  }
  return { recovered, changed }
}

export function compareSourceFiles(cases, layouts) {
  const missing = new Set(['.ts', '.tsx', '.mts', '.cts', '.d.ts', '.d.mts', '.d.cts'])
  let recovered = false
  let changed = false
  for (const sample of cases) {
    missing.delete(sample.name.match(/\.(?:d\.)?[mc]?tsx?$/)?.[0])
    const result = compareSourceFile(sample, layouts)
    recovered ||= result.recovered
    changed ||= result.changed
  }
  assert.deepEqual([...missing], [], 'Missing source file suffixes')
  assert.ok(recovered, 'Missing first-pass diagnostics')
  assert.ok(changed, 'Missing await context change')
}
