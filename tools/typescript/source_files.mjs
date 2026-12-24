import assert from 'node:assert/strict'
import { projectFull } from './full_tree.mjs'
import { parse, ts } from './oracle.mjs'
import { compareRows } from './rules.mjs'
import { compareTrace } from './scanner.mjs'
import { sourceView } from './source.mjs'

const possible = n => Boolean(n.transformFlags & ts.TransformFlags.ContainsPossibleTopLevelAwait)
const active = n => Boolean(n.flags & ts.NodeFlags.AwaitContext)

function sourceSuffix(name) {
  const match = name.match(/\.(?:d\.)?[mc]?tsx?$/)
  assert.ok(match, name)
  return match[0]
}

function compareFirstSelection(sample, first) {
  const { entries, selection } = sample.pass.tree
  const { indicator, possible: filePossible, candidates } = selection
  const { name } = sample
  assert.equal(candidates.length, entries.length, name)
  assert.equal(sample.reparsed, !first.isDeclarationFile && indicator !== null && filePossible, name)
  if (first.parseDiagnostics.length) {
    assert.equal(filePossible, true, name)
    for (const [i, entry] of entries.entries()) {
      if (entry.diagnostic !== null) assert.equal(candidates[i], true, name)
    }
    return
  }
  const node = ts.isFileProbablyExternalModule(first)
  assert.deepEqual(indicator, node ? sourceView(first).span(node) : null, name)
  assert.equal(filePossible, possible(first), name)
  assert.deepEqual(candidates, first.statements.map(n => possible(n) && !active(n)), name)
}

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
  if (sample.pass) compareFirstSelection(sample, first)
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

function firstRow(label, ext, bytes, { tree, trace }) {
  const mode = ext === 'tsx' ? 'tsx' : 'ts'
  const input = [mode, `full/first_pass/${ext}`, 0, ...bytes].join(' ')
  return { label: 'first pass ' + label, input, tree, trace }
}

function selectionCases(cases) {
  const changed = new Set(['.ts', '.tsx', '.mts', '.cts'])
  const retained = new Set(['.d.ts', '.d.mts', '.d.cts'])
  const priority = new Set(['.ts', '.tsx'])
  for (const { name, text, pass, indicator, reparsed } of cases) {
    const suffix = sourceSuffix(name)
    const first = pass.tree.selection
    if (text === 'await /import.meta/ + x; await(y);') {
      assert.deepEqual(first, { indicator: [7, 18], possible: true, candidates: [true, true] }, name)
      if (suffix.startsWith('.d.')) {
        assert.equal(reparsed, false, name)
        assert.deepEqual(indicator, first.indicator, name)
        retained.delete(suffix)
      } else {
        assert.equal(reparsed, true, name)
        assert.equal(indicator, null, name)
        changed.delete(suffix)
      }
    }
    if (text.startsWith('π; /*🍐*/ import.meta; export const')) {
      const start = Buffer.byteLength('π; /*🍐*/ import.meta; ')
      assert.deepEqual(first.indicator, [start, start + 'export const x = 1;'.length], name)
      assert.deepEqual(indicator, first.indicator, name)
      priority.delete(suffix)
    }
  }
  assert.deepEqual([...changed], [], 'Missing import.meta lost to regex during reparse')
  assert.deepEqual([...retained], [], 'Missing declaration file retaining import.meta')
  assert.deepEqual([...priority], [], 'Missing explicit module priority')
}

function firstFailures(edges) {
  const results = new Map(edges.map(({ label, pass }) => [label, pass.tree]))
  const entries = results.get('saved').entries
  assert.equal(entries.length, 2)
  const first = entries[0].diagnostic
  assert.equal(first.error, 'syntaxError')
  assert.ok(entries[1].diagnostic.offset > first.offset)
  assert.equal(results.get('savedScan').entries[0].diagnostic.error, 'unterminatedString')
  assert.deepEqual(results.get('saved').selection,
    { indicator: null, possible: true, candidates: [true, true] })
  assert.deepEqual(results.get('savedScan').selection,
    { indicator: null, possible: true, candidates: [true] })
  assert.equal(results.get('savedModule').entries[1].diagnostic.error, 'syntaxError')
  assert.deepEqual(results.get('savedModule').selection,
    { indicator: [14, 24], possible: true, candidates: [false, true, false] })
  assert.equal(results.get('savedScanModule').entries[0].diagnostic.error, 'unterminatedString')
  assert.deepEqual(results.get('savedScanModule').selection,
    { indicator: [11, 22], possible: true, candidates: [true, false] })
  const scope = results.get('functionScope').selection
  assert.equal(scope.possible, false)
  assert.deepEqual(scope.candidates, [true, false])
  assert.deepEqual(results.get('pragma').selection,
    { indicator: null, possible: false, candidates: [] })
  assert.deepEqual(results.get('bothFail'), { error: 'syntaxError', offset: 7 })
  for (const label of ['laterSyntax', 'laterScan', 'ambient']) {
    assert.deepEqual(results.get(label), first, label)
  }
  assert.deepEqual(results.get('miss'), { error: 'syntaxError', offset: 8 })
  assert.deepEqual(results.get('scan'), { error: 'unterminatedComment', offset: 4 })
  assert.deepEqual(results.get('utf8'), { error: 'invalidUtf8', offset: 2 })
  assert.deepEqual(results.get('pragma').entries, [])
}

function selectedRow(label, ext, bytes, tree, trace) {
  const mode = ext === 'tsx' ? 'tsx' : 'ts'
  const input = [mode, `full/selected/${ext}`, 0, ...bytes].join(' ')
  return { label: 'selected ' + label, input, tree, trace }
}

function sourceRow(label, ext, bytes, tree, trace) {
  const mode = ext === 'tsx' ? 'tsx' : 'ts'
  const input = [mode, 'full/source_file/' + ext, 0, ...bytes].join(' ')
  return { label: 'source file ' + label, input, tree, trace }
}

function parsedRow({ name, text, tree, indicator, reparsed, trace }, suffix) {
  return sourceRow(name, suffix.slice(1), Buffer.from(text), { file: tree, indicator, reparsed }, trace)
}

export function compareParsedSources(sources) {
  compareRows(sources.map(sample => parsedRow(sample, sourceSuffix(sample.name))))
}

export function compareSourceFiles(cases, layouts, edges) {
  const missing = new Set(['.ts', '.tsx', '.mts', '.cts', '.d.ts', '.d.mts', '.d.cts'])
  const rows = []
  const selected = []
  const parsed = []
  let recovered = false
  let changed = false
  for (const sample of cases) {
    const suffix = sourceSuffix(sample.name)
    missing.delete(suffix)
    const result = compareSourceFile(sample, layouts)
    const entries = sample.pass.tree.entries
    assert.equal(entries.some(e => e.diagnostic !== null), result.recovered, sample.name)
    rows.push(firstRow(sample.name, suffix.slice(1), Buffer.from(sample.text), sample.pass))
    const { statements, endOfFileToken } = Object.fromEntries(sample.tree.fields)
    const tree = { statements, eof: endOfFileToken.span, indicator: sample.indicator, reparsed: sample.reparsed }
    selected.push(selectedRow(sample.name, suffix.slice(1), Buffer.from(sample.text), tree, sample.trace))
    parsed.push(parsedRow(sample, suffix))
    recovered ||= result.recovered
    changed ||= result.changed
  }
  assert.deepEqual([...missing], [], 'Missing source file suffixes')
  assert.ok(recovered, 'Missing first-pass diagnostics')
  assert.ok(changed, 'Missing await context change')
  selectionCases(cases)
  firstFailures(edges)
  for (const { label, ext, bytes, pass } of edges) rows.push(firstRow(label, ext, bytes, pass))
  compareRows(rows)
  console.log(`Matched ${rows.length} first passes across Rust and Lean`)
  for (const { label, ext, bytes, selectionError } of edges) {
    if (selectionError) selected.push(selectedRow(label, ext, bytes, selectionError, []))
  }
  assert.ok(edges.find(e => e.label === 'saved')?.selectionError, 'Missing deferred selection error')
  compareRows(selected)
  const errors = new Map()
  for (const { label, ext, bytes, selectionError, sourceError } of edges) {
    if (selectionError) assert.deepEqual(sourceError, selectionError, label)
    if (!sourceError) continue
    errors.set(label, sourceError.error)
    parsed.push(sourceRow(label, ext, bytes, sourceError, []))
  }
  assert.equal(errors.get('pragma'), 'invalidReference')
  assert.equal(errors.get('mode'), 'invalidMode')
  assert.equal(errors.get('duplicate'), 'duplicateModule')
  assert.equal(errors.get('beforePragma'), 'syntaxError')
  compareRows(parsed)
  console.log('Matched ' + parsed.length + ' raw source files or parse errors across Rust and Lean')
  console.log(`Matched ${selected.length} selected statement lists or errors across Rust and Lean`)
}
