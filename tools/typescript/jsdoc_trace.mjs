import assert from 'node:assert/strict'
import { parse, ts } from './oracle.mjs'
import { scannerOracle } from './scanner.mjs'
import { sourceView } from './source.mjs'
import { syntaxKeys } from './tree.mjs'

function syntax(file, identifiers = new Map()) {
  function visit(n) {
    if (Array.isArray(n)) return [n.pos, n.end, n.hasTrailingComma, n.map(visit)]
    if (n?.kind === undefined) return n
    const pos = ts.isIdentifier(n) ? identifiers.get(n.pos) ?? n.pos : n.pos
    const fields = syntaxKeys(file, n).map(key => [key, visit(n[key])])
    return [n.kind, pos, n.end, n.flags, fields]
  }
  return [file.flags, visit(file.statements), visit(file.endOfFileToken)]
}

function inlineTrivia(text) {
  const spaces = ['', ' ', '\u00a0', '\u2000', '\u00a0\u00a0']
  return text.replace(/./gsu, ch => spaces[Buffer.byteLength(ch)])
}

export function jsdocTrace(file, root, trace) {
  const { text } = file
  assert.deepEqual(file.parseDiagnostics, [], text)
  const view = sourceView(file)
  const intervals = []
  function collect(n) {
    if (ts.isParameter(n) && ts.isJSDocFunctionType(n.parent)) {
      const type = n.type
      const inner = ts.isJSDocOptionalType(type) ? type.type : type
      intervals.push([view.offset(type.pos), view.offset(inner.end)])
    }
    ts.forEachChild(n, collect)
  }
  collect(root)
  const scan = scannerOracle(file, view)
  const enabled = ts.createScanner(file.languageVersion, true, file.languageVariant, text)
  enabled.setScriptKind(file.scriptKind)
  enabled.setJSDocParsingMode(ts.JSDocParsingMode.ParseNone)
  enabled.setSkipJsDocLeadingAsterisks(true)
  const stars = new Map()
  const identifiers = new Map()
  const bytes = Buffer.from(text)
  let pos = view.offset(root.pos)
  for (const [i, entry] of trace.entries()) {
    assert.ok(Array.isArray(entry) && entry.length === 2, text)
    const [goal, row] = entry
    assert.equal(scan(pos, goal), row, text)
    const [kind, start, end, line] = row.split('\t')
    assert.ok(kind !== 'error' && Number(end) > pos, text)
    if (goal === 'normal' && kind === 'star' && line === '1' && !stars.has(i - 1) &&
        intervals.some(([from, to]) => from < pos && pos <= to)) {
      const full = view.utf16(pos)
      enabled.setTextPos(full)
      const next = enabled.scan()
      assert.equal(enabled.getTokenFullStart(), full, text)
      assert.ok(enabled.hasPrecedingJSDocLeadingAsterisks() && enabled.hasPrecedingLineBreak(), text)
      assert.ok(i + 1 < trace.length, text)
      assert.equal(view.offset(enabled.getTokenStart()), Number(trace[i + 1][1].split('\t')[1]), text)
      assert.equal(bytes.subarray(Number(start), Number(end)).toString(), '*', text)
      if (next === ts.SyntaxKind.AsteriskToken) {
        const trivia = text.slice(full, enabled.getTokenStart())
        const inline = inlineTrivia(trivia)
        assert.equal(inline.length, trivia.length)
        assert.equal(Buffer.byteLength(inline), Buffer.byteLength(trivia))
        bytes.write(inline, pos)
      } else bytes[Number(start)] = 32
      stars.set(i, pos)
      identifiers.set(full, enabled.getTokenStart())
    }
    pos = Number(end)
  }
  assert.equal(pos, view.offset(root.end), text)
  if (!stars.size) return { file, trace, skipped: 0 }

  const normalized = parse(file.fileName, bytes.toString())
  assert.deepEqual(normalized.parseDiagnostics, [], text)
  assert.deepEqual(syntax(normalized, identifiers), syntax(file), text)
  const rescan = scannerOracle(normalized, sourceView(normalized))
  const merged = trace.flatMap((entry, i) => {
    if (stars.has(i)) return []
    if (!stars.has(i - 1)) return [entry]
    const [goal, row] = entry
    const next = rescan(stars.get(i - 1), goal).split('\t')
    const original = row.split('\t')
    original.splice(3, 2, next[3], next[4])
    assert.deepEqual(next, original, text)
    return [[goal, next.join('\t')]]
  })
  return { file: normalized, trace: merged, skipped: stars.size }
}
