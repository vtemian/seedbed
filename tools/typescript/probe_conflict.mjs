import assert from 'node:assert/strict'
import { parse, ts } from './oracle.mjs'
import { scannerOracle } from './scanner.mjs'
import { sourceView } from './source.mjs'

const k = ts.SyntaxKind

function probe(name, text) {
  const file = parse(name, text)
  const view = sourceView(file)
  const diagnostics = file.parseDiagnostics.map(d => [d.code, ...view.diagnostic(d)])
  const s = ts.createScanner(ts.ScriptTarget.ESNext, false, file.languageVariant, text)
  s.setScriptKind(file.scriptKind)
  const errors = []
  s.setOnError(({ code }, length) => {
    const start = s.getTextPos()
    errors.push([code, view.offset(start), view.offset(start + length)])
  })
  function scan(pos, jsx = false) {
    s.setTextPos(view.utf16(pos))
    const kind = jsx ? s.scanJsxToken() : s.scan()
    return [kind, view.offset(s.getTokenPos()), view.offset(s.getTextPos()), errors.splice(0)]
  }
  return { scan, diagnostics }
}

for (const name of ['conflict.ts', 'conflict.tsx']) {
  function marker(prefix, body, recognized) {
    const text = prefix + body
    const pos = Buffer.byteLength(prefix)
    const { scan, diagnostics } = probe(name, text)
    const [kind, start, , errors] = scan(pos)
    const expected = recognized ? [[1185, pos, pos + 7]] : []
    assert.equal(start, pos, text)
    assert.equal(kind === k.ConflictMarkerTrivia, recognized, text)
    assert.deepEqual(errors, expected, text)
    assert.deepEqual(diagnostics.filter(([code]) => code === 1185), expected, text)
  }
  for (const sign of '<>|=') {
    for (const width of [6, 7, 8]) {
      for (const tail of ['', ' ', '\t', 'x', '\n']) {
        const body = sign.repeat(width) + tail
        marker('', body, sign === '=' ? width >= 7 && body.length > 7 : width === 7 && tail === ' ')
      }
    }
    const body = sign.repeat(7) + ' branch'
    for (const end of ['\r', '\n', '\r\n', '\u2028', '\u2029']) marker('/*🍐*/' + end, body, true)
    for (const prefix of [' ', '\n\t', '\uFEFF', '\u0085', '/*🍐*/']) marker(prefix, body, false)
  }
  const { scan, diagnostics } = probe(name, '<<<<<<< a\nx;\n||||||| common\ny;\n=======\nz;\n>>>>>>> b\n')
  const spans = [[0, 9], [13, 31], [31, 42], [42, 51]]
  assert.deepEqual(diagnostics, spans.map(([pos]) => [1185, pos, pos + 7]))
  for (const [pos, end] of spans) {
    assert.deepEqual(scan(pos), [k.ConflictMarkerTrivia, pos, end, [[1185, pos, pos + 7]]])
  }
  for (const [tail, goal] of [
    ['>>>>>>> b\n/*', 'normal'], ['/unfinished', 'regex'], ['09', 'typeDelimiter'],
    ['a-b', 'jsxTag'], ['"oops', 'normal'], ['`oops', 'normal'],
  ]) {
    const file = parse(name, '/*🍐*/\u2028<<<<<<< a\n' + tail)
    const oracle = scannerOracle(file, sourceView(file))
    assert.equal(oracle(8, goal), 'error\tconflictMarker\t11')
    if (tail === '"oops') assert.equal(oracle(21, goal), 'error\tunterminatedString\t26')
    if (tail === '`oops') {
      assert.throws(() => oracle(21, goal), /Unexpected scanner diagnostic TS1160/)
      assert.throws(() => oracle(8, 'invalid'), /Unknown lexical goal/)
    }
  }
}

for (const sign of '<>|=') {
  const { scan, diagnostics } = probe('conflict.tsx', `<a>🍐\n${sign.repeat(7)} a\nx</a>;`)
  if (sign === '<') {
    assert.deepEqual(scan(3, true), [k.ConflictMarkerTrivia, 3, 17, [[1185, 8, 15]]])
    assert.deepEqual(diagnostics[0], [1185, 8, 15])
  } else {
    const errors = sign === '>' ? Array.from({ length: 7 }, (_, i) => [1382, 8 + i, 9 + i]) : []
    assert.deepEqual(scan(3, true), [k.JsxText, 3, 19, errors])
    assert.deepEqual(diagnostics, errors.concat(errors))
  }
}

if (import.meta.main) console.log('TypeScript conflict marker probes passed')
