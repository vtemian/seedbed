import assert from 'node:assert/strict'
import { parse, ts } from './oracle.mjs'
import { scannerOracle } from './scanner.mjs'
import { sourceView } from './source.mjs'

const k = ts.SyntaxKind

for (const [body, expected] of [
  [' // 🍐\r\n</A>', 'jsxText\t3\t13\t0\t'],
  [' \r\n\uFEFF{x}', 'jsxTextAllWhiteSpaces\t3\t9\t0\t'],
  ['</*', 'lessSlash\t3\t5\t0\t'],
  ['🍐>π}', 'error\tunexpectedJsxGreater\t7'],
  ['🍐}', 'error\tunexpectedJsxRightBrace\t7'],
  ['🍐\n<<<<<<< branch', 'error\tconflictMarker\t8'],
]) {
  const file = parse('text.tsx', '<A>' + body)
  assert.equal(scannerOracle(file, sourceView(file))(3, 'jsxChild'), expected, body)
}

function probe(text, pos = 0) {
  const file = parse('text.tsx', text)
  const view = sourceView(file)
  const s = ts.createScanner(ts.ScriptTarget.ESNext, true, file.languageVariant, text)
  s.setScriptKind(file.scriptKind)
  s.setTextPos(view.utf16(pos))
  const errors = []
  s.setOnError(({ code }, length) => {
    const start = s.getTextPos()
    errors.push([code, view.offset(start), view.offset(start + length)])
  })
  function jsx(kind, raw, expected = []) {
    const start = view.offset(s.getTextPos())
    assert.equal(s.scanJsxToken(), kind, text)
    assert.equal(view.offset(s.getTokenPos()), start, text)
    assert.equal(view.offset(s.getTextPos()), start + Buffer.byteLength(raw), text)
    assert.equal(s.getTokenText(), raw)
    if (kind === k.JsxText || kind === k.JsxTextAllWhiteSpaces) assert.equal(s.getTokenValue(), raw)
    assert.deepEqual(errors.splice(0), expected, text)
  }
  const diagnostics = file.parseDiagnostics.map(d => [d.code, ...view.diagnostic(d)])
  return { file, view, s, jsx, diagnostics }
}

for (const [tail, kind, raw] of [
  ['', k.EndOfFileToken, ''], ['{x}', k.OpenBraceToken, '{'],
  ['<', k.LessThanToken, '<'], ['<<', k.LessThanToken, '<'],
  ['</', k.LessThanSlashToken, '</'], ['</*', k.LessThanSlashToken, '</'],
]) {
  const body = ' / /*x*/ //\r\n🍐 &gt; &#125; &unknown; \\'
  const { jsx } = probe(body + tail)
  jsx(k.JsxText, body)
  jsx(kind, raw)
}

for (const line of ['\n', '\r', '\r\n', '\u2028', '\u2029']) {
  const spaces = '\u200B\u0085' + line + '\uFEFF'
  probe(spaces).jsx(k.JsxTextAllWhiteSpaces, spaces)
  probe(spaces + 'x').jsx(k.JsxText, spaces + 'x')
  probe('x' + line).jsx(k.JsxTextAllWhiteSpaces, 'x' + line)
  probe('π' + line).jsx(k.JsxTextAllWhiteSpaces, 'π' + line)
  probe('🍐' + line).jsx(k.JsxText, '🍐' + line)
  probe('<A>x' + line, 3).jsx(k.JsxText, 'x' + line)
}

for (const [body, errors] of [
  ['🍐>', [[1382, 7, 8]]],
  ['🍐}', [[1381, 7, 8]]],
  ['🍐>π}', [[1382, 7, 8], [1381, 10, 11]]],
]) {
  const { jsx, diagnostics } = probe('<A>' + body + '</A>', 3)
  jsx(k.JsxText, body, errors)
  jsx(k.LessThanSlashToken, '</')
  assert.deepEqual(diagnostics, errors.length === 1 ? errors : errors.concat(errors))
}

const conflict = '<A>🍐\n<<<<<<< branch\nx</A>'
probe(conflict, 8).jsx(k.LessThanToken, '<')
probe(conflict, 3).jsx(k.ConflictMarkerTrivia, '🍐\n<<<<<<< branch', [[1185, 8, 15]])

for (const parts of [[' // '], ['{/*x*/}'], ['π', '{/*x*/}', ' // 🍐 ']]) {
  const { file, view, s, jsx, diagnostics } = probe('<A>' + parts.join('') + '</A>', 3)
  assert.deepEqual(diagnostics, [])
  const children = file.statements[0].expression.children
  assert.deepEqual(children.map(view.raw), parts)
  for (const [i, raw] of parts.entries()) {
    const child = children[i]
    if (raw === '{/*x*/}') {
      assert.equal(child.kind, k.JsxExpression)
      assert.equal(child.expression, undefined)
      jsx(k.OpenBraceToken, '{')
      assert.equal(s.scan(), k.CloseBraceToken)
    } else {
      assert.equal(child.kind, k.JsxText)
      assert.equal(child.text, raw)
      jsx(k.JsxText, raw)
    }
    assert.equal(s.getTextPos(), child.end)
  }
  jsx(k.LessThanSlashToken, '</')
}

if (import.meta.main) console.log('TypeScript JSX text probes passed')
