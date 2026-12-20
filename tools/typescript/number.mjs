import assert from 'node:assert/strict'
import { ts } from './oracle.mjs'
import { sourceView } from './source.mjs'

export function scanNumber(file, byte, afterMinus = false) {
  const view = sourceView(file)
  const s = ts.createScanner(ts.ScriptTarget.ESNext, true, file.languageVariant, file.text)
  s.setScriptKind(file.scriptKind)
  s.setTextPos(view.utf16(byte))
  const errors = []
  s.setOnError(({ code }, length) => {
    errors.push([code, view.offset(s.getTextPos()), length])
  })
  if (afterMinus) assert.equal(s.scan(), ts.SyntaxKind.MinusToken)
  const kind = s.scan()
  assert.ok(kind === ts.SyntaxKind.NumericLiteral || kind === ts.SyntaxKind.BigIntLiteral, file.text)
  return { kind, raw: s.getTokenText(), flags: s.getTokenFlags(),
    start: view.offset(s.getTokenStart()), stop: view.offset(s.getTokenEnd()), errors }
}
