import assert from 'node:assert/strict'
import { ts } from './oracle.mjs'
import { sourceView } from './source.mjs'

export function scanString(file, byte) {
  const view = sourceView(file)
  const scanner = ts.createScanner(ts.ScriptTarget.ESNext, false, file.languageVariant, file.text)
  scanner.setScriptKind(file.scriptKind)
  scanner.setTextPos(view.utf16(byte))
  const errors = []
  scanner.setOnError(({ code }, length) => {
    errors.push([code, view.offset(scanner.getTextPos()), length])
  })
  assert.equal(scanner.scan(), ts.SyntaxKind.StringLiteral, file.text)
  return {
    raw: scanner.getTokenText(),
    value: scanner.getTokenValue(),
    flags: scanner.getTokenFlags(),
    start: view.offset(scanner.getTokenStart()),
    stop: view.offset(scanner.getTokenEnd()),
    errors,
  }
}
