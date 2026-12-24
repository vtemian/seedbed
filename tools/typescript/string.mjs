import assert from 'node:assert/strict'
import { ts } from './oracle.mjs'
import { sourceView } from './source.mjs'

export const stringDiagnostics = {
  1002: 'unterminatedString', 1125: 'hexDigitExpected', 1126: 'unexpectedEndOfText',
  1198: 'unicodeOutOfRange', 1199: 'unterminatedUnicodeEscape',
  1487: 'legacyOctalEscape', 1488: 'nonOctalDecimalEscape',
}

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

export function stringExpected(file, pos) {
  const { raw, value, flags, start, stop, errors } = scanString(file, pos)
  assert.equal(start, pos, file.text)
  assert.equal(stop, start + Buffer.byteLength(raw), raw)
  assert.equal(Buffer.from(file.text).toString('utf8', start, stop), raw)
  assert.ok(raw[0] === '"' || raw[0] === "'", raw)
  const f = ts.TokenFlags
  const allowed = f.UnicodeEscape | f.ExtendedUnicodeEscape | f.HexEscape
  if (errors.length) {
    assert.equal(flags & ~(allowed | f.Unterminated | f.ContainsInvalidEscape), 0, raw)
    const [code, at] = errors[0]
    assert.ok(stringDiagnostics[code], 'Unexpected TS' + code)
    assert.ok(start <= at && at <= stop, raw)
    return stringDiagnostics[code] + ':' + at
  }
  assert.equal(flags & ~allowed, 0, raw)
  assert.equal(raw.at(-1), raw[0], raw)
  const bit = flag => Number(Boolean(flags & flag))
  const units = Array.from({ length: value.length }, (_, i) => value.charCodeAt(i))
  return [start, stop, raw.charCodeAt(0), bit(f.UnicodeEscape), bit(f.ExtendedUnicodeEscape),
    bit(f.HexEscape), units.join(',')].join(':')
}
