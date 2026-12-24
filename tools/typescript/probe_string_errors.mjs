import assert from 'node:assert/strict'
import { parse, ts } from './oracle.mjs'
import { sourceView } from './source.mjs'
import { scanString } from './string.mjs'

const prefix = '/*🍐*/'
const start = Buffer.byteLength(prefix)
const { Unterminated, ContainsInvalidEscape, HexEscape, UnicodeEscape,
  ExtendedUnicodeEscape } = ts.TokenFlags

for (const name of ['string.ts', 'string.tsx']) {
  for (const quote of ["'", '"']) {
    function check(body, value, flags, errors, tail = '') {
      const raw = quote + body + (flags & Unterminated ? '' : quote)
      const file = parse(name, prefix + raw + tail)
      const stop = start + Buffer.byteLength(raw)
      assert.deepEqual(scanString(file, start), { raw, value, flags, start, stop, errors }, file.text)
      const first = file.parseDiagnostics[0]
      assert.ok(first, file.text)
      const offset = sourceView(file).offset(first.start)
      assert.deepEqual([first.code, offset, first.length], errors[0], file.text)
    }

    check('', '', Unterminated, [[1002, 9, 0]])
    for (const end of ['', '\r', '\n', '\r\n']) {
      check('𐐀', '𐐀', Unterminated, [[1002, 13, 0]], end)
    }
    check('\\', '', Unterminated, [[1126, 10, 0], [1002, 10, 0]])

    for (const [body, ...errors] of [
      ['\\x', [1125, 11, 0]],
      ['\\x1', [1125, 12, 0]],
      ['\\x1z', [1125, 12, 0]],
      ['\\u', [1125, 11, 0]],
      ['\\u123', [1125, 14, 0]],
      ['\\u{}', [1125, 12, 0]],
      ['\\u{', [1125, 12, 0], [1199, 12, 0]],
      ['\\u{41', [1199, 14, 0]],
      ['\\u{41z', [1199, 14, 0]],
      ['\\u{110000}', [1198, 12, 6]],
      ['\\u{00110000!', [1198, 12, 8], [1199, 20, 0]],
    ]) check(body, body, ContainsInvalidEscape, errors)

    for (const [body, ...errors] of [
      ['\\x', [1125, 11, 0], [1002, 11, 0]],
      ['\\u123', [1125, 14, 0], [1002, 14, 0]],
      ['\\u{', [1125, 12, 0], [1126, 12, 0], [1002, 12, 0]],
      ['\\u{41', [1126, 14, 0], [1002, 14, 0]],
      ['\\u{110000', [1198, 12, 6], [1126, 18, 0], [1002, 18, 0]],
    ]) check(body, body, ContainsInvalidEscape | Unterminated, errors)

    for (const [body, value, ...errors] of [
      ['\\08', '\x008', [1487, 9, 2]],
      ['\\00', '\0', [1487, 9, 3]],
      ['\\377', 'ÿ', [1487, 9, 4]],
      ['\\400', ' 0', [1487, 9, 3]],
      ['\\8', '8', [1488, 9, 2]],
      ['\\9', '9', [1488, 9, 2]],
      ['\\8\\9\\08', '89\x008', [1488, 9, 2], [1488, 11, 2], [1487, 13, 2]],
    ]) check(body, value, ContainsInvalidEscape, errors)
    check('\\x41\\8\\u0061\\u{62}', 'A8ab',
      HexEscape | ContainsInvalidEscape | UnicodeEscape | ExtendedUnicodeEscape, [[1488, 13, 2]])
  }
}

if (import.meta.main) console.log('TypeScript string error probes passed')
