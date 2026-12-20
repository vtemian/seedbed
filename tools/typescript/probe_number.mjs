import assert from 'node:assert/strict'
import { scanNumber } from './number.mjs'
import { parse, ts } from './oracle.mjs'
import { sourceView } from './source.mjs'

const number = ts.SyntaxKind.NumericLiteral
const bigint = ts.SyntaxKind.BigIntLiteral
const { Scientific, HexSpecifier, BinarySpecifier, OctalSpecifier, Octal,
  ContainsSeparator, ContainsInvalidSeparator, ContainsLeadingZero } = ts.TokenFlags
const invalid = ContainsSeparator | ContainsInvalidSeparator
const prefix = '/*🍐*/'
const base = Buffer.byteLength(prefix)

for (const name of ['literal.ts', 'literal.tsx']) {
  for (const [text, flags, kind = number, raw = text] of [
    ['0', 0], ['.5', 0], ['1.', 0], ['1..x', 0, number, '1.'],
    ['1_000', ContainsSeparator], ['1.e2', Scientific], ['1E-2', Scientific],
    ['.1e+4', Scientific], ['1_2.3_4e-5_6', Scientific | ContainsSeparator],
    ['0b1010', BinarySpecifier], ['0o7_7', OctalSpecifier | ContainsSeparator],
    ['0XFa_bE', HexSpecifier | ContainsSeparator],
    ['0n', 0, bigint], ['1_2n', ContainsSeparator, bigint],
    ['1234567890123456789012345678901234567890n', 0, bigint],
    ['0B10_01n', BinarySpecifier | ContainsSeparator, bigint],
    ['0O755n', OctalSpecifier, bigint], ['0xAB_CDn', HexSpecifier | ContainsSeparator, bigint],
  ]) {
    const file = parse(name, prefix + text)
    assert.deepEqual(file.parseDiagnostics.map(d => d.code), [], text)
    assert.deepEqual(scanNumber(file, base), { kind, raw, flags,
      start: base, stop: base + raw.length, errors: [] }, text)
  }

  for (const [text, flags, code, start, length, raw = text, kind = number] of [
    ['0_1', invalid, 6188, 1, 1],
    ['1_', invalid, 6188, 1, 1],
    ['1__2', invalid, 6189, 2, 1],
    ['1._2', invalid, 6188, 2, 1],
    ['1e+_2', invalid | Scientific, 6188, 3, 1],
    ['0x_1', HexSpecifier | ContainsSeparator, 6188, 2, 1],
    ['0b1_2', BinarySpecifier | ContainsSeparator, 6188, 3, 1, '0b1_'],
    ['0o7__7', OctalSpecifier | ContainsSeparator, 6189, 4, 1],
    ['1e+', Scientific, 1124, 3, 0],
    ['1.e', Scientific, 1124, 3, 0],
    ['0x;', HexSpecifier, 1125, 2, 0, '0x'],
    ['0b2', BinarySpecifier, 1177, 2, 0, '0b'],
    ['0o8', OctalSpecifier, 1178, 2, 0, '0o'],
    ['0x', 0, 1351, 1, 1, '0'],
    ['0B', 0, 1351, 1, 1, '0'],
    ['0o', 0, 1351, 1, 1, '0'],
    ['1e2n', Scientific, 1352, 0, 4],
    ['1.e2n', Scientific, 1353, 0, 5],
    ['1.0n', 0, 1353, 0, 4],
    ['1nn', 0, 1353, 0, 3, '1nn', bigint],
    ['1.2nfoo', 0, 1351, 3, 4, '1.2'],
    ['00.1', Octal, 1121, 0, 2, '00'],
    ['01n', Octal, 1121, 0, 2, '01'],
    ['07_7', Octal, 1121, 0, 2, '07'],
    ['08', ContainsLeadingZero, 1489, 0, 2],
    ['09_1', ContainsLeadingZero, 1489, 0, 2, '09'],
    ['08.1', ContainsLeadingZero, 1489, 0, 4],
    ['08e+', ContainsLeadingZero | Scientific, 1124, 4, 0],
    ['08.3_', ContainsLeadingZero | invalid, 6188, 4, 1],
  ]) {
    const file = parse(name, prefix + text)
    const token = scanNumber(file, base)
    assert.deepEqual([token.kind, token.raw, token.flags, token.start, token.stop],
      [kind, raw, flags, base, base + raw.length], text)
    assert.deepEqual(token.errors[0], [code, base + start, length], text)
    const first = file.parseDiagnostics[0]
    assert.equal(first?.code, code, text)
    assert.deepEqual(sourceView(file).diagnostic(first),
      [base + start, base + start + length], text)
  }

  for (const [text, digits, start, code] of [
    ['-077', 1, 0, 1121], ['- 077', 2, 1, 1121],
    ['-/*🍐*/07', 9, 8, 1121], ['-/*🍐*/08', 9, 9, 1489],
  ]) {
    const file = parse(name, text)
    const end = Buffer.byteLength(text)
    assert.deepEqual(scanNumber(file, 0, true).errors, [[code, start, end - start]], text)
    assert.deepEqual(scanNumber(file, digits).errors, [[code, digits, end - digits]], text)
    assert.deepEqual(sourceView(file).diagnostic(file.parseDiagnostics[0]), [start, end], text)
  }
}
