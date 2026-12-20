import assert from 'node:assert/strict'
import { scanNumber } from './number.mjs'
import { parse } from './oracle.mjs'
import { sourceView } from './source.mjs'

for (const name of ['suffix.ts', 'suffix.tsx']) {
  function probe(text, expected) {
    const file = parse(name, '/*🍐*/' + text)
    const first = file.parseDiagnostics[0]
    assert.deepEqual(first && [first.code, sourceView(file).offset(first.start)], expected, text)
    return scanNumber(file, 8)
  }

  for (const [text, raw, expected] of [
    ['1n', '1n'],
    ['1n0', '1n', [1005, 10]],
    ['0b12', '0b1', [1005, 11]],
    ['0o78', '0o7', [1005, 11]],
    ['0x7g', '0x7', [1005, 11]],
    ['0xffnfoo', '0xffn', [1005, 13]],
    ['1\\u006e', '1', [1005, 9]],
    ['1\\u{6e}', '1', [1005, 9]],
    ['1n\\u0061', '1n', [1005, 10]],
    ['0x1name', '0x1n', [1005, 12]],
    ['0x1𐐀', '0x1', [1005, 11]],
    ['1\\u00', '1', [1127, 9]],
    ['1\\u{61', '1', [1126, 14]],
    ['1\\u{61z', '1', [1199, 14]],
  ]) {
    const token = probe(text, expected)
    assert.equal(token.raw, raw, text)
    assert.deepEqual(token.errors, [], text)
  }

  for (const [text, code, start] of [
    ['1nfoo', 1351, 10],
    ['1𐐀\\u{61}', 1351, 9],
    ['1𐐀\\u{61z', 1199, 18],
    ['1a\\u0062c\\u{64}', 1351, 9],
    ['1a\\u{30', 1126, 15],
    ['1a\\u{20', 1351, 9],
    ['1a\\u00', 1351, 9],
    ['1.0n', 1353, 8],
    ['1.0n\\u0061', 1351, 11],
    ['1.0n\\u{61}', 1353, 8],
    ['1.0n\\u{10400}', 1351, 11],
    ['1.0n\\u{61', 1126, 17],
    ['1.0n\\u{61z', 1199, 17],
    ['1.0n\\u00', 1353, 8],
  ]) {
    const token = probe(text, [code, start])
    assert.deepEqual(token.errors[0]?.slice(0, 2), [code, start], text)
  }
}

if (import.meta.main) console.log('TypeScript numeric suffix probes passed')
