import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { parse, ts } from './oracle.mjs'

const spellings = new Set([
  '0', '0.0', '1.', '.125', '.1_2', '1.e3', '1_2.3_4E+0_2', '1000.0000e-3',
  '0Xf_F', '0o7_7', '0B10_10', '0x20000000000001', '0x20000000000003',
  '0.100000000000000005', '1.00000000000000011102230246251565404236316680908203125',
  '1.00000000000000033306690738754696212708950042724609375', '1000000000000000128',
  '2.4703282292062327e-324', '2.4703282292062328e-324', '4.9406564584124654e-324',
  '2.225073858507201e-308', '2.2250738585072014e-308',
  '1.7976931348623157e308', '1.7976931348623158e308', '1.7976931348623159e308',
  '0.0000009999999999999999', '0.000001', '999999999999999900000', '1000000000000000000000',
  '1e+' + '9'.repeat(48), '1e-' + '9'.repeat(48), '0e' + '9'.repeat(48),
  '1.00000000000000011102230246251565404236316680908203125' + '0'.repeat(1101) + '1',
  '1e-' + '0'.repeat(48) + '6', '1' + '0'.repeat(320) + 'e-320',
])
for (const exponent of [-325, -324, -323, -308, -7, -6, -5, 0, 15, 16, 20, 21, 22, 308, 309]) {
  for (const digits of ['1', '5', '9.999999999999999']) spellings.add(digits + 'e' + exponent)
}
for (const bits of [32, 52, 53, 54, 63, 64, 100, 256, 1023, 1024]) {
  for (const delta of [-1n, 0n, 1n, 3n]) {
    const n = (1n << BigInt(bits)) + delta
    for (const [prefix, base] of [['', 10], ['0x', 16], ['0b', 2], ['0O', 8]]) {
      spellings.add(prefix + n.toString(base))
    }
  }
}

const cases = [...spellings]
const input = cases.join('\n') + '\n'
const lines = execFileSync('env', [
  '-u', 'GIT_DIR', '-u', 'GIT_INDEX_FILE', '-u', 'GIT_WORK_TREE',
  'lake', 'env', 'lean', '--run', '../tools/typescript/NumberKeys.lean',
], { cwd: new URL('../../lean/', import.meta.url), input, encoding: 'utf8' }).split(/\r?\n/)
assert.equal(lines.pop(), '')
assert.equal(lines.length, cases.length)
for (const [i, raw] of cases.entries()) {
  const scanner = ts.createScanner(ts.ScriptTarget.ESNext, true, ts.LanguageVariant.Standard, raw)
  scanner.setOnError(({ code }) => assert.fail(raw + ' TS' + code))
  assert.equal(scanner.scan(), ts.SyntaxKind.NumericLiteral, raw)
  assert.equal(scanner.getTokenEnd(), raw.length, raw)
  assert.equal(lines[i], scanner.getTokenValue(), raw)
  assert.equal(scanner.scan(), ts.SyntaxKind.EndOfFileToken, raw)
  const file = parse('key.ts', '({' + raw + ':0})')
  assert.deepEqual(file.parseDiagnostics, [], raw)
  const { name } = file.statements[0].expression.expression.properties[0]
  assert.ok(ts.isNumericLiteral(name), raw)
  assert.equal(name.getText(file), raw)
  assert.equal(name.text, lines[i], raw)
}
console.log('Matched ' + cases.length + ' numeric property keys against TypeScript')
