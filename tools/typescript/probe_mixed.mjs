import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { parse, ts } from './oracle.mjs'
import { parseBytes, sourceView } from './source.mjs'

const root = new URL('../../crates/seedbed_typescript/resources/differences/identifier/', import.meta.url)
export const mixedIdentifiers = [
  ['identifier_name__1.ts', '\\u0061b\\u{63}', 'abc', 'ac', ts.SyntaxKind.Identifier, []],
  ['identifier_name__2.tsx', '\\u0069z\\u{66}', 'izf', 'if', ts.SyntaxKind.IfKeyword,
    [[1260, 0, 13], [1005, 13, 14]]],
]

for (const [name, raw, expected, actual, kind, diagnostics] of mixedIdentifiers) {
  const file = parseBytes(name, readFileSync(new URL(name, root)))
  const view = sourceView(file)
  assert.equal(file.text, raw + ';\n')
  const scanner = ts.createScanner(ts.ScriptTarget.ESNext, false, file.languageVariant, file.text)
  scanner.setScriptKind(file.scriptKind)
  assert.equal(scanner.scan(), kind)
  assert.equal(scanner.getTokenText(), raw)
  assert.equal(scanner.getTokenValue(), actual)
  assert.equal(scanner.getTokenFlags(), ts.TokenFlags.UnicodeEscape | ts.TokenFlags.ExtendedUnicodeEscape)
  assert.deepEqual(file.parseDiagnostics.map(d => [d.code, ...view.diagnostic(d)]), diagnostics)
  if (!diagnostics.length) assert.equal(file.statements[0].expression.text, actual)
  const literal = parse(name, '"' + raw + '";')
  assert.deepEqual(literal.parseDiagnostics, [])
  assert.equal(literal.statements[0].expression.text, expected)
}

if (import.meta.main) console.log('TypeScript mixed escape probes passed')
