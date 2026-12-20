import assert from 'node:assert/strict'
import { diagnostics, parse, ts } from './oracle.mjs'
import { sourceView } from './source.mjs'
import { scanTemplate } from './template.mjs'

const k = ts.SyntaxKind
const f = ts.TokenFlags
const invalid = f.ContainsInvalidEscape
const prefix = '/*🍐*/'
const start = Buffer.byteLength(prefix)

for (const name of ['escapes.ts', 'escapes.tsx']) {
  function check(body, value, flags, issue, permissive = issue ? body : value) {
    const raw = '`' + body + '`'
    const file = parse(name, prefix + raw + ';')
    const view = sourceView(file)
    const errors = issue ? [[issue[0], start + 1 + issue[1], start + 1 + issue[2]]] : []
    assert.deepEqual(file.parseDiagnostics.map(d => [d.code, ...view.diagnostic(d)]), errors, raw)
    const literal = file.statements[0].expression
    assert.deepEqual([literal.rawText, literal.text, literal.templateFlags], [body, value, flags], raw)
    for (const tagged of [true, false]) {
      const t = scanTemplate(file, start, tagged)
      assert.deepEqual([t.kind, t.start, t.stop, t.raw],
        [k.NoSubstitutionTemplateLiteral, start, start + Buffer.byteLength(raw), raw], raw)
      assert.deepEqual([t.value, t.flags, t.errors],
        [tagged ? permissive : value, flags, tagged ? [] : errors], raw)
    }
  }

  check('\\0\\n\\q\\🍐', '\0\nq🍐', 0)
  check('\\x00\\xFF', '\0ÿ', f.HexEscape)
  check('\\uD800a\\uDFFF', '\uD800a\uDFFF', f.UnicodeEscape)
  check('\\u{D800}a\\u{DFFF}', '\uD800a\uDFFF', f.ExtendedUnicodeEscape)
  check('\\u{000000000001F350}\\u{10FFFF}', '🍐\u{10FFFF}', f.ExtendedUnicodeEscape)
  check('\\00', '\0', invalid, [1487, 0, 3])
  check('\\08', '\x008', invalid, [1487, 0, 2])
  check('\\3777', 'ÿ7', invalid, [1487, 0, 4])
  check('\\777', '?7', invalid, [1487, 0, 3])
  check('🍐\\8', '🍐8', invalid, [1488, 4, 6])
  check('\\9', '9', invalid, [1488, 0, 2])
  check('\\x', '\\x', invalid, [1125, 2, 2])
  check('\\x1G', '\\x1G', invalid, [1125, 3, 3])
  check('\\x\\u0042', '\\xB', invalid | f.UnicodeEscape, [1125, 2, 2], '\\xB')
  check('\\uABC', '\\uABC', invalid, [1125, 5, 5])
  check('\\u{}', '\\u{}', invalid, [1125, 3, 3])
  check('\\u{1z}', '\\u{1z}', invalid, [1199, 4, 4])
  check('\\u{110000}', '\\u{110000}', invalid, [1198, 3, 9])
  check('\\x41\\8\\u0042\\u{43}', 'A8BC', f.TemplateLiteralLikeFlags, [1488, 4, 6], 'A\\8BC')

  for (const [head, after, code] of [
    ['declare const tag: any; tag`', '', 0],
    ['type T = `', '', 0],
    ['`', '', 1488],
    ['`', '${0}', 1488],
    ['`${0}', '${0}', 1488],
    ['`${0}', '', 1488],
    ['type T = `', '${number}', 1488],
    ['type T = `${number}', '', 1488],
    ['declare const tag: any; tag`${0}', '', 0],
  ]) {
    const text = head + '\\8' + after + '`;'
    const file = parse(name, text)
    const stmt = file.statements.at(-1)
    const node = stmt.expression ?? stmt.type
    const template = node.template ?? node.literal ?? node
    const literal = head.endsWith('}') ? template.templateSpans[0].literal : template.head ?? template
    assert.deepEqual([literal.rawText, literal.text, literal.templateFlags],
      ['\\8', code ? '8' : '\\8', invalid], text)
    const { syntactic, later } = diagnostics(file)
    for (const ds of [file.parseDiagnostics, syntactic]) {
      assert.deepEqual(ds.map(d => [d.code, d.start, d.length]), code ? [[code, head.length, 2]] : [], text)
    }
    assert.deepEqual(later, [], text)
  }

  for (const [text, code, flags, value] of [
    ['`a', 1160, 0, 'a'],
    ['`a\\', 1126, 0, 'a'],
    ['tag`a\\', 1126, 0, 'a'],
    ['`\\x', 1160, invalid, '\\x'],
    ['`\\u{12', 1160, invalid, '\\u{12'],
    ['`\\8', 1160, invalid, '8'],
    ['`${0}\\x', 1125, invalid, '\\x'],
    ['`${0}\\u{', 1125, invalid, '\\u{'],
    ['`${0}\\u{12', 1126, invalid, '\\u{12'],
    ['tag`${0}\\u{12', 1160, invalid, '\\u{12'],
  ]) {
    const file = parse(name, text)
    const first = file.parseDiagnostics[0]
    assert.deepEqual([first.code, first.start, first.length], [code, text.length, 0], text)
    const expr = file.statements[0].expression
    const template = expr.template ?? expr
    const literal = template.templateSpans?.[0].literal ?? template
    assert.deepEqual([literal.end, literal.isUnterminated, literal.templateFlags, literal.text],
      [text.length, true, flags, value], text)
    const t = scanTemplate(file, literal.getStart(file), ts.isTaggedTemplateExpression(expr))
    assert.deepEqual([t.stop, t.flags, t.value], [text.length, flags | f.Unterminated, value], text)
    assert.deepEqual(t.errors[0], [code, text.length, text.length], text)
  }
}

if (import.meta.main) console.log('TypeScript template escape probes passed')
