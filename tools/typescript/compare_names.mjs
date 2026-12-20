import assert from 'node:assert/strict'
import { compareProbeRows } from './compare_scan.mjs'
import { parse, ts } from './oracle.mjs'
import { mixedIdentifiers } from './probe_mixed.mjs'

const k = ts.SyntaxKind
const f = ts.TokenFlags
const none = 'none'

function nameField(start, stop, flags, value) {
  const fixed = Number(Boolean(flags & f.UnicodeEscape))
  const braced = Number(Boolean(flags & f.ExtendedUnicodeEscape))
  const codes = [...value].map(c => c.codePointAt(0)).join(',')
  return [start, stop, fixed, braced, codes].join(':')
}

function roleBits(word, scriptKind) {
  const name = scriptKind === ts.ScriptKind.TSX ? 'word.tsx' : 'word.ts'
  function statement(text) {
    const file = parse(name, text)
    if (file.parseDiagnostics.length) return undefined
    assert.equal(file.statements.length, 1, text)
    return file.statements[0]
  }
  const matches = node => node?.kind === k.Identifier && node.text === word
  const binding = statement(`const ${word} = x;`)?.declarationList.declarations[0].name
  const property = statement(`obj.${word};`)?.expression.name
  const type = statement(`const x: ${word}<T> = a;`)?.declarationList.declarations[0].type
  const generic = type?.kind === k.TypeReference && matches(type.typeName) &&
    type.typeArguments?.length === 1 && type.typeArguments[0].typeName?.text === 'T'
  return [matches(binding), matches(property), generic].map(Number).join('')
}

function expected(prefix, raw, scriptKind) {
  const text = prefix + raw
  const variant = scriptKind === ts.ScriptKind.TSX ? ts.LanguageVariant.JSX : ts.LanguageVariant.Standard
  const s = ts.createScanner(ts.ScriptTarget.ESNext, false, variant, text)
  s.setScriptKind(scriptKind)
  s.setTextPos(prefix.length)
  const offset = i => Buffer.byteLength(text.slice(0, i))
  let error
  s.setOnError(({ code }) => {
    const kind = { 1126: 'unexpectedEndOfText', 1199: 'unterminatedUnicodeEscape', 1127: 'unexpectedByte' }[code]
    assert.ok(kind, raw)
    error ??= kind + ':' + offset(s.getTextPos())
  })
  const kind = s.scan()
  function field() {
    if (error) return error
    return nameField(offset(s.getTokenStart()), offset(s.getTokenEnd()), s.getTokenFlags(), s.getTokenValue())
  }
  if (kind === k.PrivateIdentifier) return [none, none, field(), none, none]
  const word = kind >= k.FirstKeyword && kind <= k.LastKeyword
  if (kind !== k.Identifier && !word) return [none, none, none, none, none]
  const ordinary = field()
  if (error) return [error, error, none, error, error]
  let keyword = none
  let contextual = none
  if (word) {
    const value = ts.tokenToString(kind)
    assert.equal(s.getTokenValue(), value, raw)
    const token = 'kw' + value[0].toUpperCase() + value.slice(1)
    const roles = roleBits(value, scriptKind)
    if (kind >= k.FirstContextualKeyword) contextual = [token, 'contextual', roles, ordinary].join(':')
    else keyword = [token, kind <= k.LastReservedWord ? 'reserved' : 'futureReserved', roles, ordinary].join(':')
  }
  s.scanJsxIdentifier()
  return [ordinary, field(), none, keyword, contextual]
}

export function compareNames(words) {
  const rows = []
  function add(label, pos, bytes, fields) {
    rows.push({ label, input: [pos, ...bytes].join(' '), expected: fields.join('\t') })
  }
  function probe(raw, prefix = '') {
    const fields = expected(prefix, raw, ts.ScriptKind.TSX)
    assert.deepEqual(expected(prefix, raw, ts.ScriptKind.TS), fields, raw)
    add(JSON.stringify(prefix + raw), Buffer.byteLength(prefix), Buffer.from(prefix + raw), fields)
  }
  for (const { text } of words) {
    const hex = text.charCodeAt(0).toString(16)
    probe(text + ';')
    probe('\\u00' + hex + text.slice(1) + ':', '/*🍐*/')
    probe('\\u{' + hex + '}' + text.slice(1) + '(')
    probe(text + 'X', '/*🍐*/')
    probe(text + '-x:y')
  }
  for (const raw of [
    '', '0', '#', '#1', '#default', '#𐐀', '#\\u0069f', '#\\u{61}', '#\\u0030', '_℘·',
    '$_0', 'a\u0301\u200c\u200d', '\u0301a', '\u200c', '🍐', '𐐀x𐐀', 'a--', 'a-23',
    'x-\\u{61}', 'x\\u002Dy', 'if-𐐀', 'a\\u200D\\u{200C}', '\\u0061\\u{73}',
    '\\u{30', '\\u{61', 'a\\u{30', '𐐀\\u{30x', '#\\u{61', 'if\\u{30', '\\u{110000}',
  ]) probe(raw, '/*🍐*/')
  for (const [file, raw, decoded] of mixedIdentifiers) {
    const field = nameField(0, raw.length, f.UnicodeEscape | f.ExtendedUnicodeEscape, decoded)
    add(file, 0, Buffer.from(raw + ';\n'), [field, field, none, none, none])
  }
  for (const [pos, bytes, error] of [
    [0, [0xc0, 0x80], 'invalidUtf8:0'], [0, [97, 0xc2], 'invalidUtf8:1'],
    [2, [120], 'invalidPosition:2'],
  ]) add(error, pos, bytes, [error, error, none, error, error])
  add('invalid private name', 0, [35, 0xc2], [none, none, 'invalidUtf8:1', none, none])
  compareProbeRows('names', rows)
  console.log('Checked five Lean and Rust name readers on ' + rows.length + ' inputs')
}
