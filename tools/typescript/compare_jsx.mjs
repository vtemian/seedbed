import assert from 'node:assert/strict'
import { compareProbeRows } from './compare_scan.mjs'
import { parse, ts } from './oracle.mjs'
import { scannerDiagnostics } from './scanner.mjs'
import { sourceView } from './source.mjs'

const k = ts.SyntaxKind
const delimiters = new Map([
  [k.LessThanToken, 'less'], [k.LessThanSlashToken, 'lessSlash'], [k.OpenBraceToken, 'leftBrace'],
])
const rows = []
const errors = new Set()

function scan(name, text, pos) {
  const file = parse(name, text)
  const { offset, utf16 } = sourceView(file)
  const start = utf16(pos)
  function read(attribute) {
    const s = ts.createScanner(ts.ScriptTarget.ESNext, true, file.languageVariant, text)
    s.setScriptKind(file.scriptKind)
    s.setTextPos(start)
    let error
    s.setOnError(({ code }) => {
      assert.ok(scannerDiagnostics[code], 'Unexpected TS' + code)
      errors.add(code)
      error ??= scannerDiagnostics[code] + ':' + offset(s.getTextPos())
    })
    const kind = attribute ? s.scanJsxAttributeValue() : s.scanJsxToken()
    assert.equal(s.getTokenStart(), start, text)
    const raw = text.slice(start, s.getTokenEnd())
    assert.equal(s.getTokenText(), raw, text)
    if (!error && attribute) {
      assert.equal(kind, k.StringLiteral, text)
      assert.equal(s.getTokenValue(), raw.slice(1, -1), text)
    } else if (kind === k.JsxText || kind === k.JsxTextAllWhiteSpaces) {
      assert.equal(s.getTokenValue(), raw, text)
    }
    return { kind, stop: offset(s.getTokenEnd()), error }
  }
  const { kind, stop, error } = read(false)
  let delimiter = 'none'
  let body = 'none'
  let attribute = 'none'
  if (error) {
    body = error
  } else if (delimiters.has(kind)) {
    delimiter = delimiters.get(kind) + ':' + stop
  } else if (kind !== k.EndOfFileToken) {
    assert.ok(kind === k.JsxText || kind === k.JsxTextAllWhiteSpaces, text)
    body = [pos, stop, Number(kind === k.JsxTextAllWhiteSpaces)].join(':')
  }
  if (text[start] === '"' || text[start] === "'") {
    const token = read(true)
    attribute = token.error ?? pos + ':' + token.stop
  }
  return [delimiter, attribute, body]
}

function add(bytes, pos, fields, source = bytes) {
  const input = [pos, ...bytes].join(' ')
  const label = 'JSX at byte ' + pos + ' in ' + JSON.stringify(source)
  rows.push({ label, input, expected: fields.join('\t') })
}

function probe(prefix, raw) {
  const text = prefix + raw
  const pos = Buffer.byteLength(prefix)
  const expected = scan('probe.ts', text, pos)
  assert.deepEqual(scan('probe.tsx', text, pos), expected, text)
  add(Buffer.from(text), pos, expected, text)
}

const lines = ['\n', '\r', '\r\n', '\u2028', '\u2029']
const tag = '/*🍐*/<A>'
const characters = [
  ...Array.from({ length: 128 }, (_, n) => String.fromCharCode(n)),
  '\u0085', '\u00A0', '\u1680', '\u180E', '\u202F', '\u205F', '\u3000', '\uFEFF',
  ...Array.from({ length: 13 }, (_, n) => String.fromCharCode(0x2000 + n)),
  'π', '🍐', ...lines.slice(2),
]
for (const prefix of ['', tag]) {
  for (const raw of [
    '', '<', '</', '</*', '<//', '<<', '< /', '{', '{/*x*/}', ' // </A>', '/*x*/{x}',
    ' //🍐\r\n/*x*/ &gt; &#125; &unknown; \\<', '🍐>π}', 'π}🍐>', '\\}', '&gt;&rbrace;',
    ' ', ' \t\uFEFF\u0085 ', " 'a'", '/*x*/"b"', '"🍐\\', "'π\n", '"x\\"y"', "'x\\'y'",
  ]) probe(prefix, raw)
  for (const line of lines) {
    for (const body of ['x', 'π', '🍐', ' \u200B\u0085', '\uFEFF']) {
      probe(prefix, body + line + ' </A>')
      probe(prefix, line + body + '{')
    }
  }
}
for (const line of [...lines, '\u0085', '\uFEFF', '\v']) {
  for (const marker of ['<<<<<<< branch', '<<<<<<<', '<<<<<<<\t', '||||||| common', '=======', '>>>>>>> b']) {
    probe(tag, '🍐' + line + marker)
    probe(tag + '🍐' + line, marker)
  }
}
for (const ch of characters) {
  probe(tag, ch + '\n</A>')
  for (const q of ['"', "'"]) probe('/*🍐*/<A p=', q + ch + q + '/>')
}
for (const q of ['"', "'"]) {
  for (const body of ['', '🍐\r\n\\u{41}\\8', '&amp;&#123;', '<>{}/*a*/ //b', '\\']) {
    probe('', q + body + q)
    probe(tag, q + body)
  }
}
for (const code of [1002, 1185, 1381, 1382]) assert.ok(errors.has(code), 'Missing TS' + code)

const count = rows.length
add([], 1, ['none', 'none', 'invalidPosition:1'])
add([0xC2, 0x85], 1, ['none', 'none', 'invalidUtf8:1'])
add([0x80, 32, 13], 1, ['none', 'none', '1:3:1'])
for (const bad of [[0x80], [0xC2], [0xC0, 0x80], [0xED, 0xA0, 0x80], [0xF4, 0x90, 0x80, 0x80]]) {
  add([32, ...bad], 0, ['none', 'none', 'invalidUtf8:1'])
  add([60, 47, ...bad], 0, ['lessSlash:2', 'none', 'none'])
  add([62, ...bad], 0, ['none', 'none', 'unexpectedJsxGreater:0'])
  for (const q of [34, 39]) {
    add([q, ...bad, q], 0, ['none', '0:' + (bad.length + 2), 'invalidUtf8:1'])
    add([q, ...bad], 0, ['none', 'unterminatedString:' + (bad.length + 1), 'invalidUtf8:1'])
  }
}

compareProbeRows('jsx', rows)
console.log('Compared ' + count + ' Lean and Rust JSX requests with TS and TSX, plus ' +
  (rows.length - count) + ' byte and offset cases')
