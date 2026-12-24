import assert from 'node:assert/strict'
import { compareProbeRows } from './compare_scan.mjs'
import { parse, ts } from './oracle.mjs'
import { regexCases } from './regex_cases.mjs'
import { sourceView } from './source.mjs'

const k = ts.SyntaxKind
const prefix = '/*🍐*/'
const base = Buffer.byteLength(prefix)
const rows = []
function add(rule, bytes, origin, pos, answer, text = bytes) {
  const input = [rule, origin, pos, ...bytes].join(' ')
  const label = rule + ' at byte ' + pos + ' in ' + JSON.stringify(text)
  rows.push({ label, input, expected: String(answer) })
}

function extent(name, raw) {
  const file = parse(name, prefix + raw)
  const { offset } = sourceView(file)
  const s = ts.createScanner(ts.ScriptTarget.ESNext, true, file.languageVariant, file.text)
  s.setScriptKind(file.scriptKind)
  s.setTextPos(prefix.length)
  const errors = []
  s.setOnError(({ code }) => errors.push([code, offset(s.getTextPos())]))
  assert.equal(s.scan(), raw.startsWith('/=') ? k.SlashEqualsToken : k.SlashToken, raw)
  assert.equal(s.reScanSlashToken(), k.RegularExpressionLiteral, raw)
  assert.equal(offset(s.getTokenStart()), base)
  if (s.isUnterminated()) {
    assert.deepEqual(errors, [[1161, base]], raw)
    return null
  }
  assert.deepEqual(errors, [], raw)
  const index = s.getTokenText().lastIndexOf('/')
  assert.ok(index > 1, raw)
  return [offset(s.getTokenStart() + index), offset(s.getTokenEnd())]
}

function probe(raw, unit) {
  const text = prefix + raw
  const bytes = Buffer.from(text)
  const hit = extent('regex.ts', raw)
  assert.deepEqual(extent('regex.tsx', raw), hit, raw)
  const missing = 'unterminatedRegex:' + base
  const [close, stop] = hit ?? [missing]
  add('literal', bytes, base, base, hit ? [base, close, stop].join(':') : missing, text)
  add('body', bytes, base, base + 1, close, text)
  if (hit) add('flags', bytes, base, close + 1, stop, text)
  if (unit) add(unit, bytes, base, base + 1, close, text)
}

for (const raw of regexCases()) probe(raw)
assert.equal(rows.filter(row => row.input.startsWith('literal ')).length, 1294)
assert.equal(rows.filter(row => row.input.startsWith('flags ')).length, 971)
for (const ch of [...Array.from({ length: 128 }, (_, n) => String.fromCharCode(n)),
  '\r\n', '\u0085', '\u2028', '\u2029', '𐐀', '🍐']) {
  probe('/\\' + ch + '/g', 'escape')
  probe('/[\\' + ch + ']/g', 'class')
  if (ch !== ']' && ch !== '\\') probe('/[' + ch + ']/g', 'class')
}
probe('/\\', 'escape')
for (const raw of ['/[', '/[/', '/[\\]', '/[]/', '/[[a]/b]/v']) probe(raw, 'class')
const compared = rows.length
for (const raw of ['', ' //', '/*x*/', '//x', 'x/', '0', '🍐']) {
  for (const rule of ['literal', 'escape', 'class']) add(rule, Buffer.from(raw), 0, 0, 'none', raw)
}
for (const rule of ['literal', 'escape', 'class']) add(rule, [], 0, 1, 'none')
for (const rule of ['body', 'flags']) add(rule, [], 0, 1, 'invalidPosition:1')
add('body', [47], 0, 0, 0)
add('flags', [], 0, 0, 0)
add('literal', Buffer.from('α;/a/'), 0, 3, '3:5:6')
for (const [unit, text] of [['class', 'α;/abc[/'], ['escape', 'α;/abc\\']]) {
  for (const rule of ['body', unit]) {
    add(rule, Buffer.from(text), 3, 7, 'unterminatedRegex:3', text)
  }
}
for (const bad of [[0x80], [0xc0, 0x80], [0xc2], [0xed, 0xa0, 0x80], [0xf4, 0x90, 0x80, 0x80]]) {
  for (const [rule, before] of [['body', [97]], ['class', [91, 47]], ['escape', [92]], ['flags', [103]]]) {
    const bytes = [0, 47, ...(rule === 'flags' ? [97, 47] : []), ...before]
    const pos = bytes.length - before.length
    const expected = 'invalidUtf8:' + bytes.length
    bytes.push(...bad, 47)
    add('literal', bytes, 1, 1, expected)
    add(rule, bytes, 1, pos, expected)
  }
}

compareProbeRows('regex', rows)
console.log('Compared ' + compared + ' regex requests with TS and TSX, plus ' +
  (rows.length - compared) + ' byte and offset cases')
