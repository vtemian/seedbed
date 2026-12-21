import assert from 'node:assert/strict'
import { compareProbeRows } from './compare_scan.mjs'
import { parse, ts } from './oracle.mjs'
import { scannerDiagnostics } from './scanner.mjs'
import { scanTemplate } from './template.mjs'
import { templateCases, templateEscapes } from './template_cases.mjs'

const k = ts.SyntaxKind
const f = ts.TokenFlags
const kinds = new Map([
  [k.NoSubstitutionTemplateLiteral, 'noSubstitution'], [k.TemplateHead, 'head'],
  [k.TemplateMiddle, 'middle'], [k.TemplateTail, 'tail'],
])
const prefix = '/*🍐*/'
const base = Buffer.byteLength(prefix)
const rows = []
const flags = new Set()
const errors = new Set()

function add(rule, tagged, bytes, pos, expected, text = bytes) {
  const input = [rule, Number(tagged), pos, ...bytes].join(' ')
  const label = [rule, tagged ? 'tagged' : 'untagged', pos, JSON.stringify(text)].join(' ')
  rows.push({ label, input, expected })
}

function diagnostic([code, from], separator) {
  assert.ok(scannerDiagnostics[code], 'Unexpected TS' + code)
  errors.add(code)
  return scannerDiagnostics[code] + separator + from
}

function probe(raw, escape) {
  const text = prefix + raw
  const files = ['template.ts', 'template.tsx'].map(name => parse(name, text))
  const bytes = Buffer.from(text)
  const pos = escape ? base + 1 : base
  const requests = escape ? ['escape'] :
    raw.startsWith('}') ? ['middle', 'tail'] : ['noSubstitution', 'head']
  const scans = [false, true].map(tagged => {
    const [tsScan, tsxScan] = files.map(file => scanTemplate(file, base, tagged))
    assert.deepEqual(tsScan, tsxScan, text)
    assert.equal(tsScan.start, base, text)
    return tsScan
  })
  const [strict, permissive] = scans
  assert.deepEqual([strict.kind, strict.raw, strict.flags],
    [permissive.kind, permissive.raw, permissive.flags], text)
  for (const [i, token] of scans.entries()) {
    const tagged = Boolean(i)
    let expected
    if (token.errors.length) {
      expected = diagnostic(token.errors[0], ':')
    } else {
      const stop = escape ? token.stop - 1 : token.stop
      if (escape) {
        assert.equal(token.kind, k.TemplateTail, text)
        assert.equal(token.stop, bytes.length, text)
      }
      const bit = flag => Number(Boolean(token.flags & flag))
      const invalid = bit(f.ContainsInvalidEscape)
      assert.equal(invalid, Number(strict.errors.length > 0), text)
      assert.equal(token.flags & ~f.TemplateLiteralLikeFlags, 0, text)
      const issue = invalid ? diagnostic(strict.errors[0], '@') : '-'
      const bits = [bit(f.UnicodeEscape), bit(f.ExtendedUnicodeEscape), bit(f.HexEscape)]
      if (!escape) flags.add([kinds.get(token.kind), ...bits, invalid].join(':'))
      const units = Array.from({ length: token.value.length }, (_, j) => token.value.charCodeAt(j))
      expected = [pos, stop, ...bits, issue, units.join(',')].join(':')
    }
    for (const part of requests) {
      const miss = !escape && !token.errors.length && kinds.get(token.kind) !== part
      add(part, tagged, bytes, pos, miss ? 'none' : expected, text)
    }
  }
}

for (const raw of templateCases()) probe(raw, false)
for (const body of templateEscapes()) probe('}' + body + '`', true)
for (let i = 0; i < 1000; i++) {
  const text = prefix + '}\\' + String(i).padStart(3, '0') + '7`'
  const bytes = Buffer.from(text)
  const [tsScan, tsxScan] = ['ts', 'tsx'].map(ext =>
    scanTemplate(parse('template.' + ext, text), base, false))
  assert.deepEqual(tsScan, tsxScan, text)
  const [issue] = tsScan.errors
  const [code, start, stop] = issue
  assert.ok(code === 1487 || code === 1488, text)
  assert.equal(start, base + 1, text)
  const units = bytes.subarray(start, stop).join(',')
  add('escape', false, bytes, start, diagnostic(issue, ':'), text)
  add('escape', true, bytes, start, [start, stop, 0, 0, 0, diagnostic(issue, '@'), units].join(':'), text)
}
for (const kind of kinds.values()) {
  for (let bits = 0; bits < 16; bits++) {
    const key = [kind, bits & 1, (bits >> 1) & 1, (bits >> 2) & 1, bits >> 3].join(':')
    assert.ok(flags.has(key), 'Missing template flags ' + key)
  }
}
for (const code of [1125, 1126, 1160, 1198, 1199, 1487, 1488]) {
  assert.ok(errors.has(code), 'Missing template diagnostic TS' + code)
}
const count = rows.length
for (const part of [...kinds.values(), 'escape']) {
  for (const tagged of [true, false]) {
    const open = part === 'escape' ? 92 : ['middle', 'tail'].includes(part) ? 125 : 96
    if (part === 'escape') {
      add(part, tagged, [92, 117, 123, 52, 49], 0, tagged ?
        '0:5:0:0:0:unexpectedEndOfText@5:92,117,123,52,49' : 'unexpectedEndOfText:5')
    }
    add(part, tagged, [], 1, 'none')
    add(part, tagged, [32, open], 0, 'none')
    for (const other of [92, 96, 125]) {
      if (other !== open) add(part, tagged, [other, 96], 0, 'none')
    }
    add(part, tagged, [open], 0,
      open === 92 ? 'unexpectedEndOfText:1' : 'unterminatedTemplate:1')
    for (const bad of [[0x80], [0xc0, 0x80], [0xc2], [0xed, 0xa0, 0x80], [0xf4, 0x90, 0x80, 0x80]]) {
      add(part, tagged, [open, ...bad, 96], 0, 'invalidUtf8:1')
      if (part === 'escape') continue
      add(part, tagged, [open, 92, ...bad], 0, 'invalidUtf8:2')
      const first = open === 125 && !tagged ? 'nonOctalDecimalEscape:1' : 'invalidUtf8:3'
      add(part, tagged, [open, 92, 56, ...bad], 0, first)
    }
  }
}

compareProbeRows('templates', rows, { leanOnly: true })
console.log('Compared ' + count + ' template requests with TS and TSX, plus ' +
  (rows.length - count) + ' byte and offset cases')
