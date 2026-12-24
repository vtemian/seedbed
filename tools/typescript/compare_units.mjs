import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { resolve } from 'node:path'
import { ts } from './oracle.mjs'

const k = ts.SyntaxKind
const f = ts.TokenFlags
const forms = new Map([[0, 'raw'], [f.UnicodeEscape, 'fixed'], [f.ExtendedUnicodeEscape, 'braced']])

function read(prefix, raw, role, kind) {
  const start = role === 'part' ? 'X' : role === 'escape' ? '"' : ''
  const text = prefix + start + raw + (role === 'escape' ? '"' : '')
  const variant = kind === ts.ScriptKind.TSX ? ts.LanguageVariant.JSX : ts.LanguageVariant.Standard
  const scanner = ts.createScanner(ts.ScriptTarget.ESNext, false, variant, text)
  scanner.setScriptKind(kind)
  scanner.setTextPos(prefix.length)
  const offset = i => Buffer.byteLength(text.slice(0, i)) - start.length
  let error
  scanner.setOnError(({ code }) => {
    error ??= { code, pos: offset(scanner.getTextPos()) }
  })
  const token = scanner.scan()
  if (role === 'escape') {
    assert.equal(token, k.StringLiteral)
    if (error) {
      assert.ok([1125, 1198, 1199].includes(error.code), raw)
      return 'none'
    }
  } else {
    if (error?.code === 1126) return 'unexpectedEndOfText:' + error.pos
    if (error?.code === 1199) return 'unterminatedUnicodeEscape:' + error.pos
    if (token !== k.Identifier || scanner.getTokenText() === start) return 'none'
    assert.equal(error, undefined, raw)
  }
  const value = scanner.getTokenValue().slice(role === 'part' ? 1 : 0)
  assert.equal([...value].length, 1, raw)
  const flags = scanner.getTokenFlags()
  assert.ok(forms.has(flags), raw)
  const next = offset(scanner.getTokenEnd()) - Number(role === 'escape')
  return [value.codePointAt(0), next, forms.get(flags)].join(':')
}

function expected(prefix, raw, kind) {
  const escape = raw.startsWith('\\u') ? read(prefix, raw, 'escape', kind) : 'none'
  return [escape, read(prefix, raw, 'start', kind), read(prefix, raw, 'part', kind)].join('\t')
}

const rows = []
function probe(prefix, raw) {
  const pos = Buffer.byteLength(prefix)
  const label = JSON.stringify(raw) + ' at byte ' + pos
  const row = expected(prefix, raw, ts.ScriptKind.TS)
  assert.equal(expected(prefix, raw, ts.ScriptKind.TSX), row, label)
  rows.push({ label, expected: row, input: [pos, ...Buffer.from(prefix + raw)].join(' ') })
}

const points = [
  ...Array.from({ length: 256 }, (_, i) => i),
  0x301, 0x37a, 0x200b, 0x200c, 0x200d, 0x2028, 0x2118, 0x309b, 0xd7ff, 0xd800,
  0xdfff, 0xe000, 0xfeff, 0xffff, 0x10000, 0x10400, 0x1f350, 0x2ebf0, 0x323af, 0x10ffff,
]
for (const cp of points) {
  const prefix = cp % 2 ? '/*🍐*/' : ''
  const hex = cp.toString(16)
  if (cp < 0xd800 || cp > 0xdfff) probe(prefix, String.fromCodePoint(cp))
  if (cp <= 0xffff) probe(prefix, '\\u' + hex.padStart(4, '0'))
  probe(prefix, '\\u{00' + hex.toUpperCase() + '}')
}
for (const raw of ['', '\\u', '\\u12', '\\u00G0', '\\u{}', '\\u{110000}', '\\u{61', '\\u{61x',
  '\\u{30', '\\u{30 ', '\\u{200D', '\\u{20', '\\u{61_0}', '\\u{' + '0'.repeat(256) + '61}']) {
  for (const prefix of ['', '/*🍐*/']) probe(prefix, raw)
}
for (const [input, error] of [
  ['0 192 128', 'invalidUtf8:0'], ['1 120 226 128', 'invalidUtf8:1'], ['2 120', 'invalidPosition:2'],
]) {
  rows.push({ label: input, expected: ['none', error, error].join('\t'), input })
}

const root = resolve(import.meta.dirname, '../..')
const suffix = process.platform === 'win32' ? '.exe' : ''
const env = { ...process.env }
for (const key of ['GIT_DIR', 'GIT_INDEX_FILE', 'GIT_WORK_TREE']) delete env[key]
const input = rows.map(r => r.input).join('\n') + '\n'
function compare(name, command, args, cwd) {
  const output = execFileSync(command, args, { cwd, env, encoding: 'utf8', input, timeout: 60000 })
  const lines = output.split(/\r?\n/)
  assert.equal(lines.pop(), '', name + ' missing final newline')
  assert.equal(lines.length, rows.length, name + ' result count')
  for (const [i, row] of rows.entries()) assert.equal(lines[i], row.expected, name + ' ' + row.label)
}

compare('Lean', 'lake' + suffix, ['env', 'lean', '--run', '../tools/typescript/ScanProbe.lean', 'unit'],
  resolve(root, 'lean'))
compare('Rust', resolve(root, 'target/debug/examples/ts_scan' + suffix), ['unit'], root)
console.log(rows.length + ' escape, identifier start and continuation probes passed')
