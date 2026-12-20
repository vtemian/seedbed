import assert from 'node:assert/strict'
import { parse, ts } from './oracle.mjs'
import { sourceView } from './source.mjs'

export const lineCases = []

function sequence(prefix, suffix, width) {
  const text = prefix + suffix
  const { offset } = sourceView(parse('line.ts', text))
  const pos = offset(prefix.length)
  const end = ts.isLineBreak(suffix.charCodeAt(0))
    ? offset(prefix.length + ts.computeLineStarts(suffix)[1])
    : null
  assert.equal(pos, Buffer.byteLength(prefix))
  assert.equal(end, width === 0 ? null : pos + width, JSON.stringify(text))
  lineCases.push({ text, pos, end })
}

function trivia(prefix, gap, lineBreak, expected) {
  const text = prefix + gap + 'x'
  for (const [script, variant] of [
    [ts.ScriptKind.TS, ts.LanguageVariant.Standard], [ts.ScriptKind.TSX, ts.LanguageVariant.JSX],
  ]) {
    const errors = []
    const scanner = ts.createScanner(ts.ScriptTarget.ESNext, true, variant, text, d => errors.push(d.code))
    scanner.setScriptKind(script)
    scanner.setTextPos(prefix.length)
    assert.equal(scanner.scan(), expected, JSON.stringify(text))
    assert.equal(scanner.hasPrecedingLineBreak(), lineBreak)
    assert.deepEqual(errors, expected === ts.SyntaxKind.Unknown ? [1127] : [])
    if (expected === ts.SyntaxKind.Identifier) assert.equal(scanner.getTokenStart(), text.length - 1)
    if (expected === ts.SyntaxKind.Unknown) assert.equal(scanner.getTokenStart(), prefix.length)
  }
}

function members(predicate) {
  const found = []
  for (let cp = 0; cp <= 0x10ffff; cp++) if (predicate(cp)) found.push(cp)
  return found
}

const kind = ts.SyntaxKind
const prefix = '/*α🦊*/'
const breaks = [['\n', 1], ['\r', 1], ['\r\n', 2], ['\u2028', 3], ['\u2029', 3]]
const spaces = [9, 11, 12, 32, 0x85, 0xa0, 0x1680, ...Array.from({ length: 12 }, (_, i) => 0x2000 + i),
  0x202f, 0x205f, 0x3000, 0xfeff]
assert.deepEqual(members(ts.isWhiteSpaceSingleLine), spaces)
assert.deepEqual(members(ts.isLineBreak), [10, 13, 0x2028, 0x2029])
for (const start of ['', prefix]) {
  for (const cp of spaces) trivia(start, String.fromCodePoint(cp), false, kind.Identifier)
  for (const [part] of breaks) trivia(start, part, true, kind.Identifier)
  for (const cp of [0, 0x180e, 0x200c, 0x202a, 0x2060]) {
    trivia(start, String.fromCodePoint(cp), false, kind.Unknown)
  }
}

const others = ['\f', '\v', '\u0085', '\uFEFF', '\u200B', '\0', ' ', '\t']
for (const [part, width] of [...breaks, ...others.map(char => [char, 0])]) {
  sequence('', part, width)
  sequence(prefix, part + 'x', width)
  sequence('//x', part + '\u2029', width)
  const lineBreak = width !== 0
  trivia(prefix, `/*${part}*/`, lineBreak, kind.Identifier)
  trivia(prefix, `//${part}`, lineBreak, lineBreak ? kind.Identifier : kind.EndOfFileToken)
  const file = parse('line.ts', `function f(){return/*${part}*/x}`)
  assert.deepEqual(file.parseDiagnostics, [])
  assert.equal(file.statements[0].body.statements.length, lineBreak ? 2 : 1)
}

sequence('', '', 0)
sequence(prefix, '', 0)
sequence('\n', '', 0)
sequence('\r', '\n', 1)
sequence('', '\r\r\n', 1)
sequence('', '\n\r', 1)
sequence('', '\u2028\n', 3)
sequence('', '\v\r\n', 0)
sequence('', '\u202A', 0)
sequence('', 'x\n', 0)

if (import.meta.main) console.log(`TypeScript line probes passed for ${lineCases.length} cases`)
