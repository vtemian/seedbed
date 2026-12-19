import { readFileSync, writeFileSync } from 'node:fs'
import ts from 'typescript'

if (ts.version !== '5.9.3') throw Error('Expected TypeScript 5.9.3')

function save(name, lines) {
  const path = `src/${name}.rt`
  const text = ['#![dialect(Rust)]', '', ...lines].join('\n') + '\n'
  if (!process.argv.includes('--check')) writeFileSync(path, text)
  else if (text !== readFileSync(path, 'utf8')) throw Error(`Stale ${path}`)
}

const names = []
for (const [label, value] of Object.entries(ts.SyntaxKind)) {
  if (typeof value !== 'number' || names[value] || value > ts.SyntaxKind.JSDocNamepathType) continue
  names[value] = label.replace(/Token$/, '').replace(/Keyword$/, 'Kw')
    .replace(/([a-z])([A-Z])/g, '$1_$2').toUpperCase()
}
const kinds = names.map((name, i) => `pub const ${name}: usize = ${i};`)
kinds.push('', 'pub(crate) fn keyword(word: &[u8]) -> usize {', '    match word {')
for (let i = ts.SyntaxKind.FirstKeyword; i <= ts.SyntaxKind.LastKeyword; i++) {
  kinds.push(`        b"${ts.tokenToString(i)}" => ${names[i]},`)
}
kinds.push('        _ => IDENTIFIER,', '    }', '}')
save('kind', kinds)

const operators = new Map()
for (let i = ts.SyntaxKind.FirstPunctuation; i <= ts.SyntaxKind.LastPunctuation; i++) {
  const text = ts.tokenToString(i)
  if (text.startsWith('>') && text.length > 1 || text === '</') continue
  if (!operators.has(text[0])) operators.set(text[0], [])
  operators.get(text[0]).push([text, names[i]])
}
const dispatch = ['use crate::ascii::byte_at;', 'use crate::kind::*;', '',
  'pub(crate) fn punctuation(s: &[u8], i: usize) -> (usize, usize) {', '    match s[i] {']
for (const [first, choices] of operators) {
  for (const [word, kind] of choices.sort(([a], [b]) => b.length - a.length)) {
    const guard = [...word.slice(1)].map((c, i) => `byte_at(s, i + ${i + 1}) == b'${c}'`)
    if (word === '?.') guard.push('!byte_at(s, i + 2).is_ascii_digit()')
    const condition = guard.length ? ' if ' + guard.join(' && ') : ''
    dispatch.push(`        b'${first}'${condition} => (${kind}, ${word.length}),`)
  }
}
dispatch.push('        _ => (UNKNOWN, 1),', '    }', '}')
save('punctuation', dispatch)

function table(name, pattern) {
  const ranges = []
  let start
  for (let i = 128; i <= 0x10ffff; i++) {
    if (pattern.test(String.fromCodePoint(i))) start ??= i
    else if (start !== undefined) {
      ranges.push(`    (${start}, ${i - 1}),`)
      start = undefined
    }
  }
  return [`pub(crate) const ${name}: [(u32, u32); ${ranges.length}] = [`, ...ranges, '];']
}
if (process.versions.unicode !== '18.0') throw Error('Regeneration requires Node with Unicode 18.0')
save('unicode', [...table('START', /\p{ID_Start}/u), '', ...table('PART', /[\p{ID_Continue}\u200C\u200D]/u)])
