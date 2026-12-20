import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { writeFileSync } from 'node:fs'
import { punctuationData } from './compare_punctuation.mjs'

function byte(char) {
  assert.ok(char.length === 1 && char.charCodeAt(0) > 0 && char.charCodeAt(0) < 128)
  return `b'${char.replace(/['\\]/g, '\\$&')}'`
}

const ordinary = punctuationData().spellings.filter(p => p.ordinary)
const groups = Map.groupBy(ordinary, p => p.text[0])
const lines = [
  'use crate::token::TokenKind;',
  '',
  'pub(super) type Entry = (TokenKind, u8, u8, u8);',
  '',
  "pub(super) fn tails(first: u8) -> &'static [Entry] {",
  '    match first {',
]
for (const first of groups.keys()) {
  lines.push(`        ${byte(first)} => &TAILS_${first.charCodeAt(0)},`)
}
lines.push('        _ => &EMPTY,', '    }', '}', '', 'const EMPTY: [Entry; 0] = [];')
for (const [first, entries] of groups) {
  assert.ok(entries.length <= 6, first)
  lines.push(`const TAILS_${first.charCodeAt(0)}: [Entry; ${entries.length}] = [`)
  for (const { kind, text } of entries) {
    const variant = kind[0].toUpperCase() + kind.slice(1)
    const tail = Array.from(text.slice(1), byte)
    while (tail.length < 3) tail.push('0')
    lines.push(`    (TokenKind::${variant}, ${tail.join(', ')}),`)
  }
  lines.push('];')
}

const target = new URL('../../crates/seedbed_typescript/src/scanner/punctuators.rs', import.meta.url)
const source = execFileSync('rustfmt', ['--edition', '2024', '--emit', 'stdout'], {
  input: lines.join('\n'),
})
writeFileSync(target, source)
