import { execFileSync } from 'node:child_process'
import { writeFileSync } from 'node:fs'
import { wordData } from './compare_words.mjs'

function variant(name) {
  return name[0].toUpperCase() + name.slice(1)
}

const words = wordData().sort((a, b) => {
  if (a.key === b.key) return 0
  return BigInt(a.key) < BigInt(b.key) ? -1 : 1
})
const lines = [
  'use super::keyword::WordClass;',
  'use crate::token::TokenKind;',
  '',
  `pub(super) const WORDS: [(u64, TokenKind, WordClass); ${words.length}] = [`,
]
for (const { key, kind, category } of words) {
  const literal = key.replace(/\B(?=(\d{3})+$)/g, '_')
  lines.push(`    (${literal}, TokenKind::${variant(kind)}, WordClass::${variant(category)}),`)
}
lines.push('];', '')

const target = new URL('../../crates/seedbed_typescript/src/scanner/words.rs', import.meta.url)
const source = execFileSync('rustfmt', ['--edition', '2024', '--emit', 'stdout'], {
  input: lines.join('\n'),
})
writeFileSync(target, source)
