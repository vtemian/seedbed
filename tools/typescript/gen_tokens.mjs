import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { readFileSync, writeFileSync } from 'node:fs'
import { roles, rows } from './token_roles.mjs'

const tokens = rows.map(([token]) => token)

function variant(token) {
  return token[0].toUpperCase() + token.slice(1)
}

function replace(path, header, body, attribute) {
  const file = new URL('../../crates/seedbed_typescript/' + path, import.meta.url)
  const source = readFileSync(file, 'utf8')
  const lines = source.split('\n')
  const start = lines.indexOf(header)
  assert.ok(start >= 0 && start === lines.lastIndexOf(header), `${path}: expected one ${header}`)
  const end = lines.indexOf('}', start + 1)
  assert.ok(end > start && lines.slice(start + 1, end).every(line => line.startsWith('    ')),
    `${path}: missing end of ${header}`)
  const first = attribute && lines[start - 1] === attribute ? start - 1 : start
  const prefix = attribute && tokens.length > 98 ? [attribute] : []
  lines.splice(first, end - first, ...prefix, header, ...body)
  return { file, source, result: lines.join('\n') }
}

const kinds = replace('src/token.rs', 'pub enum TokenKind {', tokens.map(t => `    ${variant(t)},`))
const names = replace('examples/ts_scan.rs', "fn name(kind: TokenKind) -> &'static str {", [
  '    match kind {',
  ...tokens.map(t => `        TokenKind::${variant(t)} => "${t}",`),
  '    }',
], '#[expect(clippy::too_many_lines, reason = "one arm per token kind")]')

for (const { file, source, result } of [kinds, names]) {
  if (result !== source) writeFileSync(file, result)
}

const source = ['use crate::token::TokenKind;', '']
const predicates = ['ordinary', 'property', 'generic_type']
for (const [index, predicate] of predicates.entries()) {
  const pattern = rows.filter(([, flags]) => flags[index])
    .map(([token]) => 'TokenKind::' + variant(token)).join(' | ')
  source.push(`fn ${predicate}(kind: TokenKind) -> bool {`, `matches!(kind, ${pattern})`, '}', '')
}
source.push(
  '#[derive(Clone, Copy)]',
  'pub enum NameRole {', ...roles.map(role => role + ','), '}',
  '',
  'impl NameRole {',
  '#[must_use]',
  'pub fn accepts(self, kind: TokenKind) -> bool {',
  'match self {',
  ...roles.map((role, i) => `Self::${role} => ${predicates[i]}(kind),`),
  '}', '}', '}', '',
)
const formatted = execFileSync('rustfmt', ['--edition', '2024', '--emit', 'stdout'], {
  input: source.join('\n'),
})
writeFileSync(new URL('../../crates/seedbed_typescript/src/name_role.rs', import.meta.url), formatted)
