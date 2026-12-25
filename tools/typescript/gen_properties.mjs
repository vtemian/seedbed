import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { writeFileSync } from 'node:fs'

const { names, binary, strings, categories, scripts } = JSON.parse(execFileSync('env', [
  '-u', 'GIT_DIR', '-u', 'GIT_INDEX_FILE', '-u', 'GIT_WORK_TREE',
  'lake', 'env', 'lean', '--run', '../tools/typescript/RegexProperties.lean',
], { cwd: new URL('../../lean/', import.meta.url), encoding: 'utf8' }))

const alphabet = '0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ_abcdefghijklmnopqrstuvwxyz'
const width = 21
const chunk = 64

function digits(text) {
  let value = 0n
  for (const c of text) {
    assert.ok(alphabet.includes(c), text)
    value = value * 64n + BigInt(alphabet.indexOf(c) + 1)
  }
  return value.toString().replace(/\B(?=(\d{3})+$)/g, '_')
}

function table(label, words) {
  assert.ok(words.length <= chunk, label)
  const rows = words.map(word => {
    assert.ok(word.length > 0 && word.length <= 2 * width, word)
    return `Word { head: ${digits(word.slice(0, width))}, tail: ${digits(word.slice(width))} },`
  })
  return [`pub(super) const ${label}: [Word; ${words.length}] = [`, ...rows, '];', '']
}

function split(label, words) {
  const lines = []
  const labels = []
  for (let i = 0; i < words.length; i += chunk) {
    labels.push(`${label}_${i / chunk}`)
    lines.push(...table(labels.at(-1), words.slice(i, i + chunk)))
  }
  const tests = labels.map(l => `listed(&${l}, word)`).join(' || ')
  lines.push(`pub(super) fn ${label.toLowerCase()}(word: Word) -> bool {`, tests, '}', '')
  return lines
}

const category = names.filter(([, value]) => value === 'General_Category').map(([key]) => key)
const script = names.filter(([, value]) => value !== 'General_Category').map(([key]) => key)
const lines = [
  'use super::property::listed;',
  '',
  '#[derive(Clone, Copy)]',
  'pub(super) struct Word {',
  'pub(super) head: u128,',
  'pub(super) tail: u128,',
  '}',
  '',
  ...table('CATEGORY_NAMES', category),
  ...table('SCRIPT_NAMES', script),
  ...table('STRINGS', strings),
  ...split('CATEGORY', categories),
  ...split('BINARY', binary),
  ...split('SCRIPT', scripts),
]

const target = new URL('../../crates/seedbed_typescript/src/check/regex/property_data.rs', import.meta.url)
writeFileSync(target, execFileSync('rustfmt', ['--edition', '2024', '--emit', 'stdout'], {
  input: lines.join('\n'),
}))
