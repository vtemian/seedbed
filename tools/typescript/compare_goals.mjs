import assert from 'node:assert/strict'
import { punctuationData } from './compare_punctuation.mjs'
import { compareScan } from './compare_scan.mjs'
import { wordData } from './compare_words.mjs'
import { scannerGoals } from './scanner.mjs'
import { goals, rows } from './token_roles.mjs'

assert.deepEqual(scannerGoals, goals)
const { spellings, collisions } = punctuationData()
const textByKind = new Map(spellings.map(({ kind, text }) => [kind, text]))
const words = wordData()
const samples = [
  ...words.map(({ kind, text }) => [kind, text, 'normal', '-x']),
  ...spellings.filter(p => p.ordinary).map(({ kind, text }) =>
    [kind, text, 'normal', kind === 'question' ? '.1' : '??=']),
  ['identifier', 'π', 'normal', '-x'],
  ['privateIdentifier', '#π', 'normal', '-x'],
  ['numericLiteral', '1.', 'normal', '.x'],
  ['bigIntLiteral', '12n', 'normal', '.x'],
  ['stringLiteral', '"\\u{61}"', 'normal', '"b"'],
  ['regex', '/a/g', 'regex', '/='],
  ['noSubstitutionTemplateLiteral', '`x`', 'templateStart', '`y`'],
  ['templateHead', '`x${', 'templateStart', '{x:1}'],
  ['templateMiddle', '}y${', 'templateContinuation', '{x:1}'],
  ['templateTail', '}z`', 'taggedTemplateContinuation', '`x`'],
  ['jsxText', '🍐&amp;', 'jsxChild', '</*'],
  ['jsxTextAllWhiteSpaces', '\r\n ', 'jsxChild', '{a}'],
  ['jsdocNamepath', 'module:pkg.T', 'jsdocNamepath', ',next'],
  ['eof', '', 'normal'],
]
const prefixes = new Map([['hash', 'unexpectedByte'], ['backtick', 'unterminatedTemplate']])
assert.deepEqual(new Set(spellings.filter(p => !p.ordinary).map(p => p.kind)), new Set(prefixes.keys()))
const expected = new Set(rows.map(([kind]) => kind).filter(kind => !prefixes.has(kind)))
assert.equal(samples.length, expected.size)
assert.deepEqual(new Set(samples.map(([kind]) => kind)), expected)

const trivia = '/*🍐*/\n'
const files = []
function probe(mode, text, pos, goal, target, direct = pos) {
  const requests = goals.map(g => [pos, g, g === goal && direct === pos ? target : undefined])
  if (direct !== pos) requests.push([direct, goal, target])
  files.push({ path: `boundary${files.length}.${mode}`, bytes: Buffer.from(text), requests })
}

for (const mode of ['ts', 'tsx']) {
  for (const [kind, text, canonical, rival] of samples) {
    const goal = kind === 'lessSlash' && mode === 'ts' ? 'jsxChild' : canonical
    const width = Buffer.byteLength(text)
    for (const leading of ['', trivia]) {
      const start = Buffer.byteLength(leading)
      probe(mode, leading + text, 0, goal, `${kind}@${start}:${start + width}`,
        goal === 'jsxChild' ? start : 0)
    }
    if (kind === 'eof') {
      probe(mode, '>>=', 3, goal, 'eof@3:3')
    } else {
      probe(mode, text + rival, 0, goal, `${kind}@0:${width}`)
    }
  }
  for (const { text } of words) {
    probe(mode, text + 'x', 0, 'normal', `identifier@0:${text.length + 1}`)
  }
  for (const [path, rest] of [
    ['module', ' /*🍐*/ }'], ['module', '\n* ,next'], ['module', ' /*x*/'],
    ['module\n* :pkg.T', ',next'], ['module\n**', ' :pkg'], ['module\n*=', '\tfoo'],
    ['module:pkg-', ''], ['module:pkg/**/x', '}'], ['module:pkg-a#Foo`T`🍐)', ','],
    ['module:\r\n\u0085\u00A0\u2028\u2029\uFFFD', ' '],
    ['m\\u006fdule:\\u{61}', '\vnext'], ['m\\u{6f}dule:x\\u0030', '\fnext'],
    ['module:\\u{30', '}'], ['module:x\\u{30}', ','],
  ]) {
    probe(mode, path + rest, 0, 'jsdocNamepath', 'jsdocNamepath@0:' + Buffer.byteLength(path))
  }
  for (const [text, error] of [
    ['module #1', 'unexpectedByte@7'], ['module/*', 'unterminatedComment@8'],
    ['module:\\u{61', 'unexpectedEndOfText@12'], ['module:x\\u{30,', 'unterminatedUnicodeEscape@13'],
  ]) probe(mode, text, 0, 'jsdocNamepath', 'error:' + error)
  for (const [short, long] of collisions) {
    const text = textByKind.get(long)
    const cut = textByKind.get(short).length
    const split = long === 'lessSlash' && mode === 'ts'
    probe(mode, text, 0, 'normal', split ? 'less@0:1' : `${long}@0:${text.length}`)
    probe(mode, text, cut)
  }
  for (const [kind, error] of prefixes) {
    for (const leading of ['', trivia]) {
      const text = leading + textByKind.get(kind)
      const pos = Buffer.byteLength(kind === 'hash' ? leading : text)
      probe(mode, text, 0, 'normal', `error:${error}@${pos}`)
    }
  }
}
compareScan(files)
console.log(`Covered ${samples.length} scanner kinds, ${prefixes.size} reserved spellings and ${goals.length} goals`)
