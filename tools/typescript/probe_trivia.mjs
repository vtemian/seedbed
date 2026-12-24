import assert from 'node:assert/strict'
import { parse, ts } from './oracle.mjs'
import { scannerGoals, scannerOracle } from './scanner.mjs'
import { parseBytes, sourceView } from './source.mjs'

const k = ts.SyntaxKind

function probe(name, text, expected = []) {
  const file = parse(name, text)
  const view = sourceView(file)
  assert.deepEqual(file.parseDiagnostics.map(d => [d.code, ...view.diagnostic(d)]), expected, name)
  return file
}

function raw(file) {
  const s = ts.createScanner(ts.ScriptTarget.ESNext, false, file.languageVariant, file.text)
  s.setScriptKind(file.scriptKind)
  return s
}

for (const name of ['trivia.ts', 'trivia.tsx']) {
  for (const [prefix, pos, first] of [
    ['', 0], ['π', 2, 'identifier\t0\t2\t0\t'], ['#x', 2, 'privateIdentifier\t0\t2\t0\t'],
    ['\\u0061', 6, 'identifier\t0\t6\t0\t\t1\t0'], ['x;/*🍐*/\n', 2],
  ]) {
    const file = parse(name, prefix + '\uFFFDx')
    const view = sourceView(file)
    const diagnostic = file.parseDiagnostics[0]
    assert.deepEqual([diagnostic.code, ...view.diagnostic(diagnostic)], [1490, 0, 0])
    const s = raw(file)
    s.setTextPos(prefix.length)
    assert.equal(s.scan(), k.NonTextFileMarkerTrivia)
    assert.equal(s.getTokenText(), '\uFFFDx')
    assert.equal(s.scan(), k.EndOfFileToken)
    const scan = scannerOracle(file, view)
    if (first) assert.equal(scan(0, 'normal'), first)
    for (const goal of scannerGoals) {
      if (goal !== 'jsxChild') assert.equal(scan(pos, goal), 'error\tnonTextFile\t0', goal)
    }
  }
  for (const text of ['#\uFFFD', '\\uFFFD', '\\u{FFFD}', '#\\uFFFD']) {
    const source = parse(name, text)
    assert.equal(scannerOracle(source, sourceView(source))(0, 'normal'), 'error\tunexpectedByte\t0')
  }
  for (const [text, goal, row] of [
    ['/*\uFFFD*/x', 'normal', 'identifier\t7\t8\t0\tblockComment@0:7:0'],
    ['//\uFFFD\nx', 'normal', 'identifier\t6\t7\t1\tlineComment@0:5,lineTerminator@5:6'],
    ['"\uFFFD"', 'normal', 'stringLiteral\t0\t5\t0\t'],
    ['/\uFFFD/g', 'regex', 'regex\t0\t6\t0\t'],
    ['`\uFFFD`', 'templateStart', 'noSubstitutionTemplateLiteral\t0\t5\t0\t'],
  ]) {
    const source = probe(name, text)
    assert.equal(scannerOracle(source, sourceView(source))(0, goal), row)
  }
  assert.throws(() => parseBytes(name, Uint8Array.of(0xEF, 0xBF)), TypeError)

  for (const [text, row] of [
    ['#!', 'eof\t2\t2\t0\thashbang@0:2'],
    ['#!\0\u0085body', 'eof\t9\t9\t0\thashbang@0:9'],
    ['#!\0\u0085body\r\nx;', 'identifier\t11\t12\t1\thashbang@0:9,lineTerminator@9:11'],
    ['#!/🍐\u2028x;', 'identifier\t10\t11\t1\thashbang@0:7,lineTerminator@7:10'],
    ['\uFEFF\uFEFF\u0085x;', 'identifier\t8\t9\t0\tspace@0:8'],
  ]) {
    const source = probe(name, text)
    assert.equal(scannerOracle(source, sourceView(source))(0, 'normal'), row)
  }
  for (const [text, pos, offset] of [
    ['\uFEFF#!x', 0, 3], ['#!foo\n#!bar', 0, 6],
    ['/*🍐*/#!x', 8, 8], ['/*🍐*/\uFEFF\uFEFF#!x', 8, 14],
  ]) {
    const source = probe(name, text, [[18026, offset, offset + 2]])
    assert.equal(scannerOracle(source, sourceView(source))(pos, 'normal'),
      `error\tmisplacedHashbang\t${offset}`)
  }

  probe(name, '/*🍐*/\0x;', [[1127, 8, 9]])
  const file = probe(name, '/*🍐\0*/"a\0b";//\0')
  assert.equal(file.statements[0].expression.text, 'a\0b')
  const scanner = raw(file)
  for (const [kind, spelling] of [
    [k.MultiLineCommentTrivia, '/*🍐\0*/'], [k.StringLiteral, '"a\0b"'],
    [k.SemicolonToken, ';'], [k.SingleLineCommentTrivia, '//\0'], [k.EndOfFileToken, ''],
  ]) {
    assert.equal(scanner.scan(), kind)
    assert.equal(scanner.getTokenText(), spelling)
  }

  const open = name.endsWith('.tsx') ? [1109, 0, 1] : [1110, 2, 4]
  for (const [text, error, kinds] of [
    ['<!--x', open, [k.LessThanToken, k.ExclamationToken, k.MinusMinusToken]],
    ['-->x', [1109, 2, 3], [k.MinusMinusToken, k.GreaterThanToken]],
  ]) {
    const s = raw(probe(name, text, [error]))
    assert.deepEqual(kinds.map(() => s.scan()), kinds)
    assert.equal(s.scan(), k.Identifier)
  }
  const valid = probe(name, 'x<!--y; x-->y;')
  assert.deepEqual(valid.statements.map(s => s.expression.operatorToken.kind),
    [k.LessThanToken, k.GreaterThanToken])
}

const element = probe('trivia.tsx', '<A p="\uFFFD">\uFFFD</A>')
const scan = scannerOracle(element, sourceView(element))
assert.equal(scan(5, 'jsxAttribute'), 'stringLiteral\t5\t10\t0\t')
assert.equal(scan(11, 'jsxChild'), 'jsxText\t11\t14\t0\t')
assert.equal(scan(11, 'normal'), 'error\tnonTextFile\t0')

for (const [text, allSpaces] of [
  [' \uFEFF\u0085\t', false], [' \uFEFF\u0085\r\n\t', true],
  [' \uFEFF\u0085\0\r\n//x\n/*y*/\n#!z', false],
]) {
  const file = probe('trivia.tsx', `<a>${text}</a>;`)
  const children = file.statements[0].expression.children
  assert.equal(children.length, 1)
  const [child] = children
  assert.equal(child.kind, k.JsxText)
  assert.equal(child.containsOnlyTriviaWhiteSpaces, allSpaces)
  assert.equal(child.text, text)
  assert.equal(sourceView(file).raw(child), text)
  const s = raw(file)
  s.setTextPos(child.pos)
  assert.equal(s.scanJsxToken(), allSpaces ? k.JsxTextAllWhiteSpaces : k.JsxText)
  assert.equal(s.getTokenText(), text)
}

if (import.meta.main) console.log('TypeScript trivia probes passed')
