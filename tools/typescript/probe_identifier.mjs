import assert from 'node:assert/strict'
import { diagnostics, parse, ts } from './oracle.mjs'
import { scannerOracle } from './scanner.mjs'
import { sourceView } from './source.mjs'

const k = ts.SyntaxKind
const fixed = ts.TokenFlags.UnicodeEscape
const braced = ts.TokenFlags.ExtendedUnicodeEscape

function scanner(name, text) {
  const file = parse(name, '/*🍐*/' + text)
  const view = sourceView(file)
  const s = ts.createScanner(ts.ScriptTarget.ESNext, true, file.languageVariant, file.text)
  s.setScriptKind(file.scriptKind)
  s.setTextPos(view.utf16(8))
  const errors = []
  s.setOnError(({ code }, length) => {
    const start = s.getTextPos()
    errors.push([code, view.offset(start), view.offset(start + length)])
  })
  return (jsx = false) => {
    let kind = s.scan()
    if (jsx) kind = s.scanJsxIdentifier()
    const span = [view.offset(s.getTokenStart()), view.offset(s.getTokenEnd())]
    return { kind, span, raw: s.getTokenText(), value: s.getTokenValue(),
      flags: s.getTokenFlags(), errors: errors.splice(0) }
  }
}

function keywordRoles(name) {
  let bare = 0
  let applied = 0
  function statement(text) {
    const file = parse(name, text)
    if (file.parseDiagnostics.length) return undefined
    assert.equal(file.statements.length, 1, text)
    return file.statements[0]
  }
  for (let id = k.FirstKeyword; id <= k.LastKeyword; id++) {
    const word = ts.tokenToString(id)
    const ordinary = id > k.LastReservedWord ? k.Identifier : undefined
    function check(node, kind) {
      assert.equal(node?.kind, kind, word)
      if (kind === k.Identifier) assert.equal(node.text, word)
    }
    const binding = statement(`const ${word} = x;`)
    check(binding?.declarationList.declarations[0].name, ordinary)
    const reference = statement(`const x = ${word};`)
    const keywordValue = [k.FalseKeyword, k.NullKeyword, k.TrueKeyword, k.ThisKeyword].includes(id)
    check(reference?.declarationList.declarations[0].initializer, keywordValue ? id : ordinary)
    const arrow = statement(`<${word},>(x) => x;`)
    check(arrow?.expression.typeParameters[0].name, ordinary)
    check(statement(`obj.${word};`).expression.name, k.Identifier)
    if (name.endsWith('.tsx')) {
      const tag = statement(`<${word}/>;`).expression.tagName
      check(tag, id === k.ThisKeyword ? id : k.Identifier)
      check(statement(`<x ${word}={a}/>;`).expression.attributes.properties[0].name, k.Identifier)
    }

    const type = statement(`const x: ${word} = a;`)?.declarationList.declarations[0].type
    const generic = statement(`const x: ${word}<T> = a;`)?.declarationList.declarations[0].type
    const named = type?.kind === k.TypeReference
    if (id === k.FunctionKeyword) assert.ok(named)
    assert.equal(Boolean(generic), named && id !== k.FunctionKeyword, word)
    if (named) {
      check(type.typeName, k.Identifier)
      bare++
    }
    if (generic) {
      assert.equal(generic.kind, k.TypeReference, word)
      check(generic.typeName, k.Identifier)
      assert.equal(generic.typeArguments[0].typeName.text, 'T')
      applied++
    }
  }
  assert.deepEqual([bare, applied], [62, 61])
}

for (const name of ['identifier.ts', 'identifier.tsx']) {
  keywordRoles(name)
  function oracle(text, goal = 'normal') {
    const source = parse(name, '/*🍐*/' + text)
    return scannerOracle(source, sourceView(source))(8, goal)
  }
  assert.equal(oracle('#if-x'), 'privateIdentifier\t8\t11\t0\t')
  assert.equal(oracle('#if-x', 'jsxTag'), 'identifier\t8\t13\t0\t')
  assert.equal(oracle('#1'), 'error\tunexpectedByte\t8')
  assert.equal(oracle('\\u0063lass'), 'kwClass\t8\t18\t0\t\t1\t0')
  assert.equal(oracle('#\\u{78}'), 'privateIdentifier\t8\t15\t0\t\t0\t1')
  assert.equal(oracle('\\u0069\\u{66}'), 'kwIf\t8\t20\t0\t\t1\t1')
  assert.equal(oracle('\na\\u{73}'), 'kwAs\t9\t16\t1\tlineTerminator@8:9\t0\t1')
  for (const [raw, value = raw, flags = 0, kind = k.Identifier] of [
    ['$_0'], ['_℘·'], ['\u037a\u309b'], ['a\u0301\u200c\u200d'], ['𐐀x𐐀'],
    ['\\u00610', 'a0', fixed], ['\\u{00000010400}x', '𐐀x', braced],
    ['a\\u200D\\u{200C}', 'a\u200d\u200c', fixed | braced],
    ['\\u0069f', 'if', fixed, k.IfKeyword], ['a\\u{73}', 'as', braced, k.AsKeyword],
    ['#x', '#x', 0, k.PrivateIdentifier], ['#𐐀', '#𐐀', 0, k.PrivateIdentifier],
    ['#\\u0069f', '#if', fixed, k.PrivateIdentifier], ['#\\u{61}', '#a', braced, k.PrivateIdentifier],
  ]) {
    assert.deepEqual(scanner(name, raw)(), {
      kind, span: [8, 8 + Buffer.byteLength(raw)], raw, value, flags, errors: [],
    })
  }
  for (const text of ['\u0301', '\u200c', '\u200d', '🍐', '#', '#1', '#\\u0030']) {
    const token = scanner(name, text)()
    const stop = 8 + Buffer.byteLength(text.startsWith('#') ? '#' : text)
    assert.equal(token.kind, text.startsWith('#') ? k.PrivateIdentifier : k.Unknown)
    assert.deepEqual(token.errors, [[1127, 8, stop]])
  }
  for (const text of ['\\u0030', '\\u0301', '\\u200D', '\\uD801\\uDC00', '\\u{D800}',
    '\\u{110000}', '\\u{}', '\\u123', '\\x41']) {
    const token = scanner(name, text)()
    assert.equal(token.kind, k.Unknown)
    assert.deepEqual(token.errors, [[1127, 8, 8]])
  }
  for (const [text, code, pos] of [
    ['\\u{61', 1126, 13], ['\\u{61x', 1199, 13], ['a\\u{30', 1126, 14], ['𐐀\\u{30x', 1199, 17],
  ]) {
    const token = scanner(name, text)()
    assert.equal(token.flags, ts.TokenFlags.ContainsInvalidEscape)
    assert.deepEqual(token.errors, [[code, pos, pos]])
    const error = code === 1126 ? 'unexpectedEndOfText' : 'unterminatedUnicodeEscape'
    assert.equal(oracle(text), ['error', error, pos].join('\t'))
  }
  assert.equal(oracle('\\u{30'), 'error\tunexpectedByte\t8')
  assert.equal(oracle('\\u{61x\\u{30'), 'error\tunterminatedUnicodeEscape\t13')
  const next = scanner(name, '𐐀\\u0020x')
  assert.deepEqual(next(), { kind: k.Identifier, span: [8, 12], raw: '𐐀', value: '𐐀', flags: 0, errors: [] })
  assert.deepEqual(next().errors, [[1127, 12, 12]])
  const file = parse(name, 'obj.\\u0069f; const \\u0061s = 0; obj.default; ' +
    'const \\u006eumber: \\u{69}f<T> = numbe\\u{72};')
  assert.deepEqual(file.parseDiagnostics, [])
  assert.equal(file.statements[0].expression.name.text, 'if')
  assert.equal(file.statements[1].declarationList.declarations[0].name.text, 'as')
  assert.equal(file.statements[2].expression.name.text, 'default')
  const decl = file.statements[3].declarationList.declarations[0]
  assert.deepEqual([decl.name.text, decl.type.typeName.text, decl.initializer.text],
    ['number', 'if', 'number'])
  assert.equal(parse(name, 'const \\u0069f = 1;').parseDiagnostics[0].code, 1389)
  for (const [text, ...spans] of [
    ['\\u0069f (x) x;', [8, 15]],
    ['i\\u{0066} (x) x;', [8, 17]],
    ['c\\u006fnst x = 1;', [8, 18]],
    ['cons\\u{74} x = 1;', [8, 18]],
    ['const x: \\u006eumber = 1;', [17, 28]],
    ['f<numbe\\u{72}>(x);', [10, 21]],
    ['<T,>(x: \\u{6e}umber) => x;', [16, 27]],
    ['\\u0063onst x: numbe\\u{72} = 1;', [8, 18], [22, 33]],
  ]) {
    const source = parse(name, '/*🍐*/' + text)
    const view = sourceView(source)
    assert.deepEqual(source.parseDiagnostics.map(d => [d.code, ...view.diagnostic(d)]),
      spans.map(span => [1260, ...span]), text)
  }

  const fields = parse(name, 'class C { #default; #\\u0069f; #\\u{10400}; }')
  assert.deepEqual(fields.parseDiagnostics, [])
  assert.deepEqual(fields.statements[0].members.map(m => [m.name.kind, m.name.text]), [
    [k.PrivateIdentifier, '#default'], [k.PrivateIdentifier, '#if'], [k.PrivateIdentifier, '#𐐀'],
  ])
  for (const raw of ['if-𐐀', 'a--', 'a-23', 'x', 'a-b']) {
    const tag = scanner(name, raw + ':y')
    assert.deepEqual(tag(true), {
      kind: k.Identifier, span: [8, 8 + Buffer.byteLength(raw)], raw, value: raw, flags: 0, errors: [],
    })
    assert.equal(tag().kind, k.ColonToken)
  }
  assert.equal(scanner(name, 'a-b:c')().raw, 'a')
}

for (const [text, expected] of [['<#x-y/>', '#x-y'], ['<x #a/>', '#a']]) {
  const file = parse('identifier.tsx', text)
  assert.deepEqual(file.parseDiagnostics, [])
  const tag = file.statements[0].expression
  const name = tag.attributes.properties[0]?.name ?? tag.tagName
  assert.deepEqual([name.kind, name.text], [k.Identifier, expected])
}

for (const [text, start, length] of [
  ['<\\u0061/>;', 1, 6], ['<a \\u{78}={1}/>;', 3, 6], ['<a x={1} \\u0078={2}/>;', 9, 6],
  ['<th\\u0069s/>;', 1, 9], ['<x th\\u0069s={1}/>;', 3, 9],
  ['<x-\\u{61}/>;', 1, 8], ['<x x-\\u{61}={1}/>;', 3, 8],
  ['<#\\u0061/>;', 1, 7], ['<x #\\u0061={1}/>;', 3, 7],
]) {
  const file = parse('identifier.tsx', text)
  assert.deepEqual(file.parseDiagnostics.map(d => [d.code, d.start, d.length]), [[17021, start, length]])
}
const duplicate = parse('identifier.tsx', '<a x={1} x={2}/>;')
assert.deepEqual(duplicate.parseDiagnostics, [])
assert.deepEqual(diagnostics(duplicate).later.map(d => [d.code, d.start, d.length]), [[17001, 9, 1]])

if (import.meta.main) console.log('TypeScript identifier probes passed')
