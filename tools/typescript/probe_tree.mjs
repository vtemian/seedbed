import assert from 'node:assert/strict'
import { checkCoverage, checkTree, fileRow, leanTrees } from './compare_tree.mjs'
import { ruleInvocations } from './invocations.mjs'
import { parse, ts } from './oracle.mjs'
import { checkResult, checkRule, ruleRows } from './rules.mjs'
import { compareTrace, scannerOracle } from './scanner.mjs'
import { sourceView } from './source.mjs'
import { acceptsName } from './token_roles.mjs'
import { projectTree } from './tree.mjs'

const shared = 'primary_expression.name'
const jsx = 'primary_expression.jsx'
const required = new Map([[shared, ['ts', 'tsx']], [jsx, ['tsx']]])
const fixtures = [
  { mode: 'ts', path: 'ast/expr/primary_expression__1.ts', code: null },
  { mode: 'tsx', path: 'ast/expr/primary_expression__2.tsx', code: null },
  { mode: 'tsx', path: 'reject/expr/primary_expression__3.tsx', code: 1109, alternative: jsx },
]
const names = { marks: [[shared, 0, 1], [shared, 2, 3]] }
const tag = [jsx, 0, 4]
const refusal = { error: 'syntaxError', offset: 0 }
const coverage = marks => checkCoverage(fixtures, [names, { marks }, refusal], required)
assert.equal(coverage([tag, [shared, 5, 6]]), 3)
assert.throws(() => coverage([tag]), /tsx primary_expression\.name/)
assert.throws(() => coverage([[shared, 0, 1]]), /tsx primary_expression\.jsx/)
assert.throws(() => coverage([]), /Uncovered grammar alternatives/)
assert.throws(() => checkCoverage([], [], new Map()), /No active grammar alternatives/)

function checkConflict(offset, code = 1185) {
  const bytes = Buffer.from('x;/*🍐*/\u2028<<<<<<< a\n>>>>>>> b\n"oops')
  const fixture = { ...fixtures[2], code, bytes, alternative: shared, expected: `conflictMarker@${offset}` }
  checkTree(fixture, { error: 'conflictMarker', offset }, required)
}
checkConflict(13)
assert.throws(() => checkConflict(23), /First TS1185/)
assert.throws(() => checkConflict(13, 1002), /Expected TS1185/)

const incompleteExponent = '08e+;'
const replacement = 'x;/*🍐*/\n\uFFFDx'
const openTemplate = parse('template.ts', '/*🍐*/`open')
assert.equal(scannerOracle(openTemplate, sourceView(openTemplate))(0, 'normal'),
  'error\tunterminatedTemplate\t13')
const stringFailures = [
  ['/*🍐*/"x\n"', 'unterminatedString', 10, 1002, 12],
  ['"\\x1\\8";', 'hexDigitExpected', 4, 1125],
  ['"\\u{61', 'unexpectedEndOfText', 6, 1126],
  ['"\\u{61z"', 'unterminatedUnicodeEscape', 6, 1199],
  ['"\\u{110000', 'unicodeOutOfRange', 4, 1198],
  ['"\\08\\9";', 'legacyOctalEscape', 1, 1487],
  ['"\\9\\08";', 'nonOctalDecimalEscape', 1, 1488],
]
assert.deepEqual(parse('number.tsx', incompleteExponent).parseDiagnostics.map(d => d.code), [1124, 1489])
const splitSuffix = parse('number.tsx', 'const name = 1𐐀\\u{61};')
assert.throws(() => sourceView(splitSuffix).diagnostic(splitSuffix.parseDiagnostics[0]),
  /Invalid UTF-16 boundary 15/)

for (const [source, error, offset, code, wrong = offset - 1] of [
  ['/*🍐*/\\u0063onst x: numbe\\u{72} = 1;', 'syntaxError', 8, 1260, 22],
  ['<π  x-\\u{61}={1}/>;', 'syntaxError', 5, 17021, 7],
  ['α;#1;', 'unexpectedByte', 3, 1127],
  [replacement, 'nonTextFile', 0, 1490, 11],
  ['𐐀\\u{30', 'unexpectedEndOfText', 9, 1126],
  ['𐐀\\u{30x', 'unterminatedUnicodeEscape', 9, 1199],
  ['/*🍐*/07;', 'legacyOctal', 8, 1121],
  [incompleteExponent, 'digitExpected', 4, 1124, 0],
  ['0x;', 'hexDigitExpected', 2, 1125],
  ['1a\\u{30', 'unexpectedEndOfText', 7, 1126],
  ['0b2;', 'binaryDigitExpected', 2, 1177],
  ['0o8;', 'octalDigitExpected', 2, 1178],
  ['1a\\u{30;', 'unterminatedUnicodeEscape', 7, 1199],
  [splitSuffix.text, 'identifierAfterNumber', 14, 1351],
  ['/*🍐*/1e2n;', 'bigintExponent', 8, 1352],
  ['<π n={1.0n}/>;', 'bigintFraction', 7, 1353],
  [' 08;', 'leadingZero', 1, 1489],
  ['<A n={1_}/>;', 'numericSeparator', 7, 6188],
  ['1__2;', 'consecutiveNumericSeparators', 2, 6189],
  [openTemplate.text, 'unterminatedTemplate', 13, 1160, openTemplate.text.length],
  ...stringFailures,
]) {
  function check(position) {
    const fixture = { ...fixtures[2], code, bytes: Buffer.from(source), alternative: shared,
      expected: error + '@' + position }
    checkTree(fixture, { error, offset: position }, required)
  }
  check(offset)
  assert.throws(() => check(wrong), new RegExp(`First TS${code} diagnostic byte offset`))
}

const { Scientific, ContainsSeparator, HexSpecifier, BinarySpecifier, OctalSpecifier } = ts.TokenFlags
for (const [spelling, text, flags] of [
  ['.5', '0.5', 0], ['9007199254740993', '9007199254740992', 0],
  ['1.e2', '100', Scientific], ['1_2.5e+1', '125', Scientific | ContainsSeparator],
  ['0XFa_bE', '64190', HexSpecifier | ContainsSeparator],
  ['0b101', '5', BinarySpecifier], ['0o77', '63', OctalSpecifier],
  ['1_2n', '12n'], ['0B10_01n', '9n'], ['0XFa_BEn', '0xfaben'],
]) {
  const file = parse('number.ts', '/*🍐*/' + spelling + ';')
  const node = file.statements[0].expression
  assert.equal(node.text, text, spelling)
  const [statement] = Object.fromEntries(projectTree(file).fields).statements.values
  const literal = Object.fromEntries(statement.fields).expression
  const kind = flags === undefined ? 'BigIntLiteral' : 'NumericLiteral'
  const fields = [['spelling', spelling]]
  if (flags !== undefined) fields.push(['numericLiteralFlags', flags])
  assert.deepEqual(literal, { kind, span: [8, 8 + spelling.length], fields })
  if (flags !== undefined) {
    node.numericLiteralFlags ^= ContainsSeparator
    assert.throws(() => projectTree(file), /NumericLiteral flags/)
  }
}

for (const [spelling, units, extended] of [
  ["''", [], false],
  ['"🍐\\0"', [0xd83c, 0xdf50, 0], false],
  ["'\\uD800\\x61'", [0xd800, 97], false],
  ['"\\u{dfff}\\u{1f350}"', [0xdfff, 0xd83c, 0xdf50], true],
  ['"\\\\u{61}"', [92, 117, 123, 54, 49, 125], false],
]) {
  const file = parse('string.ts', '/*🍐*/' + spelling + ';')
  const node = file.statements[0].expression
  const [statement] = Object.fromEntries(projectTree(file).fields).statements.values
  const literal = Object.fromEntries(statement.fields).expression
  const fields = [['spelling', spelling], ['value', units], ['singleQuote', null],
    ['hasExtendedUnicodeEscape', extended]]
  assert.deepEqual(literal, { kind: 'StringLiteral', span: [8, 8 + Buffer.byteLength(spelling)], fields })
  node.hasExtendedUnicodeEscape = !extended
  assert.throws(() => projectTree(file), /StringLiteral hasExtendedUnicodeEscape/)
  node.hasExtendedUnicodeEscape = extended
  node.singleQuote = false
  assert.throws(() => projectTree(file), /StringLiteral singleQuote/)
  node.singleQuote = undefined
  node.text += '!'
  assert.throws(() => projectTree(file), /StringLiteral value/)
}
projectTree(parse('string.tsx', '<A a={"\\u{61}"}/>;'))
assert.throws(() => projectTree(parse('string.tsx', '<A a="abc"/>;')), /Unsupported raw JSX attribute/)

const arrow = 'const id = <T,>(x: T) => x;'
const bare = 'const id = <T>(x: T) => x;'
const regex = 'if (ok) /x/g.test(s);'
const nested = 'f /*a*/ .x(g(h).k) / n >> b / c >> d;'
const escaped = 'const \\u0061 = obj.\\u0069\\u{66};'
const thisTag = '<this this={1}/>;'
const bigints = '/*🍐*/0XFa_BEn / 0b11n >> 1_2n;'
const bigintTag = '<A bits={0o7_7n}/>;'
const strings = '/*🍐*/"\\uD800\\u{61}".f(\'\') / "a\\\r\n🍐";'
const stringTag = '<A text={\'\\x41\\u{DFFF}\'}/>;'
const trivia = ' //x\r\n/*🍐*/ '
const multiple = '/*🍐*/ const n = (1); f(); <A />; //α'
const cases = [
  ['ts', ''],
  ['ts', nested],
  ['tsx', trivia],
  ['ts', regex],
  ['ts', 'if (ok) /*α\u2029β*/ /x/g.test(s); //🌱\r\n'],
  ['ts', 'const number: number = number;'],
  ['ts', escaped],
  ['ts', 'obj.\\u0069f.default.this;'],
  ['ts', 'const __\\u{10400} = 𐐀x\u0301;'],
  ['tsx', 'const id = <\\u0054,>(x: \\u0054) => x;'],
  ['tsx', '<#if-x #a={\\u0061} />;'],
  ['ts', '1 .f();'],
  ['ts', '1..f();'],
  ['ts', '/*🍐*/ 0xAB_CD / .5; 1_2.3_4e-5_6 >> 0b11_11;'],
  ['tsx', '<A n={1.e2} bits={0O7_7} />;'],
  ['ts', bigints],
  ['tsx', bigintTag],
  ['ts', strings],
  ['tsx', stringTag],
  ['tsx', 'const s = "x\0\u2028y";'],
  ...stringFailures.flatMap(row => [['ts', ...row], ['tsx', ...row]]),
  ['tsx', '<π x={"\\08\\9"}/>;', 'legacyOctalEscape', 8, 1487],
  ['tsx', '1/*hi*/.f();'],
  ['ts', 'const box: Box<//🍐\u2028T>=value;'],
  ['ts', 'f(ok) / x / g;'],
  ['ts', 'const box: Box<Box<number>> = value;'],
  ['ts', 'const n = a >> b;'],
  ['ts', bare],
  ['ts', arrow],
  ['tsx', arrow],
  ['tsx', 'const id = < T , >( x : T ) => x;'],
  ['tsx', 'const view = <Box<T> x={id<T>(a)} />;'],
  ['tsx', '<if const={number} />;'],
  ['tsx', thisTag],
  ['tsx', '<this-x this={obj.\\u{69}f}/>;'],
  ['tsx', '<class private={1} using={2} data-π={3}/>;'],
  ['tsx', '<a-b data-id={x} />;'],
  ['tsx', multiple],
  ['tsx', bare, 'syntaxError', 10, 1382],
  ['tsx', '<th\\u0069s/>;', 'syntaxError', 1, 17021],
  ['tsx', '<π  x-\\u{61}={1}/>;', 'syntaxError', 5, 17021],
  ['ts', 'const x = 1; )', 'syntaxError', 13, 1128],
  ['ts', 'const x = 01;', 'legacyOctal', 10, 1121],
  ['ts', 'const x = 1.0n;', 'bigintFraction', 10, 1353],
  ['tsx', '/*🍐*/1e2n;', 'bigintExponent', 8, 1352],
  ['tsx', 'const x = /*🍐*/ 08;', 'leadingZero', 19, 1489],
  ['ts', 'if (ok) /x', 'unterminatedRegex', 8, 1161],
  ['ts', 'x;//\0\u0085\u2028y;'],
  ['tsx', '<A x={/*\0\u0085*/y}/>;'],
  ['ts', 'x;/*🐱*/\u0085\0z', 'unexpectedByte', 12, 1127],
  ['tsx', 'x;//\0\u2029\0', 'unexpectedByte', 8, 1127],
  ['ts', replacement, 'nonTextFile', 0, 1490],
  ['tsx', replacement, 'nonTextFile', 0, 1490],
]
const results = leanTrees(cases.map(([mode, text]) => ({ mode, bytes: Buffer.from(text) })))
const depthProbe = ['x;', 'x; )', '(x);'].map(text => ({ mode: 'ts', bytes: Buffer.from(text) }))
const [success, syntax, exhausted] = leanTrees(depthProbe, true, 9)
assert.equal(success.checked, null)
assert.deepEqual(success.tree, projectTree(parse('depth.ts', 'x;')))
assert.deepEqual(syntax, { error: 'syntaxError', offset: 3 })
assert.deepEqual(exhausted, { error: 'exhausted' })
assert.throws(() => leanTrees(depthProbe, true, -1), /depth probe/)
const kinds = new Set()
function visit(value) {
  if (!value || typeof value !== 'object') return
  if (value.kind) kinds.add(value.kind)
  for (const child of Object.values(value)) visit(child)
}
function checkMutations(file, trace) {
  const index = trace.findIndex(([goal]) => goal === 'regex')
  const [goal, token] = trace[index]
  assert.equal(token, 'regex\t8\t12\t0\tspace@7:8')
  const reject = changed => assert.throws(() => compareTrace(file, changed), assert.AssertionError)
  reject(trace.with(index, ['normal', token]))
  reject(trace.with(index, [goal, token.replace('space@7:8', '')]))
  reject(trace.with(index, [goal, token.replace('12', '11')]))
  reject(trace.slice(0, -1))
  reject([...trace, trace.at(-1)])
}
function checkNames(file, result) {
  const statements = Object.fromEntries(result.tree.fields).statements.values
  const list = Object.fromEntries(statements[0].fields).declarationList
  const declaration = Object.fromEntries(list.fields).declarations.values[0]
  const { name, initializer } = Object.fromEntries(declaration.fields)
  const property = Object.fromEntries(initializer.fields).name
  assert.deepEqual(name.fields, [['spelling', '\\u0061'], ['value', 'a']])
  assert.deepEqual(property.fields, [['spelling', '\\u0069\\u{66}'], ['value', 'if']])
  const i = result.trace.findIndex(([, row]) => row.startsWith('kwIf\t'))
  const [goal, row] = result.trace[i]
  assert.ok(row.endsWith('\t1\t1'))
  const fixture = { path: file.fileName, mode: 'ts', bytes: Buffer.from(file.text) }
  const trace = result.trace.with(i, [goal, row.replace('kwIf', 'bigIntLiteral')])
  assert.throws(() => ruleRows(fixture, { ...result, trace }), /invalid Property name bigIntLiteral/)
  for (const flags of ['\t0\t1', '\t1\t0', '']) {
    const changed = result.trace.with(i, [goal, row.slice(0, -4) + flags])
    assert.throws(() => compareTrace(file, changed), assert.AssertionError)
  }
  const node = file.statements[0].declarationList.declarations[0].initializer.name
  const flags = node.flags
  node.flags = 0
  assert.throws(() => projectTree(file), /Identifier flags/)
  node.flags = flags
  node.escapedText = 'ix'
  assert.throws(() => projectTree(file), /Identifier value/)
}
function checkElements(mode, text, result) {
  const fixture = { path: 'ast/file/file__1.' + mode, mode, bytes: Buffer.from(text) }
  const id = 'file.elements'
  const rows = ruleRows(fixture, result).filter(row => row.id === id)
  assert.equal(rows.length, 1)
  const [row] = rows
  const stop = text === multiple ? 35 : 0
  assert.deepEqual(row.parts, [[id, 0, stop]])
  assert.deepEqual(row.tree, Object.fromEntries(result.tree.fields).statements)
  assert.deepEqual(row.trace, result.trace.slice(0, -1))
  const output = [JSON.stringify(row.tree), ...row.trace.map(pair => pair.join('\t'))].join('\x1f')
  checkRule(row, output)
  const eof = result.trace.at(-1).join('\t')
  assert.throws(() => checkRule(row, output + '\x1f' + eof), /Rust rule mismatch/)
  const full = fileRow(fixture, result)
  assert.equal(full.input, [mode, 'run_file', 0, ...fixture.bytes].join(' '))
  assert.deepEqual(full.parts, [])
  const line = (tree, tokens) => [JSON.stringify(tree), ...tokens].join('\x1f')
  const tokens = result.trace.map(pair => pair.join('\t'))
  checkRule(full, line(result.tree, tokens))
  const badEof = structuredClone(result.tree)
  Object.fromEntries(badEof.fields).endOfFileToken.span[1]++
  for (const bad of [line(result.tree, tokens.slice(0, -1)), line(result.tree, [...tokens, eof]),
    line(badEof, tokens)]) {
    assert.throws(() => checkRule(full, bad), /Rust rule mismatch/)
  }
  for (const mark of [[id, 1, 1], [id, 0, stop ? 0 : 1], ['statement.expression', 0, 0]]) {
    assert.throws(() => ruleRows(fixture, { ...result, marks: [mark] }), assert.AssertionError)
  }
  const wrong = structuredClone(result)
  Object.fromEntries(wrong.tree.fields).statements.span[1]++
  assert.throws(() => ruleRows(fixture, wrong), /file\.elements/)
  const extra = structuredClone(result)
  Object.fromEntries(extra.tree.fields).statements.kind = 'SourceFile'
  assert.throws(() => ruleRows(fixture, extra), /file\.elements .*items result/)
}
function checkInvocations(result) {
  const shift = 'shift.operand'
  const right = 'shift.right'
  const mul = 'multiplicative.operand'
  const divide = 'multiplicative.divide'
  const lhs = 'left_hand_side.primary'
  const prop = 'left_hand_side.property'
  const call = 'left_hand_side.call'
  const { marks } = result
  const invocations = ruleInvocations(marks)
  assert.deepEqual(invocations.map(({ parts }) => parts[0]),
    marks.filter(([id]) => ![right, divide, prop, call].includes(id)))
  assert.deepEqual(invocations.filter(({ parts }) => parts.length > 1), [
    { id: shift, pos: 0, end: 36, parts: [[shift, 0, 22], [right, 22, 31], [right, 31, 36]] },
    { id: mul, pos: 0, end: 22, parts: [[mul, 0, 18], [divide, 18, 22]] },
    { id: lhs, pos: 0, end: 18, parts: [[lhs, 0, 1], [prop, 1, 10], [call, 10, 18]] },
    { id: lhs, pos: 11, end: 17, parts: [[lhs, 11, 12], [call, 12, 15], [prop, 15, 17]] },
    { id: mul, pos: 25, end: 31, parts: [[mul, 25, 27], [divide, 27, 31]] },
  ])
  const i = marks.findIndex(([id, pos]) => id === prop && pos === 1)
  assert.throws(() => ruleInvocations(marks.toSpliced(i, 1)), /Orphan chain part/)
  assert.throws(() => ruleInvocations([...marks, marks[i]]), /Duplicate chain part/)
  assert.throws(() => ruleInvocations(marks.with(i, [prop, 1, 1])), /Nonadvancing chain part/)
  assert.throws(() => ruleInvocations([[call, 1, 3]]), /Orphan chain part/)
  const fixture = { path: 'ast/expr/shift__1.ts', mode: 'ts', bytes: Buffer.from(nested) }
  ruleRows(fixture, result)
  const truncated = marks.filter(([id, pos]) => id !== right || pos !== 31)
  assert.throws(() => ruleRows(fixture, { ...result, marks: truncated }), /missing final suffix/)
  const mislabeled = marks.with(i, [call, 1, 10])
  assert.throws(() => ruleRows(fixture, { ...result, marks: mislabeled }), /left_hand_side\.primary/)
  const wrong = structuredClone(result)
  const stmt = Object.fromEntries(wrong.tree.fields).statements.values[0]
  const expr = Object.fromEntries(stmt.fields).expression
  Object.fromEntries(expr.fields).operatorToken.kind = 'SlashToken'
  assert.throws(() => ruleRows(fixture, wrong), /shift\.operand/)
}
function checkResultShapes(node, list) {
  const { items } = list
  for (const rule of ['unknown', 'jsx_text', 'duplicate_jsx_attribute']) {
    assert.throws(() => checkResult(rule, node), /has no parser result/)
  }
  for (const bad of [items, list, { ...node, extra: 0 }, { ...node, kind: null },
    { ...node, fields: [['name']] }, { ...node, span: [13, 12] }]) {
    assert.throws(() => checkResult('type_parameter', bad), /node result/)
  }
  for (const bad of [node, list, { span: items.span, values: [] }, { ...items, trailingComma: 1 },
    { ...items, values: {} }, { ...items, values: [null] }]) {
    assert.throws(() => checkResult('file', bad), /items result/)
    assert.throws(() => checkResult('type_parameters', { ...list, items: bad }), /delimited result/)
  }
  for (const bad of [node, items, { ...list, values: [] }, { ...list, span: [13, 15] }]) {
    assert.throws(() => checkResult('type_parameters', bad), /delimited result/)
  }
  for (const span of [[12, 15], [11, 14]]) {
    assert.throws(() => checkResult('type_parameters', { ...list, span }), /delimiter bounds/)
  }
}

function checkMarks(result) {
  const alternative = 'arrow_function.generic'
  const fixture = { path: 'ast/arrow/arrow_function__1.tsx', mode: 'tsx', bytes: Buffer.from(arrow),
    alternative, expected: '10:26', code: null }
  const alternatives = new Map(result.marks.map(([id]) => [id, ['tsx']]))
  const rows = ruleRows(fixture, result)
  const row = rows.find(r => r.id === 'type_parameter.plain')
  const list = rows.find(r => r.id === 'type_parameters.list')
  assert.ok(acceptsName('kwNumber', 'Ordinary'))
  assert.ok(acceptsName('kwIf', 'GenericType'))
  assert.ok(acceptsName('kwFunction', 'Property'))
  for (const [pos, kind, error] of [
    [12, 'kwIf', /invalid Ordinary name kwIf/],
    [12, 'numericLiteral', /invalid Ordinary name numericLiteral/],
    [19, 'kwNumber', /invalid GenericType name kwNumber/],
    [25, 'kwDefault', /invalid Ordinary name kwDefault/],
  ]) {
    const i = result.trace.findIndex(([, text]) => text.startsWith(`identifier\t${pos}\t`))
    assert.ok(i >= 0)
    const [goal, text] = result.trace[i]
    const trace = result.trace.with(i, [goal, text.replace('identifier', kind)])
    assert.throws(() => ruleRows(fixture, { ...result, trace }), error)
  }
  assert.deepEqual(list.tree, { span: [11, 15],
    items: { span: [12, 14], values: [row.tree], trailingComma: true } })
  checkResultShapes(row.tree, list.tree)
  const output = [JSON.stringify(list.tree), ...list.trace.map(pair => pair.join('\t'))].join('\x1f')
  checkRule(list, output)
  for (const bad of [output.replace('true', 'false'), output.replace('[12,14]', '[12,13]'),
    output.replace('typeDelimiter', 'normal'), output.replace('[11,15]', '[10,15]')]) {
    assert.throws(() => checkRule(list, bad), /Rust rule mismatch/)
  }
  assert.equal(row.input, ['tsx', 'type_parameter', 12, ...fixture.bytes].join(' '))
  const line = JSON.stringify(row.tree) + '\x1fnormal\tidentifier\t12\t13\t0\t'
  checkRule(row, line)
  for (const bad of [line.replace('normal', 'typeDelimiter'), line.replace('"T"', '"U"'),
    line.replace('[12,13]', '[11,13]'), line.split('\x1f')[0], line + '\x1fextra']) {
    assert.throws(() => checkRule(row, bad), /Rust rule mismatch/)
  }
  for (const [start, stop] of [[11, 13], [12, 14], [12, 12]]) {
    const marks = [['type_parameter.plain', start, stop]]
    assert.throws(() => ruleRows(fixture, { ...result, marks }), assert.AssertionError)
  }
  alternatives.set('type_assertion.angle', ['ts'])
  checkTree(fixture, result, alternatives)
  const wrong = structuredClone(result)
  wrong.tree.fields[0][1].values[0].span[1]--
  assert.throws(() => checkTree(fixture, wrong, alternatives),
    /SourceFile\.statements\.values\[0\]\.span\[1\] at 0\.\.27, goal normal/)
  const extra = structuredClone(result)
  extra.tree.fields[0].push(null)
  assert.throws(() => checkTree(fixture, extra, alternatives), assert.AssertionError)
  const reject = marks => assert.throws(() => checkTree(fixture, { ...result, marks }, alternatives),
    assert.AssertionError)
  const rest = result.marks.filter(([id]) => id !== alternative)
  reject(rest)
  reject([...rest, [alternative, 11, 26]])
  reject([...result.marks, ['unknown.label', 10, 26]])
  reject([...result.marks, ['type_assertion.angle', 10, 26]])
  for (const [start, end] of [[-1, 26], [0.5, 26], [26, 10], [10, 28]]) {
    reject([...result.marks, [alternative, start, end]])
  }
}
for (const [i, [mode, text, error, offset, code]] of cases.entries()) {
  const file = parse(`probe${i}.${mode}`, text)
  const result = results[i]
  if (error) {
    const [diagnostic] = file.parseDiagnostics
    assert.equal(diagnostic?.code, code, text)
    if (error !== 'syntaxError' || code === 17021) {
      assert.equal(sourceView(file).diagnostic(diagnostic)[0], offset, text)
    }
    assert.throws(() => projectTree(file), /Cannot project a recovered tree/)
    assert.deepEqual(result, { error, offset }, text)
    const row = fileRow({ path: file.fileName, mode, bytes: Buffer.from(text) }, result)
    checkRule(row, JSON.stringify({ error, offset }))
    const badOffset = JSON.stringify({ error, offset: offset + 1 })
    assert.throws(() => checkRule(row, badOffset), /Rust rule mismatch/)
    if (text === bare) {
      const alternative = 'arrow_function.generic'
      const fixture = { path: 'reject/arrow/arrow_function__1.tsx', mode, bytes: Buffer.from(text),
        alternative, expected: `${error}@${offset}`, code }
      const alternatives = new Map([[alternative, [mode]]])
      checkTree(fixture, result, alternatives)
      assert.throws(() => checkTree({ ...fixture, code: 1128 }, result, alternatives))
      for (const bad of [{ error: 'exhausted', offset }, { error, offset: offset + 1 }, { ...result, tree: {} }]) {
        assert.throws(() => checkTree(fixture, bad, alternatives))
      }
    }
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  assert.deepEqual(result.tree, projectTree(file), `${mode} ${text}`)
  compareTrace(file, result.trace)
  if ([trivia, multiple, ''].includes(text)) checkElements(mode, text, result)
  if (text === '') assert.deepEqual(ruleInvocations(result.marks),
    [{ id: 'file.elements', pos: 0, end: 0, parts: [['file.elements', 0, 0]] }])
  if (text === nested) checkInvocations(result)
  if (text === regex) checkMutations(file, result.trace)
  if (text === escaped) checkNames(file, result)
  if ([bigints, bigintTag, strings, stringTag].includes(text)) {
    const fixture = { path: file.fileName, mode, bytes: Buffer.from(text) }
    const string = text === strings || text === stringTag
    const id = string ? 'primary_expression.string' : 'primary_expression.bigint'
    const kind = string ? 'stringLiteral' : 'bigIntLiteral'
    const rows = ruleRows(fixture, result).filter(row => row.id === id)
    if (string) {
      const units = text === strings ? [[0xd800, 97], [], [97, 0xd83c, 0xdf50]] : [[65, 0xdfff]]
      assert.deepEqual(rows.map(row => Object.fromEntries(row.tree.fields).value), units)
    } else {
      const raw = text === bigints ? ['0XFa_BEn', '0b11n', '1_2n'] : ['0o7_7n']
      assert.deepEqual(rows.map(row => row.tree.fields), raw.map(value => [['spelling', value]]))
    }
    const i = result.trace.findIndex(([, token]) => token.startsWith(kind + '\t'))
    const [goal, token] = result.trace[i]
    for (const bad of [['regex', token], [goal, token.replace(kind, 'numericLiteral')]]) {
      const trace = result.trace.with(i, bad)
      assert.throws(() => ruleRows(fixture, { ...result, trace }), new RegExp(RegExp.escape(id)))
    }
  }
  if (text === thisTag) {
    assert.deepEqual(result.trace.slice(1, 3), [
      ['jsxTag', 'kwThis\t1\t5\t0\t'], ['jsxTag', 'kwThis\t6\t10\t0\tspace@5:6'],
    ])
    const fixture = { path: file.fileName, mode, bytes: Buffer.from(text) }
    for (const index of [1, 2]) {
      const [goal, token] = result.trace[index]
      const trace = result.trace.with(index, [goal, token.replace('kwThis', 'privateIdentifier')])
      assert.throws(() => ruleRows(fixture, { ...result, trace }), /invalid Property name/)
    }
  }
  if (text === arrow && mode === 'tsx') checkMarks(result)
  visit(result.tree)
  if (text === arrow || text === bare) {
    assert.deepEqual(result.marks.filter(([id]) => id === 'arrow_function.generic'),
      [['arrow_function.generic', 10, text.length - 1]], text)
  }
}
assert.equal(kinds.size, 29, 'Missing tree kind')
const changed = parse('changed.ts', 'const x = 1;')
changed.statements[0].newField = undefined
assert.throws(() => projectTree(changed), /VariableStatement fields/)
delete changed.statements[0].newField
changed.statements[0].declarationList.flags = 0
assert.throws(() => projectTree(changed), /VariableDeclarationList flags/)
console.log(`${cases.length} tree probes cover ${kinds.size} kinds in Lean and TypeScript`)
