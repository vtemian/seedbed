import assert from 'node:assert/strict'
import { fullCases } from './full_fixtures.mjs'
import { activeChecks, alternativesFor, checkCases, checkNesting, implementedChecks, limitCases, scanCases, treeCases } from './fixtures.mjs'
import { scannerDiagnostics } from './scanner.mjs'

{
  const path = 'primary/identifier_reference__1.ts'
  const head = 'path\tmode\talternative\tstart\tstop\n'
  const token = path + '\tts\tidentifier_reference.name\t0\t2\n'
  const zero = path + '\tts\tautomatic_semicolon.eof\t2\t2\n'
  const parse = (table, only = '') => fullCases({
    table, sources: new Map([[path, Buffer.from('π')]]),
    alternatives: new Map([['identifier_reference.name', ['ts']], ['automatic_semicolon.eof', ['ts']],
      ['jsx_self_closing_element.tag', ['tsx']]]),
  }, only)
  const valid = head + token + zero
  assert.deepEqual(parse(valid, 'primary'), [{ path, text: 'π',
    marks: [['identifier_reference.name', 0, 2], ['automatic_semicolon.eof', 2, 2]] }])
  assert.throws(() => parse(valid, 'absent'))
  for (const bad of [head + zero, valid + token, valid.replace('\tts\t', '\ttsx\t'),
    valid.replace('0\t2', '1\t2'), valid.replace('0\t2', '2\t0'), valid.replace('0\t2', '0\t3')]) {
    assert.throws(() => parse(bad))
  }
}

const catalog = 'id\tmodes\towner\tbody\tedges\n' +
  'atom.a\tts\t22\tinitial\tnormal.identifier\n' +
  'atom.b\tts,tsx\t22\tshared\tnormal.kwTrue|normal.kwTrue\n' +
  'atom.c\ttsx\t22\tfull\tjsxTag.identifier\n' +
  'atom.d\ttsx\t22\tpending\t-\n'
const shared = ['atom.b', ['ts', 'tsx']]
assert.deepEqual([...alternativesFor(catalog, 'initial')], [['atom.a', ['ts']], shared])
assert.deepEqual([...alternativesFor(catalog, 'full')], [shared, ['atom.c', ['tsx']]])
assert.equal(alternativesFor(catalog, 'initial', 'full', 'pending').size, 4)
assert.equal(alternativesFor(catalog, 'check').size, 0)

const alternatives = new Map([
  ['primary_expression.name', ['ts', 'tsx']],
  ['primary_expression.regex', ['ts', 'tsx']],
  ['primary_expression.jsx', ['tsx']],
])
const header = 'path\tmode\tbyte\tgoal\talternative\texpected\n'
const paths = ['expr/primary_expression__1.d.mts', 'expr/primary_expression__10.d.foo.ts',
  'jsx/primary_expression__1.tsx']
const first = `${paths[0]}\tts\t0\tnormal\tprimary_expression.name\tidentifier@1:2\n`
const last = `${paths[2]}\ttsx\t1\tjsxTag\tprimary_expression.jsx\tidentifier@1:2\n`
const table = header + first + first.replace(paths[0], paths[1]) +
  `${paths[1]}\tts\t3\tregex\tprimary_expression.regex\terror:unterminatedRegex@3\n` + last
const select = only => scanCases(table, paths, alternatives, only)
const selected = only => [...select(only).keys()]

assert.deepEqual(selected(), paths)
assert.deepEqual(selected('expr'), paths.slice(0, 2))
assert.deepEqual(selected('expr/primary_expression'), paths.slice(0, 2))
assert.deepEqual(selected('expr/primary_expression__1'), [paths[0]])
assert.deepEqual(selected('expr/primary_expression__10'), [paths[1]])
assert.deepEqual(select('expr').get(paths[1]), [
  [0, 'normal', 'identifier@1:2'], [3, 'regex', 'error:unterminatedRegex@3'],
])
for (const only of ['ex', 'expr/primary', 'expr/primary_expression__2']) {
  assert.throws(() => select(only))
}
assert.throws(() => scanCases(header, [], alternatives))
assert.throws(() => scanCases(table, paths.slice(1), alternatives))
assert.throws(() => scanCases(table, [...paths, 'expr/primary_expression__2.ts'], alternatives))
assert.throws(() => scanCases(table + first, paths, alternatives))
assert.throws(() => scanCases(table.slice(0, -1), paths, alternatives))
for (const path of ['bad.ts', 'expr/name__0.ts', 'expr/name__1.js']) {
  assert.throws(() => scanCases(header + first.replace(paths[0], path), [path], alternatives))
}
for (const [from, to] of [
  ['byte', 'pos'], ['\tts\t', '\ttsx\t'], ['\t0\t', '\t-1\t'], ['\t0\t', '\t1.5\t'],
  ['\t0\t', '\t9007199254740992\t'], ['\t0\t', '\t00\t'],
  ['normal', 'unknown'], ['primary_expression.name', 'primary_expression.jsx'],
  ['primary_expression.name', 'unknown.name'], ['identifier@1:2', 'identifier'],
]) {
  assert.throws(() => scanCases(table.replace(from, to), paths, alternatives))
}
assert.throws(() => scanCases(table.replace(last, ''), paths, alternatives, 'expr'))

const ast = `ast/${paths[0]}`
const reject = `reject/${paths[2]}`
const sources = new Map([[ast, Buffer.from('/*α*/a;')], [reject, Buffer.from('/x')]])
const good = `${ast}\tts\tprimary_expression.name\t0:7\t-\n`
const bad = `${reject}\ttsx\tprimary_expression.regex\tunterminatedRegex@0\t1161\n`
const trees = 'path\tmode\talternative\texpected\tdiagnostic\n' + bad + good
const read = (input, only) => treeCases(input, sources, alternatives, only)
assert.deepEqual(read(trees).map(x => [x.path, x.code]), [[ast, null], [reject, 1161]])
assert.equal(read(trees, 'expr/primary_expression__1').length, 1)
assert.deepEqual(read(trees, 'jsx').map(x => x.path), [reject])
const lexical = [
  ['nonTextFile', 1490],
  ['unexpectedByte', 1127], ['unexpectedEndOfText', 1126], ['unterminatedUnicodeEscape', 1199],
  ['unterminatedRegex', 1161], ['unterminatedComment', 1010], ['conflictMarker', 1185],
  ['misplacedHashbang', 18026], ['legacyOctal', 1121], ['leadingZero', 1489],
  ['digitExpected', 1124], ['binaryDigitExpected', 1177], ['octalDigitExpected', 1178],
  ['hexDigitExpected', 1125], ['identifierAfterNumber', 1351], ['bigintExponent', 1352],
  ['bigintFraction', 1353], ['numericSeparator', 6188], ['consecutiveNumericSeparators', 6189],
  ['unterminatedString', 1002], ['unterminatedTemplate', 1160], ['unicodeOutOfRange', 1198],
  ['legacyOctalEscape', 1487], ['nonOctalDecimalEscape', 1488],
  ['unexpectedJsxRightBrace', 1381], ['unexpectedJsxGreater', 1382],
]
assert.equal(lexical.length, Object.keys(scannerDiagnostics).length)
assert.deepEqual(Object.fromEntries(lexical.map(([error, code]) => [code, error])), scannerDiagnostics)
for (const [error, code] of lexical) {
  const input = trees.replace('unterminatedRegex', error)
  const [entry] = read(input.replace('1161', code), 'jsx')
  assert.deepEqual([entry.expected, entry.code], [`${error}@0`, code])
  for (const [, other] of lexical) {
    if (other !== code) assert.throws(() => read(input.replace('1161', other), 'jsx'))
  }
}
assert.throws(() => read(trees, 'missing'))
assert.throws(() => read(trees + good))
assert.throws(() => read(trees.replace(good, '')))
assert.throws(() => read(trees.slice(0, -1)))
assert.throws(() => treeCases(trees.replace(bad, ''), new Map([[ast, sources.get(ast)]]), alternatives))
const other = new Map(alternatives).set('other.name', ['ts'])
assert.throws(() => treeCases(trees.replace('primary_expression.name', 'other.name'), sources, other))
for (const [from, to] of [
  ['diagnostic', 'code'], [ast, 'ast/unknown/name__1.ts'], ['\tts\t', '\ttsx\t'],
  ['primary_expression.name', 'primary_expression.jsx'], ['primary_expression.name', 'primary_expression.bad'],
  ['0:7', '3:7'], ['0:7', '7:6'], ['0:7', '0:9'], ['0:7', '0:01'], ['0:7', '0:1:2'],
  ['\t-\n', '\t1161\n'], ['1161', '-'], ['1161', '0'], ['1161', '9007199254740992'],
  ['unterminatedRegex', 'unexpectedByte'], ['unterminatedRegex', 'exhausted'], ['@0', '@3'], ['@0', '@0@1'],
]) {
  assert.throws(() => read(trees.replace(from, to), 'jsx'))
}

const key = 'jsx/duplicate_jsx_attribute'
const checkPaths = [`${key}__1.tsx`, `${key}__2.tsx`]
const examples = new Map([[checkPaths[0], Buffer.from('<A p={1} q={2} />;')],
  [checkPaths[1], Buffer.from('/*α*/<A p={1} p={2} />;')]])
const active = new Map(alternatives).set('jsx_attribute.expression', ['tsx'])
const checkRow = (path, expected) =>
  `${path}\ttsx\tjsx_attribute.expression\tduplicateJsxAttribute\t${expected}\n`
const pass = checkRow(checkPaths[0], 'pass')
const fail = checkRow(checkPaths[1], '15:16')
const checks = 'path\tmode\talternative\tcheck\texpected\n' + fail + pass
const id = 'duplicate_jsx_attribute.repeated_name'
const checkModes = new Map([[id, ['tsx']]])
const ledger = 'id\tfunction\n' +
  'jsx_attribute.expression\tseedbed_typescript.parser.parse_jsx_attribute\n' +
  `${id}\tseedbed_typescript.check.check_duplicate_jsx_attribute\n`
const listed = new Map(checkModes).set('enum_member_check.private_name', ['ts', 'tsx'])
assert.deepEqual(implementedChecks(listed, ledger), checkModes)
assert.throws(() => implementedChecks(listed, ledger.replace('.check.', '.parser.')))
assert.throws(() => implementedChecks(listed, ledger + ledger.split('\n')[2] + '\n'))
const registered = ledger + 'enum_member_check.private_name\tseedbed_typescript.check.check_enum_member_check\n'
assert.deepEqual(activeChecks(checkModes), [])
assert.deepEqual(activeChecks(implementedChecks(listed, registered)), ['enum_member_check.private_name'])
assert.throws(() => implementedChecks(listed, registered.replace('check_enum_member_check', 'check_enum')))
assert.throws(() => checkCases(checks, examples, active, '', implementedChecks(listed, registered)), /Missing pair/)
const cases = (text, only, modes = checkModes) => checkCases(text, examples, active, only, modes)
assert.deepEqual(cases(checks, 'jsx').map(x => x.path), checkPaths)
assert.deepEqual(cases(checks, key).map(x => x.expected), ['pass', '15:16'])
assert.deepEqual(cases(checks, `${key}__2`), [{ path: checkPaths[1], mode: 'tsx',
  alternative: 'jsx_attribute.expression', check: 'duplicateJsxAttribute', expected: '15:16',
  bytes: examples.get(checkPaths[1]) }])
assert.throws(() => cases(checks, 'missing'))
assert.throws(() => cases(checks, '', new Map()))
assert.throws(() => cases(checks, '', new Map([[id, ['ts']]])))
assert.throws(() => cases(checks, key, new Map([[id, ['ts', 'tsx']]])), /Missing pair/)
assert.throws(() => cases(checks, key, new Map(checkModes).set('other.check', ['tsx'])), /Missing pair/)
assert.throws(() => checkCases(checks, examples, alternatives, '', checkModes))
const renamed = new Map([...examples].map(([path, bytes]) => [path.replace(key, 'jsx/other'), bytes]))
assert.throws(() => checkCases(checks.replaceAll(key, 'jsx/other'), renamed, active, '', checkModes))
assert.throws(() => cases(checks + pass))
assert.throws(() => cases(checks.replace(fail, '')))
assert.throws(() => cases(checks.slice(0, -1)))
for (const [from, to] of [
  ['expected', 'code'], ['\ttsx\t', '\tts\t'], ['duplicateJsxAttribute', 'unknown'],
  ['jsx_attribute.expression', 'primary_expression.jsx'], ['pass', '9:10'], ['15:16', 'pass'],
  ...['3:16', '16:15', '15:15', '15:99', '015:16', '@15:16', '15:16:17'].map(x => ['15:16', x]),
]) {
  assert.throws(() => cases(checks.replace(from, to), `${key}__1`))
}

const combined = new Map(active).set('enum_member.named', ['ts', 'tsx'])
const mixed = new Map(examples)
let complete = checks
for (const mode of ['ts', 'tsx']) {
  for (const [index, location, name] of [[1, '9:11', '#x'], [2, 'pass', 'x']]) {
    const path = 'enum/enum_member_check__' + index + '.' + mode
    mixed.set(path, Buffer.from('enum E { ' + name + ' }'))
    complete += [path, mode, 'enum_member.named', 'enum_member_check.private_name', location].join('\t') + '\n'
  }
}
assert.equal(checkCases(complete, mixed, combined, '', listed).length, 6)
assert.equal(checkCases(complete, mixed, combined, 'enum', listed).length, 4)
assert.deepEqual(checkCases(complete, mixed, combined, key, listed).map(x => x.path), checkPaths)
assert.equal(checkCases(complete, mixed, combined, 'enum/enum_member_check__2', listed).length, 2)
assert.throws(() => checkCases(complete, mixed, combined, 'jsx', checkModes))
assert.throws(() => checkCases(complete.replace('9:11', 'pass'), mixed, combined, 'jsx', listed), /Missing pair/)
assert.throws(() => checkCases(complete.replace('enum_member.named', 'jsx_attribute.expression'),
  mixed, combined, 'enum', listed))

{
  const empty = 'jsx_check.empty_attribute'
  const modes = new Map(checkModes).set(empty, ['tsx'])
  const witness = ['-', 'seedbed_typescript.check.attribute.attribute_problem_spec',
    'Proofs.TypeScript.Parser.FullCheckActive', 'seedbed_typescript.coverage.attribute_problem'].join('\t') + '\n'
  assert.throws(() => activeChecks(modes), /witness/)
  assert.throws(() => activeChecks(checkModes, witness), /witness/)
  assert.throws(() => activeChecks(modes, witness.replace('FullCheckActive', 'Other')), /witness/)
  assert.throws(() => activeChecks(new Map([[empty, ['tsx']]]), witness), /initial/)
  const enabled = activeChecks(modes, witness)
  assert.deepEqual(enabled, [id, empty])
  const marks = new Map(active).set('jsx_attributes.list', ['tsx']).set('jsx_attribute.value', ['tsx'])
  const raw = new Map(examples)
  let table = checks
  for (const [path, mark, code, text, outcome] of [
    ['jsx/duplicate_jsx_attribute__6.tsx', 'jsx_attributes.list', id, '<A p p/>', '5:6'],
    ['jsx/duplicate_jsx_attribute__7.tsx', 'jsx_attributes.list', id, '<A p q/>', 'pass'],
    ['jsx/jsx_check__3.tsx', 'jsx_attribute.value', empty, '<A p={}/>', '5:7'],
    ['jsx/jsx_check__4.tsx', 'jsx_attribute.value', empty, '<A p={1}/>', 'pass'],
  ]) {
    raw.set(path, Buffer.from(text))
    table += [path, 'tsx', mark, code, outcome].join('\t') + '\n'
  }
  const rows = (t, only = '') => checkCases(t, raw, marks, only, modes, enabled)
  assert.equal(rows(table).length, 6)
  assert.equal(rows(table, key).length, 4)
  assert.throws(() => rows(table.replace('5:6', 'pass'), 'jsx/jsx_check'), /Missing pair/)
  assert.throws(() => rows(table.replace('15:16', 'pass'), 'jsx/jsx_check'), /Missing pair/)
  assert.throws(() => rows(table.replace('5:7', 'pass'), key), /Missing pair/)
}

const group = 'primary_expression.group'
const grouped = new Map(alternatives).set(group, ['ts', 'tsx'])
const base = 'expr/primary_expression'
const small = `${base}__1.ts`
const large = `${base}__2.ts`
const deeper = 'jsx/primary_expression__2.tsx'
const nested = new Map([[small, Buffer.from('(x);')], [large, Buffer.from('((x));')],
  [paths[2], Buffer.from('<A/>;')], [deeper, Buffer.from('<A p={<B/>}/>;')]])
const limits = 'pass\texhausted\tmode\talternative\tcount\n'
const parens = `${small}\t${large}\tts\t${group}\t1\n`
const tags = `${paths[2]}\t${deeper}\ttsx\tprimary_expression.jsx\t1\n`
const both = limits + parens + tags
const pairs = (only, text = both, inputs = nested) => limitCases(text, inputs, grouped, only)
const pair = [small, large].map((path, i) => ({
  path, mode: 'ts', alternative: group, count: i + 1, exhausted: i === 1, bytes: nested.get(path),
}))
assert.deepEqual(pairs().map(f => f.path), [...nested.keys()])
for (const only of ['expr', base, `${base}__1`, `${base}__2`]) assert.deepEqual(pairs(only), pair)
assert.throws(() => pairs('missing'))
assert.throws(() => pairs('jsx', both + parens))
assert.throws(() => pairs('jsx', limits + tags))
assert.throws(() => pairs('jsx', both.slice(0, -1)))
assert.throws(() => pairs('jsx', both, new Map(nested).set(large, Buffer.from('(x);'))))
for (const [from, to] of [
  ['exhausted', 'fail'], [large, small], [large, `${base}__3.ts`], ['\tts\t', '\ttsx\t'],
  [group, 'unknown.group'], [group, 'primary_expression.jsx'],
  ...['0', '-1', '01', '1.5', '9007199254740991', '9007199254740992'].map(n => ['\t1\n', `\t${n}\n`]),
]) {
  assert.throws(() => pairs('jsx', both.replace(from, to)))
}
for (const path of ['other/primary_expression__2.ts', 'expr/other__2.ts', `${base}__2.tsx`,
  `${base}__2.mts`, `${base}__0.ts`]) {
  const inputs = new Map([...nested].map(([p, bytes]) => [p === large ? path : p, bytes]))
  assert.throws(() => pairs('jsx', both.replace(large, path), inputs))
}

const outer = [group, 0, 5]
const inner = [group, 1, 4]
const verify = marks => checkNesting(pair[1], marks)
verify([outer, ['primary_expression.name', 2, 3], inner])
verify([outer, [group, 1, 5]])
for (const marks of [
  [outer], [outer, inner, inner], [inner, outer], [outer, [group, 0, 4]],
  [[group, 0, 2], [group, 2, 4]], [[group, -1, 5], inner], [[group, 0, 7], inner],
  [outer, [group, 1, 6]], [outer, [group, 1.5, 4]], [outer, [group, 1, 4.5]],
  [outer, [group, 2, 2]], [outer, [group, 3, 2]],
]) {
  assert.throws(() => verify(marks))
}
