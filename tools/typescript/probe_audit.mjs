import assert from 'node:assert/strict'
import { compilerAnchors } from './anchors.mjs'
import { driverEntries } from './driver_entries.mjs'
import { audit, auditResults } from './audit.mjs'
import { ts } from './oracle.mjs'
import { ruleIds } from './rule_ids.mjs'
import { typeCallers } from './type_callers.mjs'

{
  const catalog = 'id\tmodes\towner\tbody\tedges\n' +
    'binding_identifier.name\tts,tsx\t22\tfull\tnormal.ordinaryName\n' +
    'file.elements\tts,tsx\t18\tshared\tstatement|statement_list\n' +
    'pragma.reference\tts,tsx\t59\tfile\t-\n' +
    'type.number\tts,tsx\t43\tinitial\tnormal.kwNumber\n'
  const results = new Map([['binding_identifier', 'node'], ['file', 'items'],
    ['pragma', 'file'], ['type', 'node']])
  const generated = ruleIds(catalog, results)
  const entries = 'id\tfunction\n' +
    'binding_identifier.name\tseedbed_typescript.parser.primary.parse_binding_identifier\n' +
    'file.elements\tseedbed_typescript.parser.file.parse_file\n' +
    'full/file.elements\tseedbed_typescript.parser.recursive.parse_file\n'
  const generate = ledger => driverEntries(catalog, results, ledger)
  const [[, rust], [, proofs], [, witnesses]] = generate(entries)
  assert.match(rust, /Rule::Items\(ItemsRule::File\)/)
  assert.doesNotMatch(rust, /parse_binding_identifier|parse_type|parse_pragma/)
  assert.match(proofs, /probe_complete_spec src s q \(\.Items \.File\)/)
  assert.match(proofs, /parser\.driver\.EntrySpec \.file parser\.recursive\.parse_file/)
  assert.match(witnesses, /theorem coverage.recursive.parse_file :/)
  assert.match(witnesses, /@parser.recursive.parse_file_spec/)
  assert.throws(() => generate(entries.replace('full/file.', 'file.')), /Invalid or duplicated/)
  assert.throws(() => generate(entries + entries.split('\n')[1] + '\n'), /Invalid or duplicated/)
  assert.throws(() => generate(entries + 'full/file.elements\twrong\n'), /Invalid or duplicated/)
  assert.throws(() => generate(entries.replace('recursive.parse_file', 'recursive.parse_other')))
  assert.throws(() => generate(entries.replace('binding_identifier.name', 'binding_identifier.other')),
    /Invalid or duplicated/)
  assert.throws(() => generate(entries.replace('parse_binding_identifier', 'parse_file')), /Wrong leaf/)
  const typeBody = catalog + 'type.conditional\tts,tsx\t43\tfull\tconditional_type\n'
  const typeEntries = entries + 'type.number\tseedbed_typescript.parser.types.parse_type\n' +
    'type.conditional\tseedbed_typescript.parser.recursive.parse_type\n'
  const typed = driverEntries(typeBody, results, typeEntries)
  assert.match(typed[0][1], /Rule::Node\(NodeRule::Type\)/)
  assert.match(typed[1][1], /probe_complete_spec src s q \(\.Node \.«Type»\)/)
  assert.throws(() => driverEntries(typeBody, results,
    typeEntries.replace('recursive.parse_type', 'types.parse_type')), /separate/)
  assert.throws(() => driverEntries(typeBody, results,
    typeEntries.replace('type.number\tseedbed_typescript.parser.types.',
      'type.number\tseedbed_typescript.parser.recursive.')), /Invalid or duplicated/)
  const mixed = catalog + 'binding_identifier.extra\tts,tsx\t22\tfull\tnormal.ordinaryName\n'
  assert.throws(() => driverEntries(mixed, results, entries +
    'binding_identifier.extra\tseedbed_typescript.parser.recursive.parse_binding_identifier\n'),
    /Mixed recursive/)
  assert.throws(() => driverEntries(catalog, new Map([['file', 'check']]), entries), /Unknown parser result/)
  assert.throws(() => generate(entries.replace('.recursive.', '.file.')), /Shared full label/)
  assert.throws(() => generate(entries.replace('full/file.elements', 'full/type.number')), /Invalid/)
  assert.throws(() => generate(entries.split('full/file.')[0]), /Missing full parser/)
  assert.match(generated, /pub enum NodeRule \{\n    BindingIdentifier,\n\}/)
  assert.match(generated, /pub enum ItemsRule \{\n    File,\n\}/)
  assert.doesNotMatch(generated, /Pragma|Type,/)
  assert.throws(() => ruleIds(catalog.replace('binding_identifier', 'absent'), results), /Missing parser/)
  assert.throws(() => ruleIds(catalog.replace('59\tfile', '59\tfull'), results), /Unexpected parser/)
  const conflict = catalog + 'binding__identifier.other\tts,tsx\t22\tfull\tnormal.identifier\n'
  assert.throws(() => ruleIds(conflict, new Map([...results, ['binding__identifier', 'node']])), /Ambiguous/)
}

const parser = ts.createSourceFile('parser.ts', `
  function parseType() {}
  function outer() {
    tryParse(() => parseType())
    function inner() { return list(parseType) }
    return choose(parseType(), obj.parseType())
  }
`, ts.ScriptTarget.ESNext, false, ts.ScriptKind.JS)
assert.deepEqual(typeCallers(parser), new Map([
  ['outer', ['parseType()', 'parseType()']], ['inner', ['parseType']],
]))

const manifest = 'id\tmodes\towner\tbody\tedges\nfile.elements\tts,tsx\t18\tpending\t-\n'
const header = 'source\tanchor\tmodes\towner\tid\n'
const row = 'ts_file\tparser.ts#parseSourceFileWorker\tts,tsx\t18\tfile.elements\n'
const anchors = compilerAnchors()
const check = (entries, body) => audit(entries, header + body, anchors)

assert.deepEqual(check(manifest, row), { rules: 1, alternatives: 1 })
assert.throws(() => check(manifest, row + row), /Duplicate entry/)
assert.throws(() => check(manifest + manifest.split('\n')[1] + '\n', row), /Duplicate entry/)
assert.throws(() => check(manifest + 'statement.if\tts,tsx\t36\tpending\t-\n', row), /Missing source/)
assert.throws(() => check(manifest, row.replace('elements', 'other')), /Unknown Lean/)
assert.throws(() => check(manifest, row.replace('Worker', 'Missing')), /Unknown compiler/)
assert.throws(() => check(manifest, row.replace('ts,tsx', 'ts')), /ts_file/)
assert.throws(() => check(manifest, row.replace('18', '34')), /ts_file/)

const lexical = manifest.replace('file.elements', 'line_terminator_sequence.lf').replace('pending', 'lexical')
const lineSource = row.replace('file.elements', 'line_terminator_sequence.lf')
  .replace('parser.ts#parseSourceFileWorker', 'scanner.ts#computeLineStarts')
assert.deepEqual(check(lexical, lineSource), { rules: 1, alternatives: 1 })
assert.throws(() => check(manifest.replace('pending', 'other'), row), /Invalid body/)
assert.throws(() => check(manifest.replace('-', 'normal.identifier'), row), /Unexpected edges/)
assert.throws(() => check(lexical.replace('-', 'normal.identifier'), lineSource), /Unexpected edges/)

const initial = edges => manifest.replace('pending\t-', `initial\t${edges}`)
const directive = manifest.replace('file.elements', 'pragma.reference').replace('pending', 'file')
const directiveSource = row.replace('file.elements', 'pragma.reference')
  .replace('parseSourceFileWorker', 'extractPragmas')
assert.deepEqual(check(directive, directiveSource), { rules: 1, alternatives: 1 })
assert.throws(() => check(directive.replace('-', 'normal.identifier'), directiveSource), /Unexpected edges/)
assert.throws(() => check(initial('pragma') + directive.split('\n')[1] + '\n', row + directiveSource),
  /Missing ts body/)
assert.throws(() => check(initial('normal.identifier') + 'file.pragma\tts,tsx\t59\tfile\t-\n', row),
  /Mixed phases/)

const checkId = 'duplicate_jsx_attribute.repeated_name'
const checkRow = `${checkId}\ttsx\t70\tcheck\t-\n`
const checked = manifest.split('\n')[0] + '\n' + checkRow
const checker = `ts_duplicate\tchecker.ts#checkGrammarJsxElement\ttsx\t70\t${checkId}\n`
assert.deepEqual(check(checked, checker), { rules: 1, alternatives: 1 })
assert.throws(() => check(checked.replace('-', 'normal.identifier'), checker), /Unexpected edges/)
for (const [anchor, expected, id] of [
  ['sys.ts#readFile', 'lexical', 'utf8_sequence.ascii'],
  ['scanner.ts#codePointUnchecked', 'lexical', 'source_character.scalar'],
  ['parser.ts#parseSourceFileWorker', 'initial', 'file.elements'],
  ['checker.ts#checkGrammarJsxElement', 'check', checkId],
  ['binder.ts#checkStrictModeWithStatement', 'check', 'strict_names.with_statement'],
]) {
  const source = row.replace('parser.ts#parseSourceFileWorker', anchor).replace('file.elements', id)
  for (const phase of ['pending', 'lexical', 'initial', 'check', 'file']) {
    const body = phase === 'initial' ? initial('normal.identifier') : manifest.replace('pending', phase)
    const run = () => check(body.replace('file.elements', id), source)
    if (phase === 'pending' || phase === expected || (phase === 'file' && expected === 'initial')) {
      assert.deepEqual(run(), { rules: 1, alternatives: 1 })
    } else assert.throws(run, /Wrong phase/)
  }
}
assert.throws(() => check(checked + initial('duplicate_jsx_attribute').split('\n')[1] + '\n', row + checker),
  /Missing ts body/)
assert.throws(() => check(initial('normal.identifier') + 'file.restriction\tts,tsx\t70\tcheck\t-\n', row),
  /Mixed phases/)

const resultHeader = 'rule\tresult\n'
const resultManifest = checked +
  'file.elements\tts,tsx\t18\tinitial\tnormal.identifier\n' +
  'file.other\tts,tsx\t18\tpending\t-\n' +
  'file2.elements\tts,tsx\t18\tpending\t-\n' +
  'file_tail.elements\tts,tsx\t18\tpending\t-\n' +
  'line_terminator_sequence.lf\tts,tsx\t7\tlexical\t-\n' + directive.split('\n')[1] + '\n'
const results = resultHeader + 'duplicate_jsx_attribute\tcheck\nfile\tnode\n' +
  'file2\titems\nfile_tail\tdelimited\nline_terminator_sequence\tlexical\npragma\tfile\n'
const verify = text => auditResults(resultManifest, text)
verify(results)
const parserKinds = ['node', 'items', 'delimited', 'terminator', 'access', 'chain']
for (const kind of ['lexical', 'check', 'file', ...parserKinds]) {
  const parser = parserKinds.includes(kind)
  for (const [current, valid] of [
    ['node', parser], ['items', true], ['lexical', kind === 'lexical'], ['check', kind === 'check'],
    ['file', kind === 'file'],
  ]) {
    const run = () => verify(results.replace('\t' + current + '\n', '\t' + kind + '\n'))
    if (valid) run()
    else assert.throws(run)
  }
}
for (const invalid of [
  results.replace('rule\tresult', 'id\tresult'), results.slice(0, -1), resultHeader,
  results.replace('file2\titems\n', ''), results + 'unknown\tnode\n',
  results.replace('file2\titems', 'file\titems'), results.replace('file2', 'file3'),
  results.replace('file2\titems', 'file2\titems\nfile2\titems'),
  results.replace('file\tnode', 'file\taccess\nfile\tchain'),
  results.replace('file2\titems\nfile_tail\tdelimited', 'file_tail\tdelimited\nfile2\titems'),
  results.replace('items', 'unknown'), results.replace('items', ''), results.replace('items', 'items\tnode'),
]) assert.throws(() => verify(invalid))

const calls = initial('look:guard:typeDelimiter.less,attempt:cut:many:statement,statement')
const targets = 'statement.a\tts\t34\tinitial\tnormal.kwNumber,regex.regex\n' +
  'statement.b\ttsx\t34\tinitial\tjsxTag.identifier\n'
const sources = row + 'a\tparser.ts#parseSourceFileWorker\tts\t34\tstatement.a\n' +
  'b\tparser.ts#parseSourceFileWorker\ttsx\t34\tstatement.b\n'
assert.deepEqual(check(calls + targets, sources), { rules: 2, alternatives: 3 })
const scoped = initial('look:scope(parametersAsyncGenerator):scope(type):statement,' +
  'scope(classBodyExported):look:scope(functionBodyOrdinary):normal.identifier')
assert.deepEqual(check(scoped + targets, sources), { rules: 2, alternatives: 3 })
assert.throws(() => check(scoped, row), /Unknown rule statement/)
assert.throws(() => check(scoped.replace('normal.', 'other.') + targets, sources), /Invalid token edge/)
for (const part of ['scope', 'scope()', 'scope(Type)', 'scope(0)', 'scope(class_body)', 'scope( type)',
  'scope(type', 'scope(type))', 'scope((type))', 'scope(type)extra', 'scope(type:guard)']) {
  assert.throws(() => check(scoped.replace('scope(type)', part) + targets, sources), /Invalid edge prefix/)
}
assert.throws(() => check(calls, row), /Unknown rule statement/)
assert.throws(() => check(calls + targets.split('\n')[0] + '\n', row), /Missing tsx body/)
assert.throws(() => check(calls + 'statement.a\tts,tsx\t34\tpending\t-\n', row), /Missing ts body/)
for (const edge of ['', '-', 'file,', ',file', 'file,,file', 'other:file', 'look::file', 'many:',
  'BAD', 'unknown.identifier', 'normal.', 'regex.Regex', 'normal.identifier.extra']) {
  assert.throws(() => check(initial(edge), row), /Invalid .*edge/)
}

const full = edges => initial(edges).replace('initial', 'full')
const shared = edges => initial(edges).replace('initial', 'shared')
for (const body of [full('normal.identifier'), shared('normal.identifier|normal.peek')]) {
  assert.deepEqual(check(body, row), { rules: 1, alternatives: 1 })
  assert.throws(() => check(body, lineSource.replace('line_terminator_sequence.lf', 'file.elements')),
    /Wrong phase/)
  assert.throws(() => check(body + 'file.other\tts,tsx\t70\tcheck\t-\n', row), /Mixed phases/)
  for (const kind of parserKinds) {
    auditResults(body, resultHeader + `file\t${kind}\n`)
  }
  for (const kind of ['lexical', 'check', 'file']) {
    assert.throws(() => auditResults(body, resultHeader + `file\t${kind}\n`), /Wrong result kind/)
  }
}
for (const edges of ['file', 'file|', '|file', 'file||file', 'file|file|file', 'file|-', '-|file',
  'file|unknown.identifier', 'many:|file']) {
  assert.throws(() => check(shared(edges), row), /Invalid .*edge/)
}
for (const body of [initial, full]) assert.throws(() => check(body('file|file'), row), /Invalid .*edge/)

const fullTargets = targets.replaceAll('initial', 'full')
const mixedTargets = targets.replace('initial', 'full')
const sharedTargets = targets.replaceAll(/\tinitial\t(.+)/g, '\tshared\t$1|$1')
const count = { rules: 2, alternatives: 3 }
const validated = full('validate:statement,validate:look:normal.peek')
assert.deepEqual(check(validated + fullTargets, sources), count)
assert.throws(() => check(validated + mixedTargets, sources), /Missing tsx body.*full/)
assert.throws(() => check(validated.replace('validate:', 'validate():') + fullTargets, sources), /Invalid edge prefix/)
const suffix = shared('normal.identifier|normal.peek,suffix:normal.equal,suffix:cut:statement')
assert.deepEqual(check(suffix + fullTargets, sources), count)
assert.throws(() => check(suffix + targets, sources), /Missing ts body.*full/)
assert.throws(() => check(suffix + mixedTargets, sources), /Missing tsx body.*full/)
assert.throws(() => check(suffix.replace('suffix:', 'suffix():') + fullTargets, sources), /Invalid edge prefix/)
assert.deepEqual(check(shared('look:statement|normal.identifier') + targets, sources), count)
assert.deepEqual(check(shared('normal.identifier|cut:statement') + fullTargets, sources), count)
assert.deepEqual(check(shared('statement|look:statement') + sharedTargets, sources), count)
assert.throws(() => check(shared('statement|statement') + targets, sources), /Missing ts body.*full/)
assert.throws(() => check(shared('statement|statement') + fullTargets, sources), /Missing ts body.*initial/)
assert.throws(() => check(initial('statement') + mixedTargets, sources), /Missing ts body.*initial/)
assert.throws(() => check(full('statement') + mixedTargets, sources), /Missing tsx body.*full/)
