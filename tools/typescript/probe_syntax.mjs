import assert from 'node:assert/strict'
import { checkedRows } from './checked_rows.mjs'
import { checkFixtures, checks, inventory } from './fixtures.mjs'
import { jumpCases } from './cases_jumps.mjs'
import { strictCases } from './cases_strict.mjs'
import { loopCases } from './cases_loop.mjs'
import { variableCases } from './cases_variable.mjs'
import { dialectCases } from './cases_dialect.mjs'
import { targetCases } from './cases_target.mjs'
import { metaCases } from './cases_meta.mjs'
import { patternCases } from './cases_pattern.mjs'
import { objectCases } from './cases_object.mjs'
import { resourceCases } from './cases_resource.mjs'
import { parameterCases } from './cases_parameter.mjs'
import { receiverCases } from './cases_receiver.mjs'
import { suspensionCases } from './cases_suspension.mjs'
import { accessorCases } from './cases_accessor.mjs'
import { methodCases } from './cases_method.mjs'
import { heritageCases } from './cases_heritage.mjs'
import { privateCases } from './cases_private.mjs'
import { fieldCases } from './cases_field.mjs'
import { decoratorCases } from './cases_decorator.mjs'
import { modifierCases } from './cases_modifier.mjs'
import { memberCases } from './cases_member.mjs'
import { classPairCases } from './cases_classPair.mjs'
import { overloadCases } from './cases_overload.mjs'
import { genericCases } from './cases_generic.mjs'
import { angleListCases } from './cases_angleList.mjs'
import { tupleCases } from './cases_tuple.mjs'
import { typeContextCases } from './cases_typeContext.mjs'
import { predicateCases } from './cases_predicate.mjs'
import { indexCases } from './cases_index.mjs'
import { typeOperatorCases } from './cases_typeOperator.mjs'
import { placementCases } from './cases_placement.mjs'
import { ambientCases } from './cases_ambient.mjs'
import { ambientModuleCases } from './cases_ambientModule.mjs'
import { namespaceCases } from './cases_namespace.mjs'
import { importClauseCases } from './cases_importClause.mjs'
import { importArgumentCases } from './cases_importArgument.mjs'
import { attributeCases } from './cases_attribute.mjs'
import { dynamicNameCases } from './cases_dynamicName.mjs'
import { formCases } from './cases_form.mjs'
import { regexPatternCases } from './cases_regexPattern.mjs'
import { regexFlagCases } from './cases_regexFlag.mjs'
import { regexGroupCases } from './cases_regexGroup.mjs'
import { regexEscapeCases } from './cases_regexEscape.mjs'
import { regexClassCases } from './cases_regexClass.mjs'
import { regexPropertyCases } from './cases_regexProperty.mjs'
import { orderCases } from './cases_order.mjs'
import { diagnostics, parse, ts } from './oracle.mjs'
import { parseBytes, sourceView } from './source.mjs'

const enumId = 'enum_member_check.private_name'
const mixed = 'const missing; enum E { #x }'
const afterAwait = 'await(x); f<T>+x; export enum E { #x }'
const viaMeta = 'await(x); import("m"); import.meta; enum E { #x }'
const cleanMeta = 'await(x); import("m"); import.meta; enum E { x }'
const sharedStart = 'delete (a||b??c);'
const reversePriority = 'delete (a?.b`x`);'
const regexOperand = 'delete (/a{3,2}/gg);'
const tupleOverlap = 'type X=[...x?:T?];'
const sharedSignature = 'class C{set x(...v:T[],) {}}'
const sharedReceiver = 'class C{get x(this:C){return 0}}'
const suppressedGenerator = '({*f();})'
const joined = tupleOverlap + ' type Y={[k,]:T}; ' + sharedStart + ' enum E { #x }'

const flowOrder = 'switch (x) { default: throw\nx; default: return; }'
const loopOverlap = 'for await (obj?.key of xs) {}'
const pairs = [
  ['loop_head.await_context', 1431, loopOverlap, 'await', 'for await (obj.key of xs) {} export {};'],
  ['throw.line_break', 1142, flowOrder, [27, 27], 'switch (x) { default: throw x; }'],
  ...orderCases,
  ['method_check.missing_body', 1005, suppressedGenerator, ';', '({*f(){}})'],
  ['accessor_check.setter_rest', 1053, sharedSignature, '...', 'class C{set x(v:T[]) {}}'],
  ['receiver_check.accessor', 2784, sharedReceiver, 'this:C', 'class C{get x(){return 0}}'],
  ['operator_check.coalescing', 5076, sharedStart, 'a||b', 'delete (((a||b)??c).x);'],
  ['operator_check.delete_operand', 2703, reversePriority, 'a?.b`x`', 'delete (a?.b);'],
  ['operator_check.delete_operand', 2703, regexOperand, '/a{3,2}/gg', 'delete (/a{2,3}/g.x);'],
  ['tuple_check.optional_rest', 5085, tupleOverlap, '...x?:T?', 'type X=[...x:T[]];'],
  ['tuple_check.optional_rest', 5085, joined, '...x?:T?',
    'type X=[...x:T[]]; type Y={[k:string]:T}; delete (a.x); enum E { x }'],
  ...regexPropertyCases,
  ...regexClassCases,
  ...regexEscapeCases,
  ...regexGroupCases,
  ...regexFlagCases,
  ...regexPatternCases,
  ...formCases,
  ...dynamicNameCases,
  ...attributeCases,
  ...importArgumentCases,
  ...importClauseCases,
  ...namespaceCases,
  ...ambientModuleCases,
  ...ambientCases,
  ...placementCases,
  ...typeOperatorCases,
  ...indexCases,
  ...predicateCases,
  ...typeContextCases,
  ...tupleCases,
  ...angleListCases,
  ['angle_list.empty_arguments', 1099, 'type X = Box<C<>>;', '<>', 'type X = Box<C<T>>;'],
  ...genericCases,
  ...overloadCases,
  ...classPairCases,
  ...memberCases,
  ...modifierCases,
  ...decoratorCases,
  ...fieldCases,
  ...privateCases,
  ...heritageCases,
  ...methodCases,
  ...accessorCases,
  ...suspensionCases,
  ...receiverCases,
  ...parameterCases,
  ...resourceCases,
  ...objectCases,
  ...patternCases,
  ...metaCases,
  ...targetCases,
  ...dialectCases, ...variableCases, ...loopCases, ...strictCases, ...jumpCases,
  ['enum_member_check.private_name', 18024, 'enum E { #x }', '#x', 'enum E { x }'],
  [enumId, 18024, 'enum E { #x, #y }', [[9, 11], [13, 15]], 'enum E { x, y }'],
  [enumId, 18024, '/*🍐*/ enum E { #𝒙 = 1 }', '#𝒙', 'enum E { "#𝒙" = 1 }'],
  [enumId, 18024, afterAwait, '#x', 'await(x); f<T>+x; export enum E { x }'],
  [enumId, 18024, viaMeta, '#x', cleanMeta],
  [enumId, 18024, 'declare namespace N { enum E { #x } }', '#x',
    'declare namespace N { enum E { x } }'],
  ['variable_binding.missing_initializer', 1155, mixed, 'missing',
    'const missing = 1; enum E { x }'],
  ['jsdoc_type_check.documentation_only', 8020, 'let x:*;', '*', 'let x:any;'],
  ['jsdoc_type_check.prefix', 17020, 'let x:?number;', '?number', 'let x:number;'],
  ['jsdoc_type_check.postfix', 17019, 'let x:number?;', 'number?', 'let x:[number?];'],
  ['jsdoc_type_check.dotted_arguments', 8020, 'let x:A.<B>;', '.', 'let x:A<B>;'],
]
const modes = inventory('check')
const missing = new Set([...modes].flatMap(([id, variants]) => variants.map(m => id + ':' + m)))
const cases = []
for (const [id, code, bad, selected, good, suffixes = ['ts', 'tsx']] of pairs) {
  let range = selected
  if (typeof selected === 'string') {
    const bytes = Buffer.from(bad)
    const start = bytes.indexOf(selected)
    assert.ok(start >= 0 && start === bytes.lastIndexOf(selected), id)
    range = [start, start + Buffer.byteLength(selected)]
  }
  const spans = Array.isArray(range[0]) ? range : [range]
  for (const suffix of suffixes) {
    const mode = suffix === 'tsx' ? suffix : 'ts'
    assert.ok(modes.get(id)?.includes(mode), id + ':' + mode)
    missing.delete(id + ':' + mode)
    const name = 'check.' + suffix
    cases.push({ id, code, name, text: bad, range: spans[0], expected: spans })
    cases.push({ id, code, name, text: good, range: null })
  }
}

assert.deepEqual([...missing], [], 'Missing checks or dialects')
const size = cases.length
for (const sample of cases.slice(0, size)) {
  if (![1019, 1022, 1108, 1113, 1142, 1155, 1257, 1358, 2408, 2703, 5076, 17000, 17001, 18011, 18024, 18041]
    .includes(sample.code) || !sample.range) continue
  for (const directive of ['ignore', 'expect-error', 'nocheck']) {
    const prefix = '// @ts-' + directive + '\n'
    cases.push({ ...sample, suppressed: true, text: prefix + sample.text,
      range: sample.range.map(offset => offset + Buffer.byteLength(prefix)) })
  }
}

function issueSpans(issues, id) {
  return issues.filter(([key]) => key === id).map(([, span]) => span)
}

function enumDiagnostics(file, later, suite, suppressed) {
  const names = []
  const view = sourceView(file)
  function collect(node) {
    if (ts.isEnumMember(node) && ts.isPrivateIdentifier(node.name)) names.push(view.span(node.name))
    ts.forEachChild(node, collect)
  }
  collect(file)
  assert.deepEqual(issueSpans(suite.all, enumId), names, 'Private enum names in committed order')
  assert.deepEqual(later.filter(d => d.code === 18024).map(d => view.diagnostic(d)),
    suppressed ? [] : names, 'TS18024 ranges')
}

const groupedChecks = new Set([
  'operator_check', 'tuple_check', 'index_check', 'parameter_check', 'receiver_check',
  'accessor_check', 'constructor_check', 'method_check', 'generator_check', 'heritage_check',
  'decorator_check', 'generic_parameter', 'reserved_type_name', 'angle_list', 'type_context',
  'predicate_check', 'type_operator_check', 'jsdoc_type_check',
])

function compareGroups({ id, text, range }, { groups, active }) {
  const names = groups.map(([, hits]) => hits.map(hit => hit[0])).filter(hits => hits.length)
  if (text === sharedSignature) {
    assert.deepEqual(names, [['parameter_check.rest_comma', 'accessor_check.setter_rest']])
    assert.deepEqual(active.all[0][1], [22, 23])
    assert.deepEqual(active.first, active.all[1])
  }
  if (text === sharedReceiver) assert.deepEqual(names, [['receiver_check.accessor']])
  if (text === suppressedGenerator) {
    assert.deepEqual(names, [['method_check.missing_body']])
    assert.deepEqual(active.all[0][1], [6, 7])
  }
  if (text === sharedStart || text === reversePriority) {
    const first = text === sharedStart ? 'operator_check.coalescing' : 'operator_check.optional_tag'
    assert.deepEqual(names, [[first, 'operator_check.delete_operand']])
    if (text === sharedStart) assert.equal(active.all[0][1][0], active.all[1][1][0])
    else assert.ok(active.all[0][1][0] > active.all[1][1][0])
  }
  if (text === regexOperand) {
    assert.deepEqual(names, [['operator_check.delete_operand']])
    assert.ok(groups.at(-1)[2].length > 1, 'Expected repeated regex contexts')
  }
  if (text === tupleOverlap || text === joined) {
    assert.deepEqual(groups[0][1].map(hit => hit.slice(0, 2)), [
      ['tuple_check.optional_rest', [8, 16]],
      ['tuple_check.trailing_optional', [14, 16]],
    ])
    if (text === joined) assert.deepEqual(names, [
      ['tuple_check.optional_rest', 'tuple_check.trailing_optional'],
      ['index_check.trailing_comma', 'index_check.untyped'],
      ['operator_check.coalescing', 'operator_check.delete_operand'],
      ['enum_member_check.private_name'],
    ])
  }
  if (text === 'type X = { [k,]: T };' || text === 'interface I { [k?: string,]: T; }') {
    assert.deepEqual(names, [['index_check.trailing_comma', id]])
    assert.deepEqual(active.first, active.all[1])
  }
  assert.deepEqual(active.first?.slice(0, 2) ?? null, range && [id, range])
}

function compareSample(sample, file, result, reversed, enabled) {
  const { id, code, text, range, expected, suppressed, fixture } = sample
  if (!suppressed) assert.doesNotMatch(text, /@ts-(?:expect-error|ignore|nocheck)\b/i)
  const { syntactic, later } = diagnostics(file)
  assert.deepEqual(syntactic.map(d => d.code), [])
  const view = sourceView(file)
  const spans = later.filter(d => d.code === code).map(d => view.diagnostic(d))
  const { suite, active } = result
  enumDiagnostics(file, later, suite, suppressed)
  if (text === sharedSignature) {
    assert.deepEqual(later.filter(d => d.code === 1013).map(d => view.diagnostic(d)), [[22, 23]])
  }
  if (fixture) {
    assert.deepEqual(spans, issueSpans(active.all, id))
    return
  }
  assert.deepEqual(spans, range && !suppressed ? expected : [])
  if (enabled.includes(id) && /^(?:(?:meta|super)_check|(?:assignment|update)_target)\./.test(id)) {
    assert.deepEqual(issueSpans(active.all, id), expected ?? [])
    assert.deepEqual(active.first?.slice(0, 2) ?? null, range && [id, range])
  }
  if (text === loopOverlap && enabled.includes('loop_target.optional')) {
    assert.deepEqual(result.groups.map(([, hits]) => hits), [[
      ['loop_head.await_context', [4, 9], 23],
      ['loop_target.optional', [11, 19], 31],
    ]])
    assert.deepEqual(active.first, active.all[0])
  }
  if (text === 'switch (x) { default: continue; default: break; }' &&
      enabled.includes('control_flow.unbound_continue')) {
    assert.deepEqual(active.all.map(hit => hit[0]), [
      'switch.duplicate_default', 'control_flow.unbound_continue',
    ])
    assert.deepEqual(active.first, active.all[1])
  }
  if (text === flowOrder && enabled.includes('throw.line_break')) {
    assert.deepEqual(active.all.map(hit => hit[0]), [
      'switch.duplicate_default', 'throw.line_break', 'control_flow.return_outside',
    ])
    assert.deepEqual(active.first, active.all[1])
  }
  if (enabled.includes(id) && groupedChecks.has(id.split('.')[0])) {
    compareGroups(sample, result)
  }
  if ([17000, 17001].includes(code) && enabled.includes(id)) {
    assert.deepEqual(active.first?.slice(0, 2) ?? null, range && [id, range])
  }
  if (reversed.delete(text)) {
    assert.ok(suite.all[0][1][0] > suite.first[1][0], 'Expected later outer issue before inner issue')
    assert.ok(active.all[0][1][0] > active.first[1][0], 'Active JSX checks must use byte order')
  }
  if (text === afterAwait) assert.ok(result.reparsed, 'Expected the post-await tree')
  if (text === viaMeta || text === cleanMeta) {
    assert.ok(result.reparsed, 'Expected a module reparse through import.meta')
    assert.deepEqual(result.hints, [true, true])
    assert.deepEqual(result.indicator, view.span(file.statements[2].expression))
  }
  if (text === mixed) {
    assert.equal(suite.first[0], id)
    if (!enabled.includes(id)) assert.equal(active.first[0], enumId)
  }
  if (expected?.length > 1 && !suppressed) {
    assert.deepEqual(issueSpans(suite.all, id), expected)
  }
  if (range && id === 'directives.directive_statement') {
    assert.equal(suite.first[0], 'directives.non_simple_parameter')
    assert.deepEqual(issueSpans(suite.all, id), [range])
  } else assert.deepEqual(suite.first?.slice(0, 2) ?? null, range && [id, range])
}

export function probeSyntax(fixtures, enabled, all) {
  const samples = fixtures.map(fixture => {
    const { id, code } = checks.get(fixture.check)
    return { fixture, id, code, name: fixture.path, text: fixture.bytes.toString(), bytes: fixture.bytes }
  })
  const reversed = new Set()
  if (all) {
    for (const [id, , bad] of orderCases) {
      if (id.startsWith('jsx_check.') || id.startsWith('duplicate_jsx_attribute.')) reversed.add(bad)
    }
    assert.ok(reversed.size > 0)
    for (const sample of cases) samples.push({ ...sample, bytes: Buffer.from(sample.text) })
  }
  const rows = checkedRows(samples, modes, enabled)
  const errors = []
  for (const [i, sample] of samples.entries()) {
    const { fixture, id, code, name, text, bytes } = sample
    try {
      const file = fixture ? parseBytes(name, bytes) : parse(name, text)
      assert.deepEqual(file.parseDiagnostics.map(d => d.code), [])
      compareSample(sample, file, rows.accept(i, file), reversed, enabled)
    } catch (error) {
      errors.push([id, code, name, text, error.message].join(' '))
    }
  }
  assert.equal(errors.length, 0, errors.join('\n'))
  assert.deepEqual([...reversed], [])
  rows.compare()
  console.log(`Matched ${enabled.length} active Rust check${enabled.length === 1 ? '' : 's'} on ${samples.length} full files`)
  if (all) console.log(`Matched ${modes.size} Lean checks on ${pairs.length} pairs in ${size} files and ${cases.length - size} suppression probes`)
}

if (import.meta.main) {
  const { files, enabled } = checkFixtures(process.env.ONLY)
  const full = files.filter(f => !checks.get(f.check).initial)
  if (full.length || !process.env.ONLY) probeSyntax(full, enabled, !process.env.ONLY)
}
