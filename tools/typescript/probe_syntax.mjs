import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { inventory } from './fixtures.mjs'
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
import { regexPatternCases } from './cases_regexPattern.mjs'
import { regexFlagCases } from './cases_regexFlag.mjs'
import { regexGroupCases } from './cases_regexGroup.mjs'
import { regexEscapeCases } from './cases_regexEscape.mjs'
import { regexClassCases } from './cases_regexClass.mjs'
import { regexPropertyCases } from './cases_regexProperty.mjs'
import { orderCases } from './cases_order.mjs'
import { diagnostics, parse } from './oracle.mjs'
import { sourceView } from './source.mjs'

const pairs = [
  ...orderCases,
  ...regexPropertyCases,
  ...regexClassCases,
  ...regexEscapeCases,
  ...regexGroupCases,
  ...regexFlagCases,
  ...regexPatternCases,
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
  if (sample.code !== 1155 || !sample.range) continue
  for (const directive of ['ignore', 'expect-error', 'nocheck']) {
    const prefix = '// @ts-' + directive + '\n'
    cases.push({ ...sample, suppressed: true, text: prefix + sample.text,
      range: sample.range.map(offset => offset + Buffer.byteLength(prefix)) })
  }
}

const input = cases.map(({ name, text }) => [name, ...Buffer.from(text)].join(' ') + '\n').join('')
const results = execFileSync('env', [
  '-u', 'GIT_DIR', '-u', 'GIT_INDEX_FILE', '-u', 'GIT_WORK_TREE',
  'lake', 'env', 'lean', '--run', '../tools/typescript/CheckProbe.lean',
], { cwd: new URL('../../lean/', import.meta.url), input, encoding: 'utf8' }).trimEnd().split('\n')
assert.equal(results.length, cases.length)
const reversed = new Set(orderCases.filter(([id]) => id.startsWith('jsx_check.') ||
  id.startsWith('duplicate_jsx_attribute.')).map(([, , bad]) => bad))
assert.ok(reversed.size > 0)
const errors = []
for (const [i, { id, code, name, text, range, expected, suppressed }] of cases.entries()) {
  try {
    if (!suppressed) assert.doesNotMatch(text, /@ts-(?:expect-error|ignore|nocheck)\b/i)
    const file = parse(name, text)
    const { syntactic, later } = diagnostics(file)
    assert.deepEqual(syntactic.map(d => d.code), [])
    const view = sourceView(file)
    const spans = later.filter(d => d.code === code).map(d => view.diagnostic(d))
    assert.deepEqual(spans, range && !suppressed ? expected : [])
    const result = JSON.parse(results[i])
    assert.notEqual(result, 'parse error')
    assert.deepEqual(result.stack, result.first)
    if (reversed.delete(text)) {
      assert.ok(result.all[0][1][0] > result.first[1][0], 'Expected later outer issue before inner issue')
    }
    if (expected?.length > 1 && !suppressed) {
      assert.deepEqual(result.all.filter(([key]) => key === id).map(([, span]) => span), expected)
    }
    if (range && id === 'directives.directive_statement') {
      assert.equal(result.first[0], 'directives.non_simple_parameter')
      assert.deepEqual(result.all.filter(([key]) => key === id), [[id, range]])
    } else assert.deepEqual(result.first, range && [id, range])
  } catch (error) {
    errors.push([id, code, name, text, error.message].join(' '))
  }
}
assert.equal(errors.length, 0, errors.join('\n'))
assert.deepEqual([...reversed], [])
console.log(`Matched ${modes.size} checks on ${pairs.length} pairs in ${size} files and ${cases.length - size} suppression probes`)
