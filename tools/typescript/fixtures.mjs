import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { readFileSync, readdirSync } from 'node:fs'
import { join, relative, resolve, sep } from 'node:path'
import { scannerDiagnostics, scannerGoals } from './scanner.mjs'

const root = resolve(import.meta.dirname, '../../crates/seedbed_typescript')
const { GIT_DIR: _folder, GIT_WORK_TREE: _tree, ...checkout } = process.env
const fixture = /^([a-z][a-z0-9_]*)\/([a-z][a-z0-9_]*)__([1-9][0-9]*)\.(tsx?|[mc]ts|d\.[mc]?ts|d\.[a-z0-9_-]+\.ts)$/

export function selected(path, only) {
  const match = fixture.exec(path)
  assert.ok(match, `Invalid fixture name ${path}`)
  const [, group, rule, index] = match
  const key = `${group}/${rule}`
  return !only || only === group || only === key || only === `${key}__${index}`
}

export function scanCases(table, paths, alternatives, only = '') {
  const files = new Map(paths.map(path => [path, []]))
  const seen = new Set()
  const lines = table.split('\n')
  assert.equal(lines.shift(), 'path\tmode\tbyte\tgoal\talternative\texpected')
  assert.equal(lines.pop(), '', 'Missing final newline in cases.tsv')
  for (const line of lines) {
    const fields = line.split('\t')
    assert.equal(fields.length, 6, line)
    const [path, mode, byte, goal, alternative, expected] = fields
    assert.ok(files.has(path), `Missing scanner fixture ${path}`)
    assert.equal(mode, path.endsWith('.tsx') ? 'tsx' : 'ts', path)
    assert.ok(alternatives.get(alternative)?.includes(mode), `Unknown alternative for ${mode} in ${line}`)
    assert.match(byte, /^(?:0|[1-9][0-9]*)$/)
    assert.ok(Number.isSafeInteger(Number(byte)), line)
    assert.ok(scannerGoals.includes(goal), line)
    assert.match(expected, /^(?:[a-z][a-zA-Z]*@[0-9]+:[0-9]+|error:[a-z][a-zA-Z]*@[0-9]+)$/)
    const key = `${path}:${byte}:${goal}`
    assert.ok(!seen.has(key), `Duplicate scanner request ${key}`)
    seen.add(key)
    files.get(path).push([Number(byte), goal, expected])
  }
  for (const [path, requests] of files) {
    assert.ok(requests.length, `Unlisted scanner fixture ${path}`)
    if (!selected(path, only)) files.delete(path)
  }
  assert.ok(files.size, `Empty scanner selection ${only}`)
  return files
}

function suitePaths(directory) {
  const paths = []
  for (const entry of readdirSync(directory, { recursive: true, withFileTypes: true })) {
    if (entry.isDirectory()) continue
    assert.ok(entry.isFile(), `Invalid fixture ${entry.name}`)
    const path = relative(directory, join(entry.parentPath, entry.name)).split(sep).join('/')
    paths.push(path)
  }
  const tracked = execFileSync('git', ['ls-files', '-z', '--', '.'], {
    cwd: directory,
    encoding: 'utf8',
    env: checkout,
  })
  assert.deepEqual(paths.sort(), tracked.split('\0').filter(Boolean).sort(), 'Untracked or missing fixtures')
  return paths
}

export function alternativesFor(catalog, ...bodies) {
  const alternatives = new Map()
  const stages = new Set(bodies)
  if (stages.has('initial') || stages.has('full')) stages.add('shared')
  for (const row of catalog.trimEnd().split('\n').slice(1)) {
    const [id, modes, , body] = row.split('\t')
    if (stages.has(body)) alternatives.set(id, modes.split(','))
  }
  return alternatives
}

export function inventory(...bodies) {
  return alternativesFor(readFileSync(join(root, 'grammar/manifest.tsv'), 'utf8'), ...bodies)
}

export function scannerFixtures(only) {
  const directory = join(root, 'resources/scan')
  const paths = suitePaths(directory).filter(path => path !== 'cases.tsv')
  const alternatives = inventory('lexical', 'initial', 'full', 'pending')
  const cases = scanCases(readFileSync(join(directory, 'cases.tsv'), 'utf8'), paths, alternatives, only)
  return Array.from(cases, ([path, requests]) => ({
    path, bytes: readFileSync(join(directory, path)), requests,
  }))
}

export function offset(text, bytes) {
  assert.match(text, /^(0|[1-9][0-9]*)$/)
  const pos = Number(text)
  assert.ok(pos <= bytes.length && (pos === bytes.length || (bytes[pos] & 0xc0) !== 0x80),
    `Invalid UTF-8 byte boundary ${text}`)
  return pos
}

export function treeCases(table, sources, alternatives, only = '') {
  const lines = table.split('\n')
  assert.equal(lines.shift(), 'path\tmode\talternative\texpected\tdiagnostic')
  assert.equal(lines.pop(), '', 'Missing final newline in trees.tsv')
  const files = []
  const suites = new Set()
  const unseen = new Set(sources.keys())
  for (const line of lines) {
    const fields = line.split('\t')
    assert.equal(fields.length, 5, line)
    const [path, mode, alternative, expected, diagnostic] = fields
    assert.ok(unseen.delete(path), `Missing or duplicate fixture ${path}`)
    const bytes = sources.get(path)
    const [suite, ...parts] = path.split('/')
    assert.ok(suite === 'ast' || suite === 'reject', line)
    suites.add(suite)
    const name = parts.join('/')
    const include = selected(name, only)
    assert.equal(fixture.exec(name)[2], alternative.split('.')[0], line)
    assert.equal(mode, path.endsWith('.tsx') ? 'tsx' : 'ts', line)
    assert.ok(alternatives.get(alternative)?.includes(mode), line)
    let code = null
    if (suite === 'ast') {
      assert.equal(diagnostic, '-', line)
      const bounds = expected.split(':')
      assert.equal(bounds.length, 2, line)
      assert.ok(offset(bounds[0], bytes) <= offset(bounds[1], bytes), line)
    } else {
      const location = expected.split('@')
      assert.equal(location.length, 2, line)
      const [error, pos] = location
      offset(pos, bytes)
      assert.match(diagnostic, /^[1-9][0-9]*$/)
      code = Number(diagnostic)
      assert.ok(Number.isSafeInteger(code), line)
      if (error !== 'syntaxError') assert.equal(scannerDiagnostics[code], error, line)
    }
    if (include) files.push({ path, mode, alternative, expected, code, bytes })
  }
  assert.equal(unseen.size, 0, `Unlisted tree fixtures ${[...unseen].join(', ')}`)
  assert.equal(suites.size, 2, 'Expected both ast and reject fixtures')
  assert.ok(files.length, `Empty tree selection ${only}`)
  return files.sort((a, b) => a.path < b.path ? -1 : 1)
}

export function treeFixtures(only) {
  const directory = join(root, 'resources')
  execFileSync('git', ['ls-files', '--error-unmatch', '--', 'trees.tsv'], { cwd: directory, env: checkout })
  const sources = new Map()
  for (const suite of ['ast', 'reject']) {
    const folder = join(directory, suite)
    for (const path of suitePaths(folder)) sources.set(`${suite}/${path}`, readFileSync(join(folder, path)))
  }
  const alternatives = inventory('initial')
  const files = treeCases(readFileSync(join(directory, 'trees.tsv'), 'utf8'), sources, alternatives, only)
  return { files, alternatives }
}

export const checks = new Map([
  ['type_context.mapped_member', {
    id: 'type_context.mapped_member', mark: 'type_alias_declaration.alias', code: 7061,
  }],
  ['type_context.mapped_property', {
    id: 'type_context.mapped_property', mark: 'interface_declaration.interface', code: 7061,
  }],
  ['type_context.infer', {
    id: 'type_context.infer', mark: 'type_alias_declaration.alias', code: 1338,
  }],
  ['predicate_check.placement', {
    id: 'predicate_check.placement', mark: 'type_predicate.this', code: 1228,
  }],
  ['predicate_check.rest', {
    id: 'predicate_check.rest', mark: 'type_alias_declaration.alias', code: 1229,
  }],
  ['predicate_check.binding', {
    id: 'predicate_check.binding', mark: 'interface_declaration.interface', code: 1230,
  }],
  ['predicate_check.missing', {
    id: 'predicate_check.missing', mark: 'type_alias_declaration.alias', code: 1225,
  }],
  ['type_operator_check.readonly', {
    id: 'type_operator_check.readonly', mark: 'type_alias_declaration.alias', code: 1354,
  }],
  ['type_operator_check.symbol', {
    id: 'type_operator_check.symbol', mark: 'variable_declaration.binding', code: 1005,
  }],
  ['type_operator_check.binding', {
    id: 'type_operator_check.binding', mark: 'variable_declaration.binding', code: 1333,
  }],
  ['type_operator_check.variable', {
    id: 'type_operator_check.variable', mark: 'variable_declaration.binding', code: 1334,
  }],
  ['type_operator_check.constant', {
    id: 'type_operator_check.constant', mark: 'variable_declaration.binding', code: 1332,
  }],
  ['type_operator_check.class_property', {
    id: 'type_operator_check.class_property', mark: 'class_declaration.class', code: 1331,
  }],
  ['type_operator_check.property', {
    id: 'type_operator_check.property', mark: 'interface_declaration.interface', code: 1330,
  }],
  ['type_operator_check.placement', {
    id: 'type_operator_check.placement', mark: 'type_alias_declaration.alias', code: 1335,
  }],
  ['heritage_check.repeat_extends', {
    id: 'heritage_check.repeat_extends', mark: 'class_declaration.class', code: 1172,
  }],
  ['heritage_check.late_extends', {
    id: 'heritage_check.late_extends', mark: 'class_declaration.class', code: 1173,
  }],
  ['heritage_check.repeat_implements', {
    id: 'heritage_check.repeat_implements', mark: 'class_declaration.class', code: 1175,
  }],
  ['heritage_check.interface_implements', {
    id: 'heritage_check.interface_implements', mark: 'interface_declaration.interface', code: 1176,
  }],
  ['heritage_check.multiple_bases', {
    id: 'heritage_check.multiple_bases', mark: 'class_declaration.class', code: 1174,
  }],
  ['heritage_check.empty', {
    id: 'heritage_check.empty', mark: 'class_declaration.class', code: 1097, zeroWidth: true,
  }],
  ['heritage_check.trailing_comma', {
    id: 'heritage_check.trailing_comma', mark: 'class_declaration.class', code: 1009,
  }],
  ['heritage_check.implements_name', {
    id: 'heritage_check.implements_name', mark: 'class_declaration.class', code: 2500,
  }],
  ['heritage_check.extends_name', {
    id: 'heritage_check.extends_name', mark: 'interface_declaration.interface', code: 2499,
  }],
  ['heritage_check.invalid_import', {
    id: 'heritage_check.invalid_import', mark: 'class_declaration.class', code: 1326,
  }],
  ['decorator_check.placement', {
    id: 'decorator_check.placement', mark: 'decorator.at', code: 1206,
  }],
  ['decorator_check.overload', {
    id: 'decorator_check.overload', mark: 'decorator.at', code: 1249,
  }],
  ['decorator_check.export_sides', {
    id: 'decorator_check.export_sides', mark: 'decorator.at', code: 8038,
  }],
  ['decorator_check.expression', {
    id: 'decorator_check.expression', mark: 'decorator.at', code: 1497,
  }],
  ['generic_parameter.required', {
    id: 'generic_parameter.required', mark: 'type_parameters.list', code: 2706,
  }],
  ['generic_parameter.constraint', {
    id: 'generic_parameter.constraint', mark: 'type_parameters.list', code: 1110,
  }],
  ['generic_parameter.reserved', {
    id: 'generic_parameter.reserved', mark: 'type_parameters.list', code: 2368,
  }],
  ['generic_parameter.duplicate', {
    id: 'generic_parameter.duplicate', mark: 'type_parameters.list', code: 2300,
  }],
  ['generic_parameter.modifier', {
    id: 'generic_parameter.modifier', mark: 'type_parameters.list', code: 1273,
  }],
  ['generic_parameter.variance', {
    id: 'generic_parameter.variance', mark: 'type_parameters.list', code: 1274,
  }],
  ['generic_parameter.constant', {
    id: 'generic_parameter.constant', mark: 'type_parameters.list', code: 1277,
  }],
  ['generic_parameter.repeated', {
    id: 'generic_parameter.repeated', mark: 'type_parameters.list', code: 1030,
  }],
  ['generic_parameter.order', {
    id: 'generic_parameter.order', mark: 'type_parameters.list', code: 1029,
  }],
  ['reserved_type_name.class', {
    id: 'reserved_type_name.class', mark: 'class_declaration.class', code: 2414,
  }],
  ['reserved_type_name.enum', {
    id: 'reserved_type_name.enum', mark: 'enum_declaration.enum', code: 2431,
  }],
  ['reserved_type_name.interface', {
    id: 'reserved_type_name.interface', mark: 'interface_declaration.interface', code: 2427,
  }],
  ['reserved_type_name.alias', {
    id: 'reserved_type_name.alias', mark: 'type_alias_declaration.alias', code: 2457,
  }],
  ['angle_list.empty_parameters', {
    id: 'angle_list.empty_parameters', mark: 'type_parameters.list', code: 1098,
  }],
  ['angle_list.empty_arguments', {
    id: 'angle_list.empty_arguments', mark: 'type_arguments_in_expression.list', code: 1099,
  }],
  ['angle_list.trailing_arguments', {
    id: 'angle_list.trailing_arguments', mark: 'type_arguments_in_expression.list', code: 1009,
  }],
  ['parameter_check.rest_last', {
    id: 'parameter_check.rest_last', mark: 'function_declaration.ordinary', code: 1014,
  }],
  ['parameter_check.rest_comma', {
    id: 'parameter_check.rest_comma', mark: 'function_declaration.ordinary', code: 1013,
  }],
  ['parameter_check.rest_optional', {
    id: 'parameter_check.rest_optional', mark: 'function_declaration.ordinary', code: 1047,
  }],
  ['parameter_check.rest_initializer', {
    id: 'parameter_check.rest_initializer', mark: 'function_declaration.ordinary', code: 1048,
  }],
  ['parameter_check.optional_initializer', {
    id: 'parameter_check.optional_initializer', mark: 'function_declaration.ordinary', code: 1015,
  }],
  ['parameter_check.required_after_optional', {
    id: 'parameter_check.required_after_optional', mark: 'function_declaration.ordinary', code: 1016,
  }],
  ['parameter_check.binding_optional', {
    id: 'parameter_check.binding_optional', mark: 'function_declaration.ordinary', code: 2463,
  }],
  ['parameter_check.bodyless_default', {
    id: 'parameter_check.bodyless_default', mark: 'function_declaration.ordinary', code: 2371,
  }],
  ['receiver_check.placement', {
    id: 'receiver_check.placement', mark: 'parameter_list.parameters', code: 2680,
  }],
  ['receiver_check.constructor', {
    id: 'receiver_check.constructor', mark: 'parameter_list.parameters', code: 2681,
  }],
  ['receiver_check.arrow', {
    id: 'receiver_check.arrow', mark: 'parameter_list.parameters', code: 2730,
  }],
  ['receiver_check.accessor', {
    id: 'receiver_check.accessor', mark: 'parameter_list.parameters', code: 2784,
  }],
  ['accessor_check.type_parameters', {
    id: 'accessor_check.type_parameters', mark: 'get_accessor.getter', code: 1094,
  }],
  ['accessor_check.getter_arity', {
    id: 'accessor_check.getter_arity', mark: 'get_accessor.getter', code: 1054,
  }],
  ['accessor_check.setter_arity', {
    id: 'accessor_check.setter_arity', mark: 'set_accessor.setter', code: 1049,
  }],
  ['accessor_check.setter_return', {
    id: 'accessor_check.setter_return', mark: 'set_accessor.setter', code: 1095,
  }],
  ['accessor_check.setter_rest', {
    id: 'accessor_check.setter_rest', mark: 'set_accessor.setter', code: 1053,
  }],
  ['accessor_check.setter_optional', {
    id: 'accessor_check.setter_optional', mark: 'set_accessor.setter', code: 1051,
  }],
  ['accessor_check.setter_default', {
    id: 'accessor_check.setter_default', mark: 'set_accessor.setter', code: 1052,
  }],
  ['accessor_check.missing_body', {
    id: 'accessor_check.missing_body', mark: 'get_accessor.getter', code: 1005,
  }],
  ['accessor_check.abstract_body', {
    id: 'accessor_check.abstract_body', mark: 'get_accessor.getter', code: 1318,
  }],
  ['accessor_check.constructor_name', {
    id: 'accessor_check.constructor_name', mark: 'get_accessor.getter', code: 1341,
  }],
  ['constructor_check.type_parameters', {
    id: 'constructor_check.type_parameters', mark: 'constructor_declaration.keyword', code: 1092,
  }],
  ['constructor_check.return_type', {
    id: 'constructor_check.return_type', mark: 'constructor_declaration.keyword', code: 1093,
  }],
  ['method_check.object_modifiers', {
    id: 'method_check.object_modifiers', mark: 'property.method', code: 1184,
  }],
  ['method_check.optional', {
    id: 'method_check.optional', mark: 'property.method', code: 1162,
  }],
  ['method_check.definite', {
    id: 'method_check.definite', mark: 'property.method', code: 1255,
  }],
  ['method_check.missing_body', {
    id: 'method_check.missing_body', mark: 'property.method', code: 1005,
  }],
  ['method_check.abstract_body', {
    id: 'method_check.abstract_body', mark: 'class_body.braces', code: 1245,
  }],
  ['method_check.generator_name', {
    id: 'method_check.generator_name', mark: 'class_body.braces', code: 1368,
  }],
  ['generator_check.ambient', {
    id: 'generator_check.ambient', mark: 'class_body.braces', code: 1221,
  }],
  ['generator_check.missing_body', {
    id: 'generator_check.missing_body', mark: 'class_body.braces', code: 1222,
  }],
  ['duplicateJsxAttribute', {
    id: 'duplicate_jsx_attribute.repeated_name', mark: 'jsx_attribute.expression', initial: true,
  }],
  ['control_flow.unbound_break', {
    id: 'control_flow.unbound_break', mark: 'break_statement.jump', code: 1105,
  }],
  ['control_flow.unbound_continue', {
    id: 'control_flow.unbound_continue', mark: 'continue_statement.jump', code: 1104,
  }],
  ['control_flow.cross_function', {
    id: 'control_flow.cross_function', mark: 'break_statement.jump', code: 1107,
  }],
  ['labels.duplicate', {
    id: 'labels.duplicate', mark: 'labelled_statement.label', code: 1114,
  }],
  ['labels.break_target', {
    id: 'labels.break_target', mark: 'break_statement.jump', code: 1116,
  }],
  ['labels.continue_target', {
    id: 'labels.continue_target', mark: 'continue_statement.jump', code: 1115,
  }],
  ['switch.duplicate_default', {
    id: 'switch.duplicate_default', mark: 'switch_statement.switch', code: 1113,
  }],
  ['throw.line_break', {
    id: 'throw.line_break', mark: 'statement.throw', code: 1142, zeroWidth: true,
  }],
  ['control_flow.return_outside', {
    id: 'control_flow.return_outside', mark: 'return_statement.return', code: 1108,
  }],
  ['control_flow.static_return', {
    id: 'control_flow.static_return', mark: 'return_statement.return', code: 18041,
  }],
  ['control_flow.setter_value', {
    id: 'control_flow.setter_value', mark: 'return_statement.return', code: 2408,
  }],
  ['loop_head.multiple_declarations', {
    id: 'loop_head.multiple_declarations', mark: 'for_statement.head', code: 1091,
  }],
  ['loop_head.initializer', {
    id: 'loop_head.initializer', mark: 'for_statement.head', code: 1189,
  }],
  ['loop_head.annotation', {
    id: 'loop_head.annotation', mark: 'for_statement.head', code: 2483,
  }],
  ['loop_head.async_name', {
    id: 'loop_head.async_name', mark: 'for_statement.head', code: 1106,
  }],
  ['loop_head.await_context', {
    id: 'loop_head.await_context', mark: 'for_statement.head', code: 1431,
  }],
  ['loop_head.static_await', {
    id: 'loop_head.static_await', mark: 'for_statement.head', code: 18038,
  }],
  ['loop_head.destructured_in', {
    id: 'loop_head.destructured_in', mark: 'for_statement.head', code: 2491,
  }],
  ['assignment_target.invalid', {
    id: 'assignment_target.invalid', mark: 'expression_statement.value', code: 2364,
  }],
  ['assignment_target.optional', {
    id: 'assignment_target.optional', mark: 'expression_statement.value', code: 2779,
  }],
  ['update_target.invalid', {
    id: 'update_target.invalid', mark: 'expression_statement.value', code: 2357,
  }],
  ['update_target.optional', {
    id: 'update_target.optional', mark: 'expression_statement.value', code: 2777,
  }],
  ['loop_target.invalid', {
    id: 'loop_target.invalid', mark: 'for_statement.head', code: 2487,
  }],
  ['loop_target.optional', {
    id: 'loop_target.optional', mark: 'for_statement.head', code: 2780,
  }],
  ['operator_check.coalescing', {
    id: 'operator_check.coalescing', mark: 'expression_statement.value', code: 5076,
  }],
  ['operator_check.optional_tag', {
    id: 'operator_check.optional_tag', mark: 'tagged_template.literal', code: 1358,
  }],
  ['operator_check.delete_operand', {
    id: 'operator_check.delete_operand', mark: 'unary_expression.delete', code: 2703,
  }],
  ['operator_check.delete_private', {
    id: 'operator_check.delete_private', mark: 'unary_expression.delete', code: 18011,
  }],
  ['meta_check.wrong_name', {
    id: 'meta_check.wrong_name', mark: 'meta_property.new', code: 17012,
  }],
  ['meta_check.defer_call', {
    id: 'meta_check.defer_call', mark: 'meta_property.import', code: 1005, zeroWidth: true,
  }],
  ['meta_check.new_target', {
    id: 'meta_check.new_target', mark: 'meta_property.new', code: 17013,
  }],
  ['super_check.computed', {
    id: 'super_check.computed', mark: 'class_declaration.class', code: 2466,
  }],
  ['super_check.call', {
    id: 'super_check.call', mark: 'super_keyword.token', code: 2337,
  }],
  ['super_check.member', {
    id: 'super_check.member', mark: 'super_keyword.token', code: 2660,
  }],
  ['super_check.base', {
    id: 'super_check.base', mark: 'super_keyword.token', code: 2335,
  }],
  ['tuple_check.required', {
    id: 'tuple_check.required', mark: 'tuple_type.brackets', code: 1257,
  }],
  ['tuple_check.repeated_rest', {
    id: 'tuple_check.repeated_rest', mark: 'tuple_type.brackets', code: 1265,
  }],
  ['tuple_check.optional_after_rest', {
    id: 'tuple_check.optional_after_rest', mark: 'tuple_type.brackets', code: 1266,
  }],
  ['tuple_check.optional_rest', {
    id: 'tuple_check.optional_rest', mark: 'tuple_type.brackets', code: 5085,
  }],
  ['tuple_check.trailing_optional', {
    id: 'tuple_check.trailing_optional', mark: 'tuple_type.brackets', code: 5086,
  }],
  ['tuple_check.misplaced_rest', {
    id: 'tuple_check.misplaced_rest', mark: 'tuple_type.brackets', code: 5087,
  }],
  ['index_check.modifier', { id: 'index_check.modifier', mark: 'type_member.modifiers', code: 1071 }],
  ['index_check.arity', { id: 'index_check.arity', mark: 'index_signature.brackets', code: 1096 }],
  ['index_check.trailing_comma', {
    id: 'index_check.trailing_comma', mark: 'index_signature.brackets', code: 1025,
  }],
  ['index_check.rest', { id: 'index_check.rest', mark: 'index_signature.brackets', code: 1017 }],
  ['index_check.parameter_modifier', {
    id: 'index_check.parameter_modifier', mark: 'index_signature.brackets', code: 1018,
  }],
  ['index_check.optional', { id: 'index_check.optional', mark: 'index_signature.brackets', code: 1019 }],
  ['index_check.initializer', {
    id: 'index_check.initializer', mark: 'index_signature.brackets', code: 1020,
  }],
  ['index_check.untyped', { id: 'index_check.untyped', mark: 'index_signature.brackets', code: 1022 }],
  ['index_check.result', { id: 'index_check.result', mark: 'index_signature.brackets', code: 1021 }],
  ['jsdoc_type_check.documentation_only', {
    id: 'jsdoc_type_check.documentation_only', mark: 'variable_declaration.binding', code: 8020,
  }],
  ['jsdoc_type_check.prefix', {
    id: 'jsdoc_type_check.prefix', mark: 'variable_declaration.binding', code: 17020,
  }],
  ['jsdoc_type_check.postfix', {
    id: 'jsdoc_type_check.postfix', mark: 'variable_declaration.binding', code: 17019,
  }],
  ['jsdoc_type_check.dotted_arguments', {
    id: 'jsdoc_type_check.dotted_arguments', mark: 'variable_declaration.binding', code: 8020,
  }],
  ['enum_member_check.private_name', {
    id: 'enum_member_check.private_name', mark: 'enum_member.named', code: 18024,
  }],
  ['duplicate_jsx_attribute.repeated_name', {
    id: 'duplicate_jsx_attribute.repeated_name', mark: 'jsx_attributes.list', code: 17001,
  }],
  ['jsx_check.empty_attribute', {
    id: 'jsx_check.empty_attribute', mark: 'jsx_attribute.value', code: 17000,
  }],
  ['jsx_check.comma_expression', {
    id: 'jsx_check.comma_expression', mark: 'jsx_expression.container', code: 18007,
  }],
  ['angle_check.assertion', {
    id: 'angle_check.assertion', mark: 'type_assertion.angle', code: 7059,
  }],
  ['angle_check.arrow', {
    id: 'angle_check.arrow', mark: 'arrow_function.generic', code: 7060,
  }],
  ['parameter_default.await', {
    id: 'parameter_default.await', mark: 'await_expression.operand', code: 2524,
  }],
  ['parameter_default.yield', {
    id: 'parameter_default.yield', mark: 'yield_expression.value', code: 2523,
  }],
  ['await_check.context', {
    id: 'await_check.context', mark: 'await_expression.operand', code: 1308,
  }],
  ['await_check.static', {
    id: 'await_check.static', mark: 'await_expression.operand', code: 18037,
  }],
  ['await_check.script', {
    id: 'await_check.script', mark: 'await_expression.operand', code: 1375,
  }],
  ['yield_check.context', {
    id: 'yield_check.context', mark: 'yield_expression.value', code: 1163,
  }],
  ['parameter_property.owner', {
    id: 'parameter_property.owner', mark: 'parameter_list.parameters', code: 2369,
  }],
  ['parameter_property.name', {
    id: 'parameter_property.name', mark: 'parameter_list.parameters', code: 2398,
  }],
  ['parameter_property.pattern', {
    id: 'parameter_property.pattern', mark: 'parameter_list.parameters', code: 1187,
  }],
  ['parameter_property.rest', {
    id: 'parameter_property.rest', mark: 'parameter_list.parameters', code: 1317,
  }],
  ['rest_pattern.last', {
    id: 'rest_pattern.last', mark: 'array_binding_pattern.brackets', code: 2462,
  }],
  ['rest_pattern.comma', {
    id: 'rest_pattern.comma', mark: 'object_binding_pattern.braces', code: 1013,
  }],
  ['rest_pattern.renamed', {
    id: 'rest_pattern.renamed', mark: 'object_binding_pattern.braces', code: 2566,
  }],
  ['rest_pattern.initializer', {
    id: 'rest_pattern.initializer', mark: 'array_binding_pattern.brackets', code: 1186,
  }],
  ['spread_pattern.last_array', {
    id: 'spread_pattern.last_array', mark: 'array_literal.brackets', code: 2462,
  }],
  ['spread_pattern.last_object', {
    id: 'spread_pattern.last_object', mark: 'object_literal.braces', code: 2462,
  }],
  ['spread_pattern.initializer', {
    id: 'spread_pattern.initializer', mark: 'array_literal.brackets', code: 1186,
  }],
  ['spread_pattern.nested', {
    id: 'spread_pattern.nested', mark: 'object_literal.braces', code: 2501,
  }],
  ['spread_pattern.target', {
    id: 'spread_pattern.target', mark: 'object_literal.braces', code: 2701,
  }],
  ['spread_pattern.optional', {
    id: 'spread_pattern.optional', mark: 'object_literal.braces', code: 2778,
  }],
  ['variable_context.unblocked', {
    id: 'variable_context.unblocked', mark: 'if_statement.then', code: 1156,
  }],
  ['variable_context.resource_modifiers', {
    id: 'variable_context.resource_modifiers', mark: 'exported_declaration.named', code: 1491,
  }],
  ['variable_context.await_using', {
    id: 'variable_context.await_using', mark: 'declaration_list.await_using', code: 2853,
  }],
  ['variable_context.static_resource', {
    id: 'variable_context.static_resource', mark: 'static_block.block', code: 18054,
  }],
  ['variable_list.empty', {
    id: 'variable_list.empty', mark: 'statement.variable', code: 1123, zeroWidth: true,
  }],
  ['variable_list.trailing_comma', {
    id: 'variable_list.trailing_comma', mark: 'statement.variable', code: 1009,
  }],
  ['variable_list.resource_in', {
    id: 'variable_list.resource_in', mark: 'for_statement.head', code: 1493,
  }],
  ['variable_list.ambient_resource', {
    id: 'variable_list.ambient_resource', mark: 'module_block.braces', code: 1545,
  }],
  ['variable_list.case_resource', {
    id: 'variable_list.case_resource', mark: 'case_block.braces', code: 1547,
  }],
  ['variable_binding.missing_initializer', {
    id: 'variable_binding.missing_initializer', mark: 'declaration_list.const', code: 1155,
  }],
  ['variable_binding.destructuring', {
    id: 'variable_binding.destructuring', mark: 'declaration_list.let', code: 1182,
  }],
  ['variable_binding.resource_pattern', {
    id: 'variable_binding.resource_pattern', mark: 'declaration_list.using', code: 1492,
  }],
  ['variable_binding.definite_initializer', {
    id: 'variable_binding.definite_initializer', mark: 'declaration_list.let', code: 1263,
  }],
  ['variable_binding.definite_type', {
    id: 'variable_binding.definite_type', mark: 'declaration_list.let', code: 1264,
  }],
  ['variable_binding.definite_context', {
    id: 'variable_binding.definite_context', mark: 'declaration_list.let', code: 1255,
  }],
  ['variable_binding.let_name', {
    id: 'variable_binding.let_name', mark: 'declaration_list.const', code: 2480,
  }],
  ['private_check.constructor', {
    id: 'private_check.constructor', mark: 'class_body.braces', code: 18012,
  }],
  ['private_check.outside_class', {
    id: 'private_check.outside_class', mark: 'expression.assignment', code: 18016,
  }],
  ['private_check.position', {
    id: 'private_check.position', mark: 'class_body.braces', code: 1451,
  }],
  ['ambient_check.declare', {
    id: 'ambient_check.declare', mark: 'class_declaration.class', code: 1046,
  }],
  ['ambient_check.implementation', {
    id: 'ambient_check.implementation', mark: 'function_declaration.ordinary', code: 1183,
  }],
  ['ambient_check.statement', {
    id: 'ambient_check.statement', mark: 'module_block.braces', code: 1036,
  }],
  ['ambient_check.initializer', {
    id: 'ambient_check.initializer', mark: 'variable_declaration.binding', code: 1039,
  }],
  ['ambient_check.constant', {
    id: 'ambient_check.constant', mark: 'variable_statement.const', code: 1254,
  }],
  ['ambient_check.redundant', {
    id: 'ambient_check.redundant', mark: 'module_block.braces', code: 1038,
  }],
  ['ambient_check.assignment', {
    id: 'ambient_check.assignment', mark: 'export_assignment.equals', code: 2714,
  }],
  ['import_argument.module', {
    id: 'import_argument.module', mark: 'import_declaration.clause', code: 1141,
  }],
  ['import_argument.type', {
    id: 'import_argument.type', mark: 'import_type.plain', code: 1141,
  }],
  ['import_argument.call_type', {
    id: 'import_argument.call_type', mark: 'expression_statement.value', code: 1326,
  }],
  ['import_argument.arity', {
    id: 'import_argument.arity', mark: 'expression_statement.value', code: 1450,
  }],
  ['import_argument.spread', {
    id: 'import_argument.spread', mark: 'expression_statement.value', code: 1325,
  }],
  ['import_clause_check.type_default', {
    id: 'import_clause_check.type_default', mark: 'import_declaration.clause', code: 1363,
  }],
  ['import_clause_check.defer_default', {
    id: 'import_clause_check.defer_default', mark: 'import_declaration.clause', code: 18058,
  }],
  ['import_clause_check.defer_named', {
    id: 'import_clause_check.defer_named', mark: 'import_clause.defer', code: 18059,
  }],
  ['import_clause_check.type_import', {
    id: 'import_clause_check.type_import', mark: 'import_clause.type', code: 2206,
  }],
  ['import_clause_check.type_export', {
    id: 'import_clause_check.type_export', mark: 'export_specifier.type', code: 2207,
  }],
  ['import_clause_check.type_alias', {
    id: 'import_clause_check.type_alias', mark: 'import_equals_declaration.type', code: 1392,
  }],
  ['import_clause_check.string_export', {
    id: 'import_clause_check.string_export', mark: 'export_specifier.alias', code: 1003,
  }],
  ['import_clause_check.declare', {
    id: 'import_clause_check.declare', mark: 'statement.declaration', code: 1079,
  }],
  ['dynamic_name.enum_member', {
    id: 'dynamic_name.enum_member', mark: 'statement.declaration', code: 1164,
  }],
  ['dynamic_name.class_field', {
    id: 'dynamic_name.class_field', mark: 'statement.declaration', code: 1166,
  }],
  ['dynamic_name.interface_member', {
    id: 'dynamic_name.interface_member', mark: 'statement.declaration', code: 1169,
  }],
  ['dynamic_name.type_member', {
    id: 'dynamic_name.type_member', mark: 'statement.declaration', code: 1170,
  }],
  ['dynamic_name.ambient_method', {
    id: 'dynamic_name.ambient_method', mark: 'statement.declaration', code: 1165,
  }],
  ['dynamic_name.overload', {
    id: 'dynamic_name.overload', mark: 'statement.declaration', code: 1168,
  }],
  ['form_check.import_modifier', {
    id: 'form_check.import_modifier', mark: 'statement.declaration', code: 1191,
  }],
  ['form_check.assignment_modifier', {
    id: 'form_check.assignment_modifier', mark: 'statement.declaration', code: 1120,
  }],
  ['form_check.object_accessor', {
    id: 'form_check.object_accessor', mark: 'expression_statement.value', code: 1042,
  }],
  ['form_check.type_accessor', {
    id: 'form_check.type_accessor', mark: 'statement.declaration', code: 1183,
  }],
  ['form_check.unblocked_type', {
    id: 'form_check.unblocked_type', mark: 'statement.declaration', code: 1156,
  }],
  ['form_check.arrow_line_break', {
    id: 'form_check.arrow_line_break', mark: 'variable_statement.var', code: 1200,
  }],
  ['form_check.empty_branch', {
    id: 'form_check.empty_branch', mark: 'statement.if', code: 1313,
  }],
  ['form_check.catch_initializer', {
    id: 'form_check.catch_initializer', mark: 'try_statement.try', code: 1197,
  }],
  ['form_check.unnamed_class', {
    id: 'form_check.unnamed_class', mark: 'statement.declaration', code: 1211,
  }],
  ['form_check.const_assertion', {
    id: 'form_check.const_assertion', mark: 'expression_statement.value', code: 1355,
  }],
  ['form_check.private_property', {
    id: 'form_check.private_property', mark: 'statement.declaration', code: 18016,
  }],
  ['form_check.private_method', {
    id: 'form_check.private_method', mark: 'statement.declaration', code: 18016,
  }],
  ['member_modifier.constant', {
    id: 'member_modifier.constant', mark: 'property_declaration.field', code: 1248,
  }],
  ['member_modifier.readonly', {
    id: 'member_modifier.readonly', mark: 'class_body.braces', code: 1024,
  }],
  ['member_modifier.accessor', {
    id: 'member_modifier.accessor', mark: 'modifier.accessor', code: 1275,
  }],
  ['member_modifier.abstract', {
    id: 'member_modifier.abstract', mark: 'modifier.abstract', code: 1242,
  }],
  ['member_modifier.type_member', {
    id: 'member_modifier.type_member', mark: 'type_member.modifiers', code: 1070,
  }],
  ['member_modifier.class_member', {
    id: 'member_modifier.class_member', mark: 'modifier.export', code: 1031,
  }],
  ['member_modifier.module_member', {
    id: 'member_modifier.module_member', mark: 'modifier_list.keywords', code: 1044,
  }],
  ['modifier_check.illegal', {
    id: 'modifier_check.illegal', mark: 'block.braces', code: 1184,
  }],
  ['modifier_check.duplicate', {
    id: 'modifier_check.duplicate', mark: 'modifier.readonly', code: 1030,
  }],
  ['modifier_check.visibility', {
    id: 'modifier_check.visibility', mark: 'modifier.private', code: 1028,
  }],
  ['modifier_check.order', {
    id: 'modifier_check.order', mark: 'modifier.public', code: 1029,
  }],
  ['modifier_check.conflict', {
    id: 'modifier_check.conflict', mark: 'modifier_list.keywords', code: 1243,
  }],
  ['modifier_check.namespace_default', {
    id: 'modifier_check.namespace_default', mark: 'module_block.braces', code: 1319,
  }],
  ['modifier_check.abstract_owner', {
    id: 'modifier_check.abstract_owner', mark: 'modifier.abstract', code: 1244,
  }],
  ['modifier_check.private_visibility', {
    id: 'modifier_check.private_visibility', mark: 'class_body.braces', code: 18010,
  }],
  ['modifier_check.private_modifier', {
    id: 'modifier_check.private_modifier', mark: 'class_body.braces', code: 18019,
  }],
  ['modifier_check.async_owner', {
    id: 'modifier_check.async_owner', mark: 'class_body.braces', code: 1042,
  }],
  ['modifier_check.async_ambient', {
    id: 'modifier_check.async_ambient', mark: 'class_body.braces', code: 1040,
  }],
  ['modifier_check.constructor', {
    id: 'modifier_check.constructor', mark: 'class_body.braces', code: 1089,
  }],
  ['modifier_check.parameter', {
    id: 'modifier_check.parameter', mark: 'parameter_list.parameters', code: 1090,
  }],
  ['namespace_check.external_import', {
    id: 'namespace_check.external_import', mark: 'import_declaration.side_effect', code: 1147,
  }],
  ['namespace_check.reexport', {
    id: 'namespace_check.reexport', mark: 'export_declaration.star', code: 1194,
  }],
  ['namespace_check.local_export', {
    id: 'namespace_check.local_export', mark: 'export_declaration.named', code: 1194,
  }],
  ['namespace_check.assignment', {
    id: 'namespace_check.assignment', mark: 'export_assignment.equals', code: 1063,
  }],
  ['namespace_check.default', {
    id: 'namespace_check.default', mark: 'export_default.expression', code: 1319,
  }],
  ['namespace_check.nested', {
    id: 'namespace_check.nested', mark: 'module_block.braces', code: 1316,
  }],
  ['namespace_check.script', {
    id: 'namespace_check.script', mark: 'statement.declaration', code: 1314,
  }],
  ['namespace_check.declaration', {
    id: 'namespace_check.declaration', mark: 'statement.declaration', code: 1315,
  }],
  ['module_placement.import', {
    id: 'module_placement.import', mark: 'import_declaration.side_effect', code: 1232,
  }],
  ['module_placement.export', {
    id: 'module_placement.export', mark: 'export_declaration.named', code: 1233,
  }],
  ['module_placement.assignment', {
    id: 'module_placement.assignment', mark: 'export_assignment.equals', code: 1231,
  }],
  ['module_placement.default', {
    id: 'module_placement.default', mark: 'export_default.expression', code: 1258,
  }],
  ['module_placement.namespace', {
    id: 'module_placement.namespace', mark: 'module_declaration.named', code: 1235,
  }],
  ['module_placement.module', {
    id: 'module_placement.module', mark: 'module_declaration.ambient', code: 1234,
  }],
  ['module_placement.keyword', {
    id: 'module_placement.keyword', mark: 'module_declaration.named', code: 1540,
  }],
  ['directives.non_simple_parameter', {
    id: 'directives.non_simple_parameter', mark: 'parameter_list.parameters', code: 1346,
  }],
  ['directives.directive_statement', {
    id: 'directives.directive_statement', mark: 'expression_statement.value', code: 1347,
    after: 'directives.non_simple_parameter',
  }],
  ['strict_names.reserved', {
    id: 'strict_names.reserved', mark: 'binding_identifier.name', code: 1212,
  }],
  ['strict_names.contextual', {
    id: 'strict_names.contextual', mark: 'binding_identifier.name', code: 1262,
  }],
  ['strict_names.restricted', {
    id: 'strict_names.restricted', mark: 'binding_identifier.name', code: 1100,
  }],
  ['strict_names.with_statement', {
    id: 'strict_names.with_statement', mark: 'with_statement.body', code: 1101,
  }],
  ['strict_names.delete_identifier', {
    id: 'strict_names.delete_identifier', mark: 'expression_statement.value', code: 1102,
  }],
  ['strict_names.labelled_declaration', {
    id: 'strict_names.labelled_declaration', mark: 'label_identifier.name', code: 1344,
  }],
  ['class_private.static_instance', {
    id: 'class_private.static_instance', mark: 'private_name.hash', code: 2804,
  }],
  ['class_private.duplicate', {
    id: 'class_private.duplicate', mark: 'private_name.hash', code: 2300,
  }],
  ['field_check.constructor_name', {
    id: 'field_check.constructor_name', mark: 'class_body.braces', code: 18006,
  }],
  ['field_check.optional_accessor', {
    id: 'field_check.optional_accessor', mark: 'auto_accessor.accessor', code: 1276,
  }],
  ['field_check.interface_initializer', {
    id: 'field_check.interface_initializer', mark: 'named_signature.property', code: 1246,
  }],
  ['field_check.type_initializer', {
    id: 'field_check.type_initializer', mark: 'named_signature.property', code: 1247,
  }],
  ['field_check.definite_initializer', {
    id: 'field_check.definite_initializer', mark: 'property_declaration.field', code: 1263,
  }],
  ['field_check.definite_type', {
    id: 'field_check.definite_type', mark: 'definite_assignment.bang', code: 1264,
  }],
  ['field_check.definite_context', {
    id: 'field_check.definite_context', mark: 'property_declaration.field', code: 1255,
  }],
  ['field_check.abstract_initializer', {
    id: 'field_check.abstract_initializer', mark: 'property_identifier.name', code: 1267,
  }],
  ['ambient_module_check.quoted', {
    id: 'ambient_module_check.quoted', mark: 'ambient_module.quoted', code: 1035,
  }],
  ['ambient_module_check.global', {
    id: 'ambient_module_check.global', mark: 'global_augmentation.global', code: 2670,
  }],
  ['ambient_module_check.augmentation', {
    id: 'ambient_module_check.augmentation', mark: 'global_augmentation.global', code: 2669,
  }],
  ['ambient_module_check.relative', {
    id: 'ambient_module_check.relative', mark: 'ambient_module.quoted', code: 2436,
  }],
  ['ambient_module_check.nested', {
    id: 'ambient_module_check.nested', mark: 'module_block.braces', code: 2435,
  }],
  ['ambient_module_check.exported', {
    id: 'ambient_module_check.exported', mark: 'modifier_list.keywords', code: 2668,
  }],
  ['ambient_module_check.pattern', {
    id: 'ambient_module_check.pattern', mark: 'ambient_module.quoted', code: 5061,
  }],
  ['ambient_module_check.relative_reference', {
    id: 'ambient_module_check.relative_reference', mark: 'import_declaration.side_effect', code: 2439,
  }],
  ['ambient_module_check.augmentation_import', {
    id: 'ambient_module_check.augmentation_import', mark: 'import_declaration.side_effect', code: 2667,
  }],
  ['ambient_module_check.augmentation_export', {
    id: 'ambient_module_check.augmentation_export', mark: 'export_declaration.named', code: 2666,
  }],
  ['attribute_check.string', {
    id: 'attribute_check.string', mark: 'attribute_entry.name', code: 2858,
  }],
  ['attribute_check.count', {
    id: 'attribute_check.count', mark: 'import_type_attributes.options', code: 1464,
  }],
  ['attribute_check.key', {
    id: 'attribute_check.key', mark: 'import_type_attributes.options', code: 1463,
  }],
  ['attribute_check.mode', {
    id: 'attribute_check.mode', mark: 'import_type_attributes.options', code: 1453,
  }],
  ['attribute_check.type_only', {
    id: 'attribute_check.type_only', mark: 'module_attributes.with', code: 2857,
  }],
  ['attribute_check.value_only', {
    id: 'attribute_check.value_only', mark: 'module_attributes.with', code: 1454,
  }],
  ['attribute_check.obsolete', {
    id: 'attribute_check.obsolete', mark: 'import_declaration.side_effect', code: 2880,
  }],
  ['object_check.cover_default', {
    id: 'object_check.cover_default', mark: 'property.default', code: 1312,
  }],
  ['object_check.duplicate_data', {
    id: 'object_check.duplicate_data', mark: 'property.assignment', code: 1117,
  }],
  ['object_check.duplicate_method', {
    id: 'object_check.duplicate_method', mark: 'property.method', code: 2300,
  }],
  ['object_check.duplicate_accessor', {
    id: 'object_check.duplicate_accessor', mark: 'property.getter', code: 1118,
  }],
  ['object_check.conflict', {
    id: 'object_check.conflict', mark: 'property.getter', code: 1119,
  }],
  ['object_check.optional', {
    id: 'object_check.optional', mark: 'property.assignment', code: 1162,
  }],
  ['object_check.definite', {
    id: 'object_check.definite', mark: 'property_list.list', code: 1255,
  }],
  ['object_check.private_name', {
    id: 'object_check.private_name', mark: 'property.assignment', code: 18016,
  }],
  ['object_check.bigint_name', {
    id: 'object_check.bigint_name', mark: 'property.assignment', code: 1539,
  }],
  ['object_check.computed_comma', {
    id: 'object_check.computed_comma', mark: 'computed_name.brackets', code: 1171,
  }],
  ['class_member_check.prototype', {
    id: 'class_member_check.prototype', mark: 'class_element.property', code: 2699,
  }],
  ['class_member_check.accessor_abstract', {
    id: 'class_member_check.accessor_abstract', mark: 'property_identifier.name', code: 2676,
  }],
  ['class_member_check.accessor_visibility', {
    id: 'class_member_check.accessor_visibility', mark: 'property_identifier.name', code: 2808,
  }],
  ['overload_check.visibility', {
    id: 'overload_check.visibility', mark: 'class_element.method', code: 2385,
  }],
  ['overload_check.optional', {
    id: 'overload_check.optional', mark: 'class_element.method', code: 2386,
  }],
  ['overload_check.abstract', {
    id: 'overload_check.abstract', mark: 'class_element.method', code: 2512,
  }],
  ['overload_check.static', {
    id: 'overload_check.static', mark: 'class_element.method', code: 2387,
  }],
  ['overload_check.name', {
    id: 'overload_check.name', mark: 'function_declaration.ordinary', code: 2389,
  }],
  ['overload_check.constructor', {
    id: 'overload_check.constructor', mark: 'class_element.constructor', code: 2390,
  }],
  ['overload_check.missing', {
    id: 'overload_check.missing', mark: 'function_declaration.ordinary', code: 2391,
  }],
  ['overload_check.consecutive', {
    id: 'overload_check.consecutive', mark: 'class_element.method', code: 2516,
  }],
  ['overload_check.multiple_constructors', {
    id: 'overload_check.multiple_constructors', mark: 'class_element.constructor', code: 2392,
  }],
  ['overload_check.multiple_functions', {
    id: 'overload_check.multiple_functions', mark: 'function_declaration.ordinary', code: 2393,
  }],
  ['overload_check.export', {
    id: 'overload_check.export', mark: 'function_declaration.ordinary', code: 2383,
  }],
  ['overload_check.ambient', {
    id: 'overload_check.ambient', mark: 'function_declaration.ordinary', code: 2384,
  }],
  ['regex_pattern.order', {
    id: 'regex_pattern.order', mark: 'literal.regex', code: 1506,
  }],
  ['regex_pattern.expected', {
    id: 'regex_pattern.expected', mark: 'literal.regex', code: 1005, zeroWidth: true,
  }],
  ['regex_pattern.unexpected', {
    id: 'regex_pattern.unexpected', mark: 'literal.regex', code: 1508,
  }],
  ['regex_pattern.minimum', {
    id: 'regex_pattern.minimum', mark: 'literal.regex', code: 1505, zeroWidth: true,
  }],
  ['regex_pattern.repeat', {
    id: 'regex_pattern.repeat', mark: 'literal.regex', code: 1507,
  }],
  ['regex_flag.unknown', {
    id: 'regex_flag.unknown', mark: 'literal.regex', code: 1499,
  }],
  ['regex_flag.duplicate', {
    id: 'regex_flag.duplicate', mark: 'literal.regex', code: 1500,
  }],
  ['regex_flag.conflict', {
    id: 'regex_flag.conflict', mark: 'literal.regex', code: 1502,
  }],
  ['regex_flag.toggle', {
    id: 'regex_flag.toggle', mark: 'literal.regex', code: 1509,
  }],
  ['regex_flag.minus', {
    id: 'regex_flag.minus', mark: 'literal.regex', code: 1504,
  }],
  ['regex_group.name', {
    id: 'regex_group.name', mark: 'literal.regex', code: 1514, zeroWidth: true,
  }],
  ['regex_group.duplicate_name', {
    id: 'regex_group.duplicate_name', mark: 'literal.regex', code: 1515,
  }],
  ['regex_group.reference', {
    id: 'regex_group.reference', mark: 'literal.regex', code: 1510,
  }],
  ['regex_group.unknown_name', {
    id: 'regex_group.unknown_name', mark: 'literal.regex', code: 1532,
  }],
  ['regex_group.unknown_index', {
    id: 'regex_group.unknown_index', mark: 'literal.regex', code: 1533,
  }],
  ['regex_group.no_capture', {
    id: 'regex_group.no_capture', mark: 'literal.regex', code: 1534,
  }],
  ['regex_escape.control', {
    id: 'regex_escape.control', mark: 'literal.regex', code: 1512,
  }],
  ['regex_escape.identity', {
    id: 'regex_escape.identity', mark: 'literal.regex', code: 1535,
  }],
  ['regex_escape.octal', {
    id: 'regex_escape.octal', mark: 'literal.regex', code: 1487,
  }],
  ['regex_escape.class_octal', {
    id: 'regex_escape.class_octal', mark: 'literal.regex', code: 1536,
  }],
  ['regex_escape.class_decimal', {
    id: 'regex_escape.class_decimal', mark: 'literal.regex', code: 1537,
  }],
  ['regex_escape.unicode', {
    id: 'regex_escape.unicode', mark: 'literal.regex', code: 1538,
  }],
  ['regex_escape.hex', {
    id: 'regex_escape.hex', mark: 'literal.regex', code: 1125, zeroWidth: true,
  }],
  ['regex_escape.end', {
    id: 'regex_escape.end', mark: 'literal.regex', code: 1126, zeroWidth: true,
  }],
  ['regex_escape.scalar', {
    id: 'regex_escape.scalar', mark: 'literal.regex', code: 1198,
  }],
  ['regex_escape.brace', {
    id: 'regex_escape.brace', mark: 'literal.regex', code: 1199, zeroWidth: true,
  }],
  ['regex_class.endpoint', {
    id: 'regex_class.endpoint', mark: 'literal.regex', code: 1516,
  }],
  ['regex_class.reversed', {
    id: 'regex_class.reversed', mark: 'literal.regex', code: 1517,
  }],
  ['regex_class.complement', {
    id: 'regex_class.complement', mark: 'literal.regex', code: 1518,
  }],
  ['regex_class.mixed', {
    id: 'regex_class.mixed', mark: 'literal.regex', code: 1519,
  }],
  ['regex_class.operand', {
    id: 'regex_class.operand', mark: 'literal.regex', code: 1520, zeroWidth: true,
  }],
  ['regex_class.string_atom', {
    id: 'regex_class.string_atom', mark: 'literal.regex', code: 1511,
  }],
  ['regex_class.string_brace', {
    id: 'regex_class.string_brace', mark: 'literal.regex', code: 1521,
  }],
  ['regex_class.reserved', {
    id: 'regex_class.reserved', mark: 'literal.regex', code: 1522,
  }],
  ['regex_property.name_missing', {
    id: 'regex_property.name_missing', mark: 'literal.regex', code: 1523, zeroWidth: true,
  }],
  ['regex_property.name_invalid', {
    id: 'regex_property.name_invalid', mark: 'literal.regex', code: 1524,
  }],
  ['regex_property.value_missing', {
    id: 'regex_property.value_missing', mark: 'literal.regex', code: 1525, zeroWidth: true,
  }],
  ['regex_property.value_invalid', {
    id: 'regex_property.value_invalid', mark: 'literal.regex', code: 1526,
  }],
  ['regex_property.lone_missing', {
    id: 'regex_property.lone_missing', mark: 'literal.regex', code: 1527, zeroWidth: true,
  }],
  ['regex_property.strings', {
    id: 'regex_property.strings', mark: 'literal.regex', code: 1528,
  }],
  ['regex_property.lone_invalid', {
    id: 'regex_property.lone_invalid', mark: 'literal.regex', code: 1529,
  }],
  ['regex_property.mode', {
    id: 'regex_property.mode', mark: 'literal.regex', code: 1530,
  }],
  ['regex_property.braces', {
    id: 'regex_property.braces', mark: 'literal.regex', code: 1531,
  }],
])

const initialChecks = new Set([...checks.values()].filter(x => x.initial).map(x => x.id))
const repeated = 'duplicate_jsx_attribute.repeated_name'

export function activeChecks(registered, proofs = '') {
  const marker = ['-', 'seedbed_typescript.check.attribute.attribute_problem_spec',
    'Proofs.TypeScript.Parser.FullCheckActive', 'seedbed_typescript.coverage.attribute_problem'].join('\t')
  const capable = proofs.split('\n').includes(marker)
  assert.equal(registered.has('jsx_check.empty_attribute'), capable, 'Full JSX attribute witness mismatch')
  if (capable) assert.ok(registered.has(repeated), 'Missing initial JSX check')
  return [...registered.keys()].filter(id => !initialChecks.has(id) || (id === repeated && capable))
}

export function implementedChecks(modes, ledger) {
  const lines = ledger.trimEnd().split('\n')
  assert.equal(lines.shift(), 'id\tfunction')
  const active = new Map()
  for (const row of lines) {
    const [id, fn, ...tail] = row.split('\t')
    if (!modes.has(id)) continue
    assert.equal(tail.length, 0, row)
    assert.match(fn, /^seedbed_typescript\.check\./, id)
    const rule = id.split('.')[0]
    const names = [`check_${rule}`, `check_${rule.replace(/_check$/, '')}s`]
    if (rule.startsWith('regex_')) names.push('check_regex')
    assert.ok(names.includes(fn.split('.').at(-1)), `Mismatched function for ${id}`)
    assert.ok(!active.has(id), `Duplicate check in registry: ${id}`)
    active.set(id, modes.get(id))
  }
  return active
}

export function checkCases(table, sources, alternatives, only, checkModes, enabled = activeChecks(checkModes)) {
  const lines = table.split('\n')
  assert.equal(lines.shift(), 'path\tmode\talternative\tcheck\texpected')
  assert.equal(lines.pop(), '', 'Missing final newline in cases.tsv')
  const unseen = new Set(sources.keys())
  const outcomes = new Set()
  const files = []
  for (const line of lines) {
    const fields = line.split('\t')
    assert.equal(fields.length, 5, line)
    const [path, mode, alternative, check, expected] = fields
    assert.ok(unseen.delete(path), `Missing or duplicate fixture ${path}`)
    const bytes = sources.get(path)
    const include = selected(path, only)
    assert.equal(mode, path.endsWith('.tsx') ? 'tsx' : 'ts', line)
    assert.ok(alternatives.get(alternative)?.includes(mode), line)
    const entry = checks.get(check)
    assert.ok(entry && checkModes.get(entry.id)?.includes(mode), line)
    if (!entry.initial) assert.ok(enabled.includes(entry.id), 'Inactive full check ' + entry.id)
    assert.equal(fixture.exec(path)[2], entry.id.split('.')[0], line)
    assert.equal(alternative, entry.mark, line)
    if (expected !== 'pass') {
      const bounds = expected.split(':')
      assert.equal(bounds.length, 2, line)
      const start = offset(bounds[0], bytes)
      const stop = offset(bounds[1], bytes)
      assert.ok(start < stop || (entry.zeroWidth && start === stop), line)
    }
    const scope = entry.initial ? 'initial/' : ''
    outcomes.add(`${scope}${entry.id}:${mode}:${expected === 'pass' ? 'pass' : 'fail'}`)
    if (include) files.push({ path, mode, alternative, check, expected, bytes })
  }
  assert.equal(unseen.size, 0, `Unlisted check fixtures ${[...unseen].join(', ')}`)
  for (const [id, modes] of checkModes) {
    const scopes = initialChecks.has(id) ? ['initial/'] : []
    if (enabled.includes(id)) scopes.push('')
    assert.ok(scopes.length, 'Missing pair for ' + id)
    for (const scope of scopes) for (const mode of modes) {
      const key = `${scope}${id}:${mode}`
      assert.ok(outcomes.has(`${key}:pass`) && outcomes.has(`${key}:fail`), `Missing pair for ${key}`)
    }
  }
  assert.ok(files.length, `Empty check selection ${only}`)
  return files.sort((a, b) => a.path < b.path ? -1 : 1)
}

export function suiteCases(suite, stage = 'initial') {
  const directory = join(root, 'resources', suite)
  const sources = new Map()
  for (const path of suitePaths(directory)) {
    if (path !== 'cases.tsv') sources.set(path, readFileSync(join(directory, path)))
  }
  return { table: readFileSync(join(directory, 'cases.tsv'), 'utf8'), sources, alternatives: inventory(stage) }
}

export function checkFixtures(only) {
  const { table, sources } = suiteCases('checks')
  const alternatives = inventory('initial', 'full')
  const ledger = readFileSync(join(root, 'grammar/implementations.tsv'), 'utf8')
  const modes = implementedChecks(inventory('check'), ledger)
  const proofs = readFileSync(join(root, 'grammar/theorems.txt'), 'utf8')
  const enabled = activeChecks(modes, proofs)
  const files = checkCases(table, sources, alternatives, only, modes, enabled)
  return { files, alternatives, enabled }
}

export function limitCases(table, sources, alternatives, only = '') {
  const lines = table.split('\n')
  assert.equal(lines.shift(), 'pass\texhausted\tmode\talternative\tcount')
  assert.equal(lines.pop(), '', 'Missing final newline in cases.tsv')
  const unseen = new Set(sources.keys())
  const files = []
  for (const line of lines) {
    const fields = line.split('\t')
    assert.equal(fields.length, 5, line)
    const [pass, exhausted, mode, alternative, text] = fields
    assert.ok(alternatives.get(alternative)?.includes(mode), line)
    assert.match(text, /^[1-9][0-9]*$/)
    const count = Number(text)
    assert.ok(Number.isSafeInteger(count + 1), line)
    const paths = [pass, exhausted]
    const [first, second] = paths.map(path => selected(path, only))
    const [, group, rule, , suffix] = fixture.exec(pass)
    const [, otherGroup, otherRule, , otherSuffix] = fixture.exec(exhausted)
    assert.equal(rule, alternative.split('.')[0], line)
    assert.equal(mode, suffix === 'tsx' ? 'tsx' : 'ts', line)
    assert.deepEqual([otherGroup, otherRule, otherSuffix], [group, rule, suffix], line)
    const pair = paths.map((path, i) => {
      assert.ok(unseen.delete(path), `Missing or duplicate fixture ${path}`)
      return { path, mode, alternative, count: count + i, exhausted: i === 1, bytes: sources.get(path) }
    })
    assert.notDeepEqual(pair[0].bytes, pair[1].bytes, `Identical limit fixtures ${line}`)
    if (first || second) files.push(...pair)
  }
  assert.equal(unseen.size, 0, `Unlisted limit fixtures ${[...unseen].join(', ')}`)
  assert.ok(files.length, `Empty limit selection ${only}`)
  return files
}

export function limitFixtures(only) {
  const { table, sources, alternatives } = suiteCases('limits')
  return limitCases(table, sources, alternatives, only)
}

export function checkNesting({ path, alternative, count, bytes }, marks) {
  const levels = marks.filter(([id]) => id === alternative)
  assert.equal(levels.length, count, `${path} expected ${count} nested ${alternative} marks`)
  let outerStart = -1
  let outerEnd = bytes.length
  for (const [, start, end] of levels) {
    const nested = outerStart < start && start < end && end <= outerEnd
    assert.ok(Number.isInteger(start) && Number.isInteger(end) && nested,
      `${path} expected a nested ${alternative} at ${start}..${end}`)
    outerStart = start
    outerEnd = end
  }
}
