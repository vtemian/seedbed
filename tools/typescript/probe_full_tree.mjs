import assert from 'node:assert/strict'
import { spawn } from 'node:child_process'
import { once } from 'node:events'
import { text as readText } from 'node:stream/consumers'
import { compareWitnesses } from './compare_witnesses.mjs'
import { fullFixtures } from './full_fixtures.mjs'
import { projectFlags, projectFull } from './full_tree.mjs'
import { heritageInstantiation, heritageMarks } from './heritage.mjs'
import { jsdocTrace } from './jsdoc_trace.mjs'
import { jsxMarks } from './jsx.mjs'
import { projectKind } from './kinds.mjs'
import { moduleMarks } from './module_marks.mjs'
import { namespaceMarks } from './namespace.mjs'
import { diagnostics, parse, ts } from './oracle.mjs'
import { comparePragmas } from './pragma.mjs'
import { compareRows } from './rules.mjs'
import { compareTrace, jsxGoal, scannerDiagnostics, scannerOracle, sourceChildren, tokenName } from './scanner.mjs'
import { sourceView } from './source.mjs'
import { compareSourceFiles } from './source_files.mjs'
import { controlMarks } from './statement_marks.mjs'
import { syntaxKeys } from './tree.mjs'

const selection = process.argv.slice(2)
if (!selection.length) {
  await import('./probe_file_operations.mjs')
  compareWitnesses(fullFixtures())
}
const output = spawn('env', [
  '-u', 'GIT_DIR', '-u', 'GIT_INDEX_FILE', '-u', 'GIT_WORK_TREE',
  'lake', 'env', 'lean', '--run', '../tools/typescript/FullTreeProbe.lean', ...selection,
], { cwd: new URL('../../lean/', import.meta.url), stdio: ['ignore', 'pipe', 'inherit'] })
const [[status, signal], raw] = await Promise.all([once(output, 'close'), readText(output.stdout)])
assert.deepEqual([status, signal], [0, null], raw.slice(0, 2048))
const {
  schema, cases, sources, firstEdges, contexts, literals, names, keywords, atoms, operators, pairs, expressions, assignments, leftHandSides,
  expressionErrors, awaits, yields, yieldChains, bindings, types, expressionTypes, typeStarts, inferRollbacks,
  jsdocChecks, declarations, modules, pragmas, arrows, callables, classes, jsx, angles,
  returns, signatureReturns, callSignatures, namedSignatures, indexSignatures, accessorSignatures,
  typeParameters, modifiers, decorators, decoratorLists,
  signed, signedMisses,
  typeWords, probedWords, typeWordMisses,
  jsxParts,
  jsxMembers,
  modifierFollows,
  modifierLists,
  driverYields,
  driverImportTypes,
  driverTypePredicates,
  driverSignatures,
  driverParameters,
  driverVariables,
  driverTypeParameters,
  driverDocPrefixes,
  driverPostfixTypes,
  driverTypeOperators,
  driverAccessorEdges,
  driverCallables,
  driverTypeEntries,
  driverPrimaryRecovery,
  driverCursorWrappers,
  driverTypeSeries,
  driverJSDoc,
  driverInfers,
  driverClassDefinitions,
  driverDeclarations,
  driverInterfaces,
  driverTypeReferences,
  driverNamespaces,
  driverEnums,
  driverStatements,
  driverLoops,
  driverControls,
  driverBlocks,
  driverModules,
  driverTypeQueries,
  driverTupleElements,
  driverMappedParts,
  driverTypeMembers,
  driverPrimaryTypes,
  driverParameterLists,
  driverArrows,
  driverContainerCursors,
  driverExpressionCursors,
  driverTypeAliases,
  driverExpressions,
  driverTemplates,
  driverChoices,
  driverElements,
  driverArrays,
  driverEntries,
  driverLiterals,
  driverClassElements,
  driverCommas,
  driverJsx,
  driverDecorators,
  driverAccess,
  driverAngles,
  driverMembers,
  driverUnaries,
  driverConditionals,
  driverFunctions,
  driverPrimaries,
  driverObjects,
  driverKeys,
  jumps,
  exportNamespaces,
  literalTypes, probedLiteralTypes, literalTypeMisses,
  thisParameters, parameters, parameterLists, terminals, terminalMisses,
  nameParts, namePartMisses,
  qualified,
  entities,
  namespaceWords, namespaceWordMisses,
  specifiers,
  clauses,
  namedLists,
} = JSON.parse(raw)
const layouts = new Map(schema)
compareSourceFiles(sources, layouts, firstEdges)
if (selection.length) {
  assert.deepEqual(selection, ['files'])
  console.log(`Matched ${sources.length} whole files across seven TypeScript suffixes`)
  process.exit(0)
}
const fixtures = new Map(cases.map(sample => [sample.name, sample]))
assert.equal(layouts.size, schema.length)
assert.equal(fixtures.size, cases.length)
for (const name of layouts.keys()) assert.equal(projectKind(ts.SyntaxKind[name]), name)

function compare({ name, text, tree }, change) {
  const file = parse(name, text)
  assert.deepEqual(file.parseDiagnostics, [], name)
  if (change) change(file.statements[0])
  assert.deepEqual(projectFull(file, layouts), tree, name)
  return file
}

function compareIndicator(file, indicator) {
  const node = file.externalModuleIndicator
  assert.deepEqual(node ? sourceView(file).span(node) : null, indicator, file.text)
}

comparePragmas(pragmas)
for (const sample of cases) compareIndicator(compare(sample), sample.indicator)
for (const { name, text, trees, indicator } of modules) {
  const file = parse(name, text)
  assert.deepEqual(file.parseDiagnostics, [], text)
  assert.deepEqual(file.statements.map(n => projectFull(file, layouts, n)), trees, text)
  compareIndicator(file, indicator)
}

const k = ts.SyntaxKind
const expectedHeads = [...layouts.keys()].filter(name => ts.isLeftHandSideExpression({ kind: k[name] }))
assert.deepEqual(leftHandSides.toSorted(), expectedHeads.toSorted())
const binaryKinds = Array.from({ length: k.Count }, (_, kind) => kind)
  .filter(kind => ts.isBinaryOperatorToken({ kind }))
assert.equal(binaryKinds.length, 42)

function compareBinary({ name, text, tree, trace }, count) {
  const file = parse(name, text)
  assert.deepEqual(file.parseDiagnostics, [], text)
  assert.ok(!file.isDeclarationFile && file.statements.length === 1, name)
  const [stmt] = file.statements
  assert.ok(ts.isExpressionStatement(stmt) && ts.isBinaryExpression(stmt.expression), text)
  const node = stmt.expression
  assert.deepEqual(projectFull(file, layouts, node), tree, text)
  compareTrace(file, trace, node)
  assert.deepEqual(trace.map(([goal]) => goal), Array(count).fill('normal'), text)
  return { node, view: sourceView(file), ext: name.slice(name.lastIndexOf('.')) }
}

const missingOperators = new Set(binaryKinds.map(tokenName).flatMap(op => [op + '.ts', op + '.tsx']))
for (const sample of operators) {
  const { node, ext } = compareBinary(sample, 3)
  assert.equal(sample.token, tokenName(node.operatorToken.kind), sample.text)
  const key = sample.token + ext
  assert.ok(missingOperators.delete(key), `Unexpected or repeated operator ${key}`)
}
assert.equal(missingOperators.size, 0, `Missing operators for ${[...missingOperators].join(', ')}`)

const suffixes = {
  '**': 'exponentiation_expression.power', '*': 'multiplicative.multiply',
  '/': 'multiplicative.divide', '%': 'multiplicative.remainder',
  '+': 'additive.plus', '-': 'additive.minus',
  '<<': 'shift.left', '>>': 'shift.right', '>>>': 'shift.unsigned_right',
  '<': 'relational.less', '>': 'relational.greater', '<=': 'relational.less_equal',
  '>=': 'relational.greater_equal', in: 'relational.in', instanceof: 'relational.instanceof',
  '==': 'equality.equal', '!=': 'equality.not_equal', '===': 'equality.strict_equal',
  '!==': 'equality.strict_not_equal', '&': 'bitwise_and.and', '^': 'bitwise_xor.xor',
  '|': 'bitwise_or.or', '&&': 'logical_and.and', '||': 'logical_or.or', '??': 'logical_or.nullish',
}
const infix = binaryKinds.filter(kind => ts.getBinaryOperatorPrecedence(kind) > 0).map(ts.tokenToString)
assert.equal(infix.length, 25)
assert.deepEqual(new Set(Object.keys(suffixes)), new Set(infix))
const pairKeys = ops => new Set(ops.flatMap(a => ops.flatMap(b => [`${a} ${b}.ts`, `${a} ${b}.tsx`])))
const missingPairs = pairKeys(infix)
for (const sample of pairs) {
  const { node, view, ext } = compareBinary(sample, 5)
  const ordered = ts.isBinaryExpression(node.left) ? [node.left, node] : [node, node.right]
  const key = ordered.map(n => view.raw(n.operatorToken)).join(' ') + ext
  assert.ok(missingPairs.delete(key), `Unexpected or repeated pair ${key}`)
  const expected = ordered.map(({ operatorToken: op, right }) =>
    [suffixes[view.raw(op)], view.offset(op.getFullStart()), view.offset(right.end)])
  assert.deepEqual(sample.marks, expected, sample.text)
}
assert.equal(missingPairs.size, 0, `Missing operator pairs for ${[...missingPairs].join(', ')}`)

const assignmentOps = binaryKinds.filter(ts.isAssignmentOperator).map(ts.tokenToString)
assert.equal(assignmentOps.length, 16)
function assignmentMarks(view, { operatorToken: op, right }) {
  const start = view.offset(op.getFullStart())
  const id = tokenName(op.kind).replace(/Assign$/, '').replace(/[A-Z]/g, c => '_' + c.toLowerCase())
  return [
    ['assignment_expression.assign', start, view.offset(right.end)],
    ['assignment_operator.' + id, start, view.offset(op.end)],
  ]
}
const missingAssignments = pairKeys(assignmentOps)
for (const sample of assignments) {
  const { node, view, ext } = compareBinary(sample, 5)
  assert.ok(ts.isBinaryExpression(node.right), sample.text)
  const ordered = [node, node.right]
  const key = ordered.map(n => view.raw(n.operatorToken)).join(' ') + ext
  assert.ok(missingAssignments.delete(key), `Unexpected or repeated assignment pair ${key}`)
  const expected = ordered.flatMap(n => assignmentMarks(view, n))
  assert.deepEqual(sample.marks, expected, sample.text)
}
assert.equal(missingAssignments.size, 0, `Missing assignments for ${[...missingAssignments].join(', ')}`)

for (const [text, code, start] of [
  ['a+b=c', 1005, 3], ['a?b:c+d=e', 1005, 7], ['a=', 1109, 2], ['a=b=', 1109, 4], ['a>>>=', 1109, 5],
  ['++-x', 1109, 2],
  ['await in x', 1109, 6], ['async function f(){return await;}', 1109, 31],
  ['function* f(){return yield *;}', 1109, 28], ['yield in x', 1109, 6],
]) {
  const file = parse('expression.ts', text)
  assert.deepEqual(file.parseDiagnostics.map(d => [d.code, d.start]), [[code, start]], text)
}

const splitUpdate = parse('update.ts', 'x\n++y')
assert.deepEqual(splitUpdate.parseDiagnostics, [])
assert.deepEqual(splitUpdate.statements.map(s => [s.expression.kind, s.expression.getText()]),
  [[k.Identifier, 'x'], [k.PrefixUnaryExpression, '++y']])

const expressionMarks = new Map([
  [k.ParenthesizedExpression, 'primary_expression.group'],
  [k.CommaToken, 'expression.comma'],
  [k.QuestionToken, 'conditional_expression.ternary'],
  [k.DeleteKeyword, 'unary_expression.delete'],
  [k.TypeOfKeyword, 'unary_expression.typeof'],
  [k.VoidKeyword, 'unary_expression.void'],
])
const prefixMarks = new Map([
  [k.PlusToken, 'unary_expression.plus'], [k.MinusToken, 'unary_expression.minus'],
  [k.ExclamationToken, 'unary_expression.not'], [k.TildeToken, 'unary_expression.tilde'],
])
const updateMarks = new Map([
  [k.PlusPlusToken, ['update_expression.pre_increment', 'update_expression.post_increment']],
  [k.MinusMinusToken, ['update_expression.pre_decrement', 'update_expression.post_decrement']],
])
const followLabels = ['call', 'template', 'line_break', 'binary', 'boundary']
const assertionMarks = ['unary_expression.assertion', 'type_assertion.angle']
const afterAssertion = new Map(Object.entries({
  '**': 'power', '*': 'multiply', '/': 'divide', '%': 'remainder', '+': 'plus', '-': 'minus',
  '<<': 'left_shift', '>>': 'right_shift', '>>>': 'unsigned_right_shift',
}).map(([op, label]) => [ts.stringToToken(op), 'relational.after_' + label]))
assert.deepEqual(layouts.get('TypeAssertionExpression'), [
  ['expression', 'type'], [['type', 'child'], ['expression', 'child']],
])
const expressionIds = new Set([
  ...expressionMarks.values(), ...prefixMarks.values(), ...updateMarks.values(), ...assertionMarks,
  'relational.as', 'relational.satisfies', ...afterAssertion.values(), ...Object.values(suffixes),
  'primary_expression.array', 'array_literal.brackets', 'array_elements.list',
  'array_element.assignment', 'array_element.elision', 'array_element.spread', 'spread_element.dots',
  'left_hand_side.call', 'arguments.parentheses', 'argument.assignment', 'argument.spread',
  'left_hand_side.property', 'property_access.name', 'property_access.private',
  'left_hand_side.element', 'element_access.brackets', 'left_hand_side.import',
  'left_hand_side.import_meta', 'primary_expression.new_target',
  'primary_expression.new', 'new_expression.constructor', 'new_expression.arguments',
  'member_expression.primary', 'member_expression.property', 'member_expression.element', 'member_expression.tagged',
  'left_hand_side.non_null', 'member_expression.non_null',
  'left_hand_side.instantiation', 'member_expression.instantiation',
  ...['list', ...followLabels].map(label => 'type_arguments_in_expression.' + label),
  'left_hand_side.optional', 'optional_chain.start', 'optional_chain.non_null',
  'optional_chain.property', 'optional_chain.element', 'optional_chain.call', 'optional_chain.tagged',
  'optional_suffix.property', 'optional_suffix.element', 'optional_suffix.call', 'optional_suffix.tagged',
  'optional_suffix.generic_call', 'optional_suffix.generic_tagged',
  'primary_expression.object', 'object_literal.braces', 'property_list.list',
  'property.assignment', 'property.shorthand', 'property.default', 'property.spread',
  'property_name.computed', 'computed_name.brackets',
  'primary_expression.template', 'template_expression.literal', 'template_expression.substituted',
  'template_span.expression', 'template_span.middle', 'template_span.tail',
  'left_hand_side.tagged', 'tagged_template.literal', 'tagged_template.substituted',
  'tagged_template_span.expression', 'tagged_template_span.middle', 'tagged_template_span.tail',
].flat())

function implicitBase(node) {
  if (!(node.flags & ts.NodeFlags.OptionalChain) || node.questionDotToken) return
  if (ts.isTaggedTemplateExpression(node)) return node.tag
  if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node) ||
      ts.isCallExpression(node) || ts.isNonNullExpression(node)) return node.expression
}

function typeFollow(file, close, noIn) {
  const s = ts.createScanner(file.languageVersion, true, file.languageVariant, file.text)
  s.setTextPos(close.end)
  const kind = s.scan()
  if (kind === k.OpenParenToken) return 'call'
  if (kind === k.TemplateHead || kind === k.NoSubstitutionTemplateLiteral) return 'template'
  if (s.hasPrecedingLineBreak()) return 'line_break'
  return ts.getBinaryOperatorPrecedence(kind) > 0 && !(noIn && kind === k.InKeyword) ? 'binary' : 'boundary'
}

function typeEnd(file, node) {
  return node.getChildren(file).find(c => c.kind === k.GreaterThanToken).end
}

function splitTypeOpen(n, index, children) {
  return n.kind === k.SyntaxList && n.pos === n.parent.typeArguments?.pos && children?.[index - 1]?.end < n.pos
}

const genericFunctionCall = 'f<<T>(x:T)=>T>(g)'
const splitCalls = ['as(number)', 'satisfies(T)']
const missingTypedPairs = new Set(['.ts', '.tsx'].flatMap(ext =>
  ['as', 'satisfies'].flatMap(word => infix.flatMap(op => {
    const asserted = op === '&' || op === '|' ? `(a ${word} 0)` : `a ${word} 0`
    return [`${asserted} ${op} c${ext}`, `a ${op} b ${word} 0${ext}`]
  }))))
const missingExpressions = new Set([...expressionIds, 'loop', 'split', ...splitCalls, genericFunctionCall].flatMap(id =>
  assertionMarks.includes(id) ? [id + '.ts'] : [id + '.ts', id + '.tsx']))
for (const { name, text, tree, trace, marks, loop, split } of expressions) {
  const file = parse(name, text)
  assert.deepEqual(file.parseDiagnostics, [], text)
  const [stmt] = file.statements
  assert.equal(typeof loop, 'boolean', text)
  assert.equal(file.statements.length, split ? 2 : 1, text)
  let splitId = 'split'
  if (split) {
    const tail = file.statements[1].expression
    if (ts.isCallExpression(tail)) {
      splitId = tail.getText(file)
      assert.ok(splitCalls.includes(splitId), text)
    } else assert.ok(ts.isPrefixUnaryExpression(tail) && tail.operator === k.ExclamationToken, text)
    assert.deepEqual(projectFull(file, layouts, tail), split.tree, text)
    compareTrace(file, split.trace, tail)
    assert.deepEqual(split.trace.map(([goal]) => goal), Array(ts.isCallExpression(tail) ? 4 : 2).fill('normal'), text)
  }
  assert.ok(loop ? ts.isForStatement(stmt) : ts.isExpressionStatement(stmt), text)
  const node = loop ? stmt.initializer : stmt.expression
  assert.ok(node, text)
  assert.deepEqual(projectFull(file, layouts, node), tree, text)
  compareTrace(file, trace, node)
  const expected = compareExpressionShape(file, node, trace, marks)
  if (!file.isDeclarationFile) {
    const ext = name.slice(name.lastIndexOf('.'))
    missingTypedPairs.delete(text + ext)
    if (text === genericFunctionCall) missingExpressions.delete(text + ext)
    for (const [id] of expected) missingExpressions.delete(id + ext)
    if (loop) missingExpressions.delete('loop' + ext)
    if (split) missingExpressions.delete(splitId + ext)
  }
}

function memberPath(base) {
  const parts = []
  while (ts.isPropertyAccessExpression(base) || ts.isElementAccessExpression(base) || ts.isCallExpression(base) ||
         ts.isTaggedTemplateExpression(base) || ts.isNonNullExpression(base) || ts.isExpressionWithTypeArguments(base)) {
    parts.unshift(base)
    base = ts.isTaggedTemplateExpression(base) ? base.tag : base.expression
  }
  return { base, parts }
}

function compareExpressionShape(file, node, trace, marks, member = false) {
  const { text } = file
  const view = sourceView(file)
  const expected = []
  const goals = []
  const tagged = new Set()
  const members = new Set()
  function markMember(n) {
    const { base, parts } = memberPath(n)
    for (const part of parts) members.add(part)
    mark('member_expression.primary', base.pos, base.end)
  }
  function mark(id, start, end) {
    expected.push([id, view.offset(start), view.offset(end)])
  }
  function visitType(n) {
    goals.push(...typeGoals(file, n, mark))
  }
  function visit(n, index, siblings) {
    if (ts.isTypeAssertionExpression(n.parent) && (n === n.parent.type || n.kind === k.GreaterThanToken)) {
      return visitType(n)
    }
    if (ts.isAsExpression(n.parent) || ts.isSatisfiesExpression(n.parent)) {
      if (n === n.parent.type) return visitType(n)
      if (n !== n.parent.expression) {
        assert.equal(n.kind, ts.isAsExpression(n.parent) ? k.AsKeyword : k.SatisfiesKeyword, text)
        mark('relational.' + ts.tokenToString(n.kind), n.pos, n.parent.type.end)
      }
    }
    if (ts.isBinaryExpression(n.parent) && n === n.parent.operatorToken) {
      let label = suffixes[ts.tokenToString(n.kind)]
      if (afterAssertion.has(n.kind)) {
        let base = n.parent.left
        while (ts.isBinaryExpression(base) && afterAssertion.has(base.operatorToken.kind)) base = base.left
        if (ts.isAsExpression(base) || ts.isSatisfiesExpression(base)) label = afterAssertion.get(n.kind)
      }
      if (label) mark(label, n.pos, n.parent.right.end)
    }
    const call = ts.isCallExpression(n.parent) || ts.isNewExpression(n.parent)
    const suffix = members.has(n.parent) ? 'member_expression' : n.parent.questionDotToken ? 'optional_suffix'
      : implicitBase(n.parent) ? 'optional_chain' : 'left_hand_side'
    const genericChain = n.parent.typeArguments && (suffix === 'optional_suffix' || suffix === 'optional_chain')
    if (n.parent.typeArguments) {
      const gap = splitTypeOpen(n, index, siblings)
      if (n.kind === k.LessThanToken || gap) {
        const start = gap ? siblings[index - 1].end : n.pos
        const end = typeEnd(file, n.parent)
        if (genericChain) {
          assert.ok(ts.isCallExpression(n.parent) || ts.isTaggedTemplateExpression(n.parent), text)
          const prefix = n.parent.questionDotToken ? 'optional_suffix.generic_' : 'optional_chain.'
          mark(prefix + (call ? 'call' : 'tagged'), start, n.parent.end)
        } else {
          const rule = ts.isNewExpression(n.parent) ? 'member_expression' : suffix
          mark(rule + '.instantiation', start, end)
        }
        mark('type_arguments_in_expression.list', start, end)
        goals.push('typeDelimiter')
        if (!gap) return
      }
      if (n.kind === k.SyntaxList && n.pos === n.parent.typeArguments.pos) return visitType(n)
      if (n.kind === k.GreaterThanToken) {
        const label = typeFollow(file, n, n.parent.flags & ts.NodeFlags.DisallowInContext)
        mark('type_arguments_in_expression.' + label, n.end, n.end)
      }
    }
    if (n.kind === k.QuestionDotToken) {
      assert.equal(n.parent.questionDotToken, n, text)
      assert.ok(n.parent.flags & ts.NodeFlags.OptionalChain, text)
      let last = n.parent
      while (implicitBase(last.parent) === last) last = last.parent
      mark('left_hand_side.optional', n.pos, last.end)
      mark('optional_chain.start', n.pos, n.parent.end)
    }
    if (call && n.kind === k.OpenParenToken) {
      if (ts.isNewExpression(n.parent)) mark('new_expression.arguments', n.pos, n.parent.end)
      else if (!genericChain) mark(suffix + '.call', n.pos, n.parent.end)
      mark('arguments.parentheses', n.pos, n.parent.end)
    } else if (call && n.kind === k.ImportKeyword) {
      mark('left_hand_side.import', n.pos, n.end)
    } else if (ts.isMetaProperty(n)) {
      mark(n.keywordToken === k.ImportKeyword ? 'left_hand_side.import_meta' : 'primary_expression.new_target',
        n.pos, n.end)
    } else if (ts.isPropertyAccessExpression(n.parent) && (n.kind === k.DotToken || n.kind === k.QuestionDotToken)) {
      mark(suffix + '.property', n.kind === k.QuestionDotToken ? n.end : n.pos, n.parent.end)
      const { name } = n.parent
      mark(ts.isPrivateIdentifier(name) ? 'property_access.private' : 'property_access.name', name.pos, name.end)
    } else if (ts.isElementAccessExpression(n.parent) && n.kind === k.OpenBracketToken) {
      mark(suffix + '.element', n.pos, n.parent.end)
      mark('element_access.brackets', n.pos, n.parent.end)
    } else if (ts.isNonNullExpression(n.parent) && n.kind === k.ExclamationToken) {
      assert.equal(n.pos, n.parent.expression.end, text)
      mark(suffix + '.non_null', n.pos, n.end)
    }
    const array = ts.isArrayLiteralExpression(n.parent) && n.parent.elements.includes(n)
    if (array || (call && n.parent.arguments?.includes(n))) {
      const rule = array ? 'array_element' : 'argument'
      if (ts.isOmittedExpression(n)) {
        assert.ok(array, text)
        const comma = siblings[index + 1]
        assert.equal(comma?.kind, k.CommaToken, text)
        assert.equal(comma.pos, n.pos, text)
        mark('array_element.elision', n.pos, comma.end)
      } else if (ts.isSpreadElement(n)) {
        mark(rule + '.spread', n.pos, n.end)
        mark('spread_element.dots', n.pos, n.end)
      } else {
        mark(rule + '.assignment', n.pos, n.end)
      }
    }
    if (ts.isTypeAssertionExpression(n)) {
      assert.equal(file.scriptKind, ts.ScriptKind.TS, text)
      for (const id of assertionMarks) mark(id, n.pos, n.end)
    }
    if (ts.isNewExpression(n)) {
      mark('primary_expression.new', n.pos, n.end)
      mark('new_expression.constructor', n.pos, n.typeArguments ? typeEnd(file, n) : n.expression.end)
      markMember(n.expression)
    }
    if (ts.isArrayLiteralExpression(n)) {
      mark('primary_expression.array', n.pos, n.end)
      mark('array_literal.brackets', n.pos, n.end)
      mark('array_elements.list', n.elements.pos, n.elements.end)
    }
    if (ts.isObjectLiteralExpression(n)) {
      mark('primary_expression.object', n.pos, n.end)
      mark('object_literal.braces', n.pos, n.end)
      mark('property_list.list', n.properties.pos, n.properties.end)
    } else if (ts.isPropertyAssignment(n)) {
      mark('property.assignment', n.pos, n.end)
    } else if (ts.isShorthandPropertyAssignment(n)) {
      mark(n.equalsToken ? 'property.default' : 'property.shorthand', n.pos, n.end)
    } else if (ts.isSpreadAssignment(n)) {
      mark('property.spread', n.pos, n.end)
    } else if (ts.isComputedPropertyName(n)) {
      mark('property_name.computed', n.pos, n.end)
      mark('computed_name.brackets', n.pos, n.end)
    } else if (ts.isTaggedTemplateExpression(n)) {
      assert.equal(n.template.pos, n.typeArguments ? typeEnd(file, n) : n.questionDotToken?.end ?? n.tag.end, text)
      tagged.add(n.template)
    } else if (ts.isTemplateExpression(n) || ts.isNoSubstitutionTemplateLiteral(n)) {
      if (!tagged.has(n)) mark('primary_expression.template', n.pos, n.end)
      else if (!genericChain) mark(suffix + '.tagged', n.pos, n.end)
      const rule = tagged.has(n) ? 'tagged_template' : 'template_expression'
      mark(rule + (ts.isTemplateExpression(n) ? '.substituted' : '.literal'), n.pos, n.end)
    } else if (ts.isTemplateSpan(n)) {
      const rule = tagged.has(n.parent) ? 'tagged_template_span' : 'template_span'
      mark(rule + '.expression', n.expression.pos, n.expression.end)
    } else if (ts.isTemplateMiddleOrTemplateTail(n)) {
      const rule = tagged.has(n.parent.parent) ? 'tagged_template_span' : 'template_span'
      mark(rule + (n.kind === k.TemplateMiddle ? '.middle' : '.tail'), n.parent.expression.end, n.end)
    }
    const update = updateMarks.get(n.kind)
    const prefix = ts.isPrefixUnaryExpression(n.parent)
    const id = update ? update[prefix ? 0 : 1] : expressionMarks.get(n.kind) ?? (prefix && prefixMarks.get(n.kind))
    if (id && (n.kind !== k.CommaToken || ts.isBinaryExpression(n.parent)) &&
        (n.kind !== k.QuestionToken || ts.isConditionalExpression(n.parent))) {
      const owner = ts.isParenthesizedExpression(n) ? n : n.parent
      mark(id, n.getFullStart(), owner.end)
    }
    if (ts.isTemplateMiddleOrTemplateTail(n)) {
      goals.push(tagged.has(n.parent.parent) ? 'taggedTemplateContinuation' : 'templateContinuation')
    } else if (ts.isTemplateLiteralToken(n)) {
      goals.push(tagged.has(n.kind === k.TemplateHead ? n.parent : n) ? 'normal' : 'templateStart')
    } else if (ts.isToken(n)) goals.push(n.kind === k.RegularExpressionLiteral ? 'regex' : 'normal')
    else n.getChildren(file).forEach(visit)
  }
  if (member) markMember(node)
  visit(node)
  assert.deepEqual(trace.map(([goal]) => goal), goals, text)
  assert.deepEqual(marks.filter(([id]) => expressionIds.has(id)), expected, text)
  return expected
}
assert.equal(missingExpressions.size, 0, `Missing expressions for ${[...missingExpressions].join(', ')}`)
assert.equal(missingTypedPairs.size, 0, `Missing assertion pairs for ${[...missingTypedPairs].join(', ')}`)

const callableErrors = new Map([
  [1385, [k.UnionType, k.FunctionType]], [1386, [k.UnionType, k.ConstructorType]],
  [1387, [k.IntersectionType, k.FunctionType]], [1388, [k.IntersectionType, k.ConstructorType]],
])
function checkCallableRange(file, root, diagnostic) {
  const kinds = callableErrors.get(diagnostic.code)
  if (!kinds) return
  const node = ts.forEachChild(root, function find(n) {
    if (ts.isFunctionOrConstructorTypeNode(n) && n.pos === diagnostic.start) return n
    return ts.forEachChild(n, find)
  })
  assert.ok(node, file.text)
  assert.deepEqual([node.parent.kind, node.kind], kinds, file.text)
  const view = sourceView(file)
  assert.deepEqual(view.diagnostic(diagnostic), [view.offset(node.pos), view.offset(node.end)], file.text)
}

function checkFirstError(file, code, start, error) {
  const [first] = file.parseDiagnostics
  assert.equal(first?.code, code, file.text)
  assert.equal(sourceView(file).offset(first.start), start, file.text)
  assert.equal(error, scannerDiagnostics[code] ?? 'syntaxError', file.text)
  for (const diagnostic of file.parseDiagnostics) checkCallableRange(file, file, diagnostic)
  return first
}

const powerHeads = ['+', '-', '!', '~', 'delete', 'typeof', 'void', 'await']
const missingErrors = new Set([...powerHeads, 1160, 1488].flatMap(op => [op + '.ts', op + '.tsx']))
missingErrors.add('17007.ts')
for (const { name, text, start, code, error } of expressionErrors) {
  const file = parse(name, text)
  const first = checkFirstError(file, code, start, error)
  if (code === 17007) {
    assert.equal(file.scriptKind, ts.ScriptKind.TS, text)
    assert.equal(text[first.start], '<', text)
  }
  if (!file.isDeclarationFile) missingErrors.delete(code + name.slice(name.lastIndexOf('.')))
  if (code !== 17006) continue
  const scanner = ts.createScanner(file.languageVersion, false, file.languageVariant, text)
  scanner.setTextPos(first.start)
  const op = ts.tokenToString(scanner.scan())
  if (!file.isDeclarationFile) missingErrors.delete(op + name.slice(name.lastIndexOf('.')))
}
assert.equal(missingErrors.size, 0, `Missing expression errors for ${[...missingErrors].join(', ')}`)

const rustRows = []
function rustRule(file, rule, pos, tree, trace, context = file.isDeclarationFile ? 'ambient' : 'ordinary') {
  const mode = file.scriptKind === ts.ScriptKind.TSX ? 'tsx' : 'ts'
  const input = [mode, `full/${rule}/${context}`, pos, ...Buffer.from(file.text)].join(' ')
  rustRows.push({ label: `${file.fileName} ${rule} at ${pos}`, input, tree, trace })
}

const literalKinds = new Map([
  ['null', k.NullKeyword], ['true', k.TrueKeyword], ['false', k.FalseKeyword],
  ['number', k.NumericLiteral], ['bigint', k.BigIntLiteral], ['string', k.StringLiteral],
  ['regex', k.RegularExpressionLiteral],
])
const missing = new Set([...literalKinds.keys()].flatMap(label => [label + '.ts', label + '.tsx']))
for (const sample of literals) {
  const { name, label, trace } = sample
  const file = compare(sample)
  assert.equal(file.statements.length, 1, name)
  const [statement] = file.statements
  assert.ok(ts.isExpressionStatement(statement), name)
  assert.equal(statement.expression.kind, literalKinds.get(label), `${name} literal ${label}`)
  compareTrace(file, trace)
  for (const [i, [goal]] of trace.entries()) {
    assert.equal(goal, i === 0 && label === 'regex' ? 'regex' : 'normal', `${name} token ${i} goal`)
  }
  const [stmt] = Object.fromEntries(sample.tree.fields).statements.values
  rustRule(file, 'literal', 0, Object.fromEntries(stmt.fields).expression, trace.slice(0, 1))
  if (!file.isDeclarationFile) missing.delete(label + name.slice(name.lastIndexOf('.')))
}
assert.equal(missing.size, 0, `Missing literal comparisons for ${[...missing].join(', ')}`)

function metaProperty(expr, keyword) {
  const node = ts.isMetaProperty(expr) ? expr : expr.expression
  return node?.keywordToken === keyword && node
}

function metaName(expr, hash) {
  return ts.isMetaProperty(expr) && expr.name.text.startsWith('#') === hash && expr.name
}

const keywordNodes = new Map([
  ['this_expression.keyword', [k.ThisKeyword, e => e]],
  ['super_keyword.token', [k.SuperKeyword, e => ts.isNewExpression(e) && e.expression]],
  ['super_expression.call', [k.SuperKeyword, e => ts.isCallExpression(e) && e.expression]],
  ['super_expression.property', [k.SuperKeyword, e => ts.isPropertyAccessExpression(e) && e.expression]],
  ['super_expression.element', [k.SuperKeyword, e => ts.isElementAccessExpression(e) && e.expression]],
  ['import_head.arguments', [k.ImportKeyword,
    e => ts.isCallExpression(e) && !e.typeArguments && e.expression]],
  ['import_head.angle', [k.ImportKeyword, e => ts.isBinaryExpression(e)
    ? e.operatorToken.kind === k.LessThanToken && e.left : e.typeArguments && e.expression]],
  ['identifier_or_keyword.name', [k.Identifier, e => metaName(e, false)]],
  ['identifier_or_keyword.hash', [k.Identifier, e => metaName(e, true)]],
  ['meta_property.new', [k.MetaProperty, e => metaProperty(e, k.NewKeyword)]],
  ['meta_property.import', [k.MetaProperty, e => metaProperty(e, k.ImportKeyword)]],
])
const missingKeywords = new Set([...keywordNodes.keys()].flatMap(id => [id + '.ts', id + '.tsx']))
const missingIndicators = new Set(['present.ts', 'absent.ts', 'present.tsx', 'absent.tsx'])
for (const { name, text, rule, label, tree, trace, indicator } of keywords) {
  const file = parse(name, text)
  compareIndicator(file, indicator)
  const id = rule + '.' + label
  assert.ok(keywordNodes.has(id), id)
  const [kind, select] = keywordNodes.get(id)
  assert.equal(file.statements.length, 1, text)
  const [statement] = file.statements
  assert.ok(ts.isExpressionStatement(statement), text)
  const node = select(statement.expression)
  assert.equal(node?.kind, kind, `${id} in ${text}`)
  assert.deepEqual(projectFull(file, layouts, node), tree, text)
  compareTrace(file, trace, node)
  for (const [goal] of trace) assert.equal(goal, 'normal', text)
  rustRule(file, rule, sourceView(file).offset(node.pos), tree, trace)
  if (!file.isDeclarationFile) {
    const ext = name.slice(name.lastIndexOf('.'))
    missingKeywords.delete(id + ext)
    if (id === 'meta_property.import') missingIndicators.delete((indicator ? 'present' : 'absent') + ext)
  }
}
assert.equal(missingKeywords.size, 0, `Missing keyword comparisons for ${[...missingKeywords].join(', ')}`)
assert.equal(missingIndicators.size, 0, `Missing indicators for ${[...missingIndicators].join(', ')}`)

const { YieldContext, AwaitContext } = ts.NodeFlags
const functions = new Map([
  ['ordinary', 0], ['generator', YieldContext], ['asyncFunction', AwaitContext],
  ['asyncGenerator', YieldContext | AwaitContext],
])
function returnOperand(name, text, context) {
  const file = parse(name, text)
  assert.deepEqual(file.parseDiagnostics, [], text)
  const [fn] = file.statements
  assert.ok(ts.isFunctionDeclaration(fn) && fn.body, text)
  const [stmt] = fn.body.statements
  assert.ok(ts.isReturnStatement(stmt) && stmt.expression, text)
  const node = stmt.expression
  const flags = functions.get(context)
  assert.equal(node.flags & (YieldContext | AwaitContext), flags, text)
  return { file, node, flags }
}

const awaitSites = ['await /x/g', 'await +x', 'await\nx']
const missingAwaits = new Set([...functions.keys()].flatMap(ctx =>
  [...awaitSites, 'expression'].flatMap(site => [ctx + '.' + site + '.ts', ctx + '.' + site + '.tsx'])))
for (const { name, text, context, tree, trace, marks } of awaits) {
  const { file, node, flags } = returnOperand(name, text, context)
  assert.deepEqual(projectFull(file, layouts, node), tree, text)
  compareTrace(file, trace, node)
  const view = sourceView(file)
  const expected = []
  const goals = []
  let identifier = false
  function visit(n) {
    if (ts.isAwaitExpression(n)) {
      const span = [view.offset(n.getFullStart()), view.offset(n.end)]
      expected.push(['unary_expression.await', ...span], ['await_expression.operand', ...span])
    }
    if (ts.isIdentifier(n) && n.text === 'await') identifier = true
    if (ts.isToken(n)) goals.push(n.kind === k.RegularExpressionLiteral ? 'regex' : 'normal')
    else n.getChildren(file).forEach(visit)
  }
  visit(node)
  assert.deepEqual(marks, expected, text)
  assert.deepEqual(trace.map(([goal]) => goal), goals, text)
  const ext = name.slice(name.lastIndexOf('.'))
  if (ts.isAwaitExpression(node)) missingAwaits.delete(context + '.expression' + ext)
  const site = text.slice(node.getStart(file), text.lastIndexOf(';'))
  if (awaitSites.includes(site)) {
    assert.equal(ts.isAwaitExpression(node), Boolean(flags & AwaitContext), text)
    assert.equal(identifier, !(flags & AwaitContext), text)
    missingAwaits.delete(context + '.' + site + ext)
  }
}
assert.equal(missingAwaits.size, 0, `Missing await cases for ${[...missingAwaits].join(', ')}`)

const yieldLabel = node => node.asteriskToken ? 'delegate' : node.expression ? 'value' : 'bare'
const missingYields = new Set([...functions].flatMap(([ctx, flags]) =>
  (flags & YieldContext ? ['bare', 'value', 'delegate'] : ['miss', 'value']).flatMap(label =>
    [ctx + '.' + label + '.ts', ctx + '.' + label + '.tsx'])))
for (const { name, text, context, tree, trace, marks } of yields) {
  const { file, node } = returnOperand(name, text, context)
  let label = 'miss'
  if (ts.isYieldExpression(node)) {
    label = yieldLabel(node)
    assert.deepEqual(projectFull(file, layouts, node), tree, text)
    compareTrace(file, trace, node)
    for (const [goal, row] of trace) assert.equal(goal, row.startsWith('regex\t') ? 'regex' : 'normal', text)
    const view = sourceView(file)
    const span = [view.offset(node.getFullStart()), view.offset(node.end)]
    assert.deepEqual(marks, [['yield_expression.' + label, ...span]], text)
  } else {
    assert.deepEqual([tree, trace, marks], [null, [], []], text)
  }
  missingYields.delete(context + '.' + label + name.slice(name.lastIndexOf('.')))
}
assert.equal(missingYields.size, 0, `Missing yield cases for ${[...missingYields].join(', ')}`)

const missingChains = new Set([...functions].flatMap(([ctx, flags]) =>
  ['nested', 'comma', flags & YieldContext ? 'delegate' : 'identifier'].flatMap(label =>
    [ctx + '.' + label + '.ts', ctx + '.' + label + '.tsx'])))
for (const { name, text, context, tree, trace, marks } of yieldChains) {
  const { file, node } = returnOperand(name, text, context)
  assert.deepEqual(projectFull(file, layouts, node), tree, text)
  compareTrace(file, trace, node)
  for (const [goal, row] of trace) assert.equal(goal, row.startsWith('regex\t') ? 'regex' : 'normal', text)
  const view = sourceView(file)
  const expected = []
  const cover = label => missingChains.delete(context + '.' + label + name.slice(name.lastIndexOf('.')))
  function visit(n) {
    if (ts.isYieldExpression(n)) {
      const span = [view.offset(n.getFullStart()), view.offset(n.end)]
      expected.push(['assignment_expression.yield', ...span], ['yield_expression.' + yieldLabel(n), ...span])
      if (n.asteriskToken) cover('delegate')
      if (n.expression && ts.isYieldExpression(n.expression)) cover('nested')
    }
    if (ts.isIdentifier(n) && n.text === 'yield') cover('identifier')
    ts.forEachChild(n, visit)
  }
  visit(node)
  assert.deepEqual(marks, expected, text)
  if (ts.isBinaryExpression(node) && node.operatorToken.kind === k.CommaToken &&
      ts.isYieldExpression(node.left) && node.left.expression?.operatorToken?.kind === k.EqualsToken) cover('comma')
}
assert.equal(missingChains.size, 0, `Missing yield chains for ${[...missingChains].join(', ')}`)

const typeKeywords = ['any', 'unknown', 'string', 'number', 'bigint', 'symbol', 'boolean',
  'undefined', 'never', 'object', 'void']
const typeLiterals = new Map([...literalKinds].filter(([label]) => label !== 'regex')
  .map(([label, kind]) => [kind, label]))
typeLiterals.set(k.NoSubstitutionTemplateLiteral, 'template')
const typeOperators = [k.KeyOfKeyword, k.UniqueKeyword, k.ReadonlyKeyword]
const modifierKinds = Array.from({ length: k.Count }, (_, kind) => kind).filter(ts.isModifierKind)
assert.deepEqual(typeOperators.map(tokenName), ['kwKeyof', 'kwUnique', 'kwReadonly'])
const conditionalKeys = ['checkType', 'extendsType', 'trueType', 'falseType']
assert.deepEqual(layouts.get('ConditionalType'), [conditionalKeys, conditionalKeys.map(key => [key, 'child'])])
const predicateFields = [['assertsModifier', 'optional'], ['parameterName', 'child'], ['type', 'optional']]
assert.deepEqual(layouts.get('TypePredicate'), [predicateFields.map(([key]) => key), predicateFields])
assert.deepEqual(layouts.get('AssertsKeyword'), [[], []])
assert.deepEqual(layouts.get('InferType'), [['typeParameter'], [['typeParameter', 'child']]])
const parameterFields = [['modifiers', 'optionalMany'], ['name', 'child'], ['constraint', 'optional'],
  ['default', 'optional'], ['expression', 'optional']]
assert.deepEqual(layouts.get('TypeParameter'), [parameterFields.map(([key]) => key), parameterFields])
assert.deepEqual(layouts.get('TypeOperator'), [
  ['operator', 'type'], [['operator', 'token'], ['type', 'child']],
])
assert.deepEqual(layouts.get('TypeQuery'), [
  ['exprName', 'typeArguments'], [['exprName', 'child'], ['typeArguments', 'optionalMany']],
])
assert.deepEqual(layouts.get('ArrayType'), [['elementType'], [['elementType', 'child']]])
assert.deepEqual(layouts.get('TupleType'), [['elements'], [['elements', 'many']]])
const memberFields = [['dotDotDotToken', 'optional'], ['name', 'child'],
  ['questionToken', 'optional'], ['type', 'child']]
assert.deepEqual(layouts.get('NamedTupleMember'), [memberFields.map(([key]) => key), memberFields])
for (const kind of ['RestType', 'OptionalType', 'JSDocOptionalType', 'JSDocVariadicType']) {
  assert.deepEqual(layouts.get(kind), [['type'], [['type', 'child']]])
}
assert.deepEqual(layouts.get('JSDocFunctionType'), [
  ['parameters', 'type', 'typeArguments'], [['parameters', 'many'], ['type', 'optional'], ['typeArguments', 'absent']],
])
assert.deepEqual(layouts.get('JSDocNamepathType'), [['type'], [['type', 'absent']]])
assert.deepEqual(layouts.get('IndexedAccessType'), [
  ['objectType', 'indexType'], [['objectType', 'child'], ['indexType', 'child']],
])
for (const kind of ['JSDocNullableType', 'JSDocNonNullableType']) {
  assert.deepEqual(layouts.get(kind), [['type', 'postfix'], [['type', 'child'], ['postfix', 'flag']]])
}
for (const kind of ['JSDocAllType', 'JSDocUnknownType']) assert.deepEqual(layouts.get(kind), [[], []])
const referenceIds = ['primary_type.reference', 'type_reference.entity', 'entity_name.head',
  'entity_name.qualified', 'entity_name.type_dot', 'qualified_name.dot', 'identifier_or_keyword.hash',
  'type_reference.arguments', 'type_arguments.list', 'type_argument.type',
  ...typeKeywords.filter(word => word !== 'void').map(word => 'dot.' + word)]
const typeNodeKinds = new Set()
for (let kind = k.FirstTypeNode; kind <= k.LastTypeNode; kind++) typeNodeKinds.add(kind)
for (let kind = k.JSDocAllType; kind <= k.JSDocNamepathType; kind++) typeNodeKinds.add(kind)
const missingTypes = new Set([...typeKeywords, ...typeLiterals.values(), ...callableErrors.keys(),
  ...[...typeNodeKinds].map(kind => 'kind.' + projectKind(kind)), 'operatorNew',
  'negative_number', 'negative_bigint',
  'type.constructor', 'constructor_type.new', 'constructor_type.abstract', 'constructorGeneric',
  'constructorEmpty', 'constructorEscape', 'constructorAlias',
  'type.function', 'function_type.generic', 'function_type.parenthesized', 'functionAlias', 'splitTypeOpen',
  'parameter.modifiers', 'decorator.at', 'staticName', 'escapedName', 1433,
  'conditional_type.extends', 'conditionalBound', 'conditionalArms', 'conditionalBreak',
  'primary_type.this_predicate', 'type_predicate.this', 'primary_type.asserts',
  'type_or_predicate.type', 'type_or_predicate.predicate', 'type_predicate.name', 'nestedPredicate',
  'signature_return.colon', 'signature_return.arrow', 'signatureBound', 'signaturePredicateBound',
  'signature1110', 'signature1260', 'signatureNested',
  'return1110', 'return1260', 'return18016',
  'asserts_predicate.name', 'asserts_predicate.this', 'asserts_predicate.is', 'assertsOnly',
  'type_operator.infer', 'infer_type.parameter', 'infer_type.constraint', 'inferBound', 'inferCheck', 'inferRollback',
  'primary_type.object', 'type_literal.braces', 'type_member_list.list', 'emptyObjectType', 'property_name.private',
  'type_member.signature', 'type_member.modifiers', 'type_member.accessor', 'type_member.index', 'type_member.named',
  'primary_type.mapped', 'mapped_type.braces', 'mapped_type_parameter.in', 'remap.as', 'mappedMembers', 'mappedEmpty',
  'readonly_modifier.readonly', 'readonly_modifier.plus', 'readonly_modifier.minus',
  'optional_modifier.question', 'optional_modifier.plus', 'optional_modifier.minus',
  'primary_type.template', 'template_literal_type.substituted',
  'template_type_span.type', 'template_type_span.middle', 'template_type_span.tail',
  'primary_type.import', 'import_type.plain', 'import_type.typeof', 'import_type_body.parentheses',
  'import_type_body.qualifier', 'import_type_body.arguments', 'import_type_attributes.options',
  'import_attributes.with_colon', 'import_attributes.assert_colon', 'attribute_entry.name', 'attribute_entry.string',
  'importEmpty', 'importBareArguments', 'attributeMultiLine', 'attributeComma', 1478,
  'primary_type.tuple', 'tuple_type.brackets', 'tuple_element.unnamed', 'tuple_element_type.element',
  'tuple_element_type.rest', 'rest_type.dots', 'optional_type.type', 'optional_type.question',
  'tuple_element.named', 'named_tuple_member.rest', 'named_tuple_member.optional', 'named_tuple_member.name',
  'emptyTuple', 'tupleComma',
  'union_type.leading', 'union_type.more', 'intersection_type.leading', 'intersection_type.more',
  'nestedTypeOperator', ...typeOperators.map(op => 'type_operator.' + ts.tokenToString(op)),
  'primary_type.query', 'type_query.name', 'type_query.arguments', 'queryAbsent', 'queryEmpty', 'queryNested',
  'postfix_type.array', 'postfix_type.indexed', 'postfix_type.nullable', 'postfix_type.non_nullable', 'mixedPostfix',
  'primary_type.all', 'primary_type.question', 'primary_type.bang', 'jsdoc_all_type.star',
  'jsdoc_question_type.unknown', 'jsdoc_question_type.nullable', 'jsdoc_non_nullable_type.bang',
  'primary_type.jsdoc_function', 'jsdoc_function_type.reference', 'jsdoc_function_type.signature',
  'jsdoc_parameters.list', 'jsdoc_parameter.unnamed', 'jsdoc_parameter.this', 'jsdoc_parameter.new',
  'jsdoc_parameter_type.type', 'jsdoc_parameter_type.variadic', 'jsdoc_parameter_type.optional',
  'jsdoc_parameter_type.namepath', 'jsdoc_namepath_type.module', 'namepathSpace', 1199, 1126,
  'jsdocStar', 'jsdocNestedStar', 'jsdocMultipleStars', 'jsdocStarError',
  'this', 'group', 'loop', 'async', 1260, 1110, 1003, 1005, 1125, 6189, 1177, 1178, ...referenceIds]
  .flatMap(label => [label + '.ts', label + '.tsx']))
function inferPrefix(name, text) {
  const file = parse(name, text)
  const node = file.statements[0].declarationList.declarations[0].type
  assert.ok(ts.isInferTypeNode(node) && node.typeParameter.constraint === undefined, text)
  const scanner = ts.createScanner(file.languageVersion, true, file.languageVariant, text, undefined, node.end)
  assert.equal(scanner.scan(), k.ExtendsKeyword, text)
  assert.ok(scanner.hasPrecedingLineBreak(), text)
  const [first] = file.parseDiagnostics
  const view = sourceView(file)
  assert.equal(first?.code, 1128, text)
  const span = [view.offset(scanner.getTokenStart()), view.offset(scanner.getTextPos())]
  assert.deepEqual(view.diagnostic(first), span, text)
  function syntax(n) {
    const fields = syntaxKeys(n.getSourceFile(), n)
      .map(key => [key, n[key]?.kind === undefined ? n[key] : syntax(n[key])])
    return [n.kind, n.pos, n.end, n.flags, fields]
  }
  const prefix = parse(name, text.slice(0, node.end))
  assert.deepEqual(syntax(node), syntax(prefix.statements[0].declarationList.declarations[0].type), text)
  return prefix
}

const typeCases = types.concat(inferRollbacks.map(sample => ({ ...sample, rollback: true })),
  returns.map(sample => ({ ...sample, returnType: true })),
  signatureReturns.map(sample => ({ ...sample, returnType: true, signature: true })))
for (const sample of typeCases) {
  const { name, text, tree, marks, code, start, error, rollback, returnType, signature } = sample
  let file = rollback ? inferPrefix(name, text) : parse(name, text)
  let { trace } = sample
  function cover(label) {
    if (!file.isDeclarationFile) missingTypes.delete(label + name.slice(name.lastIndexOf('.')))
  }
  if (code) {
    const first = checkFirstError(file, code, start, error)
    if (code === 1005 && text.includes('function(module:x ,')) {
      assert.equal(first.start, text.indexOf(' ,'), text)
      cover('namepathSpace')
    }
    if (code === 1005 && text.includes('number\n* * |')) {
      assert.equal(first.start, text.lastIndexOf('*'), text)
      cover('jsdocStarError')
    }
    if (code === 1260 && ts.isConstructorTypeNode(ts.getTokenAtPosition(file, first.start).parent)) {
      cover('constructorEscape')
    }
    if (returnType) assert.equal(file.parseDiagnostics.length, 1, text)
    cover(signature ? 'signature' + code : returnType ? 'return' + code : code)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  if (trace.some(([goal, row]) => goal === 'normal' && row.startsWith('star\t')) &&
      ts.isVariableStatement(file.statements[0]) && !signature) {
    const root = file.statements[0].declarationList.declarations[0].type
    const checked = jsdocTrace(file, root, trace)
    if (checked.skipped) {
      cover('jsdocStar')
      if (checked.skipped > 1) cover('jsdocMultipleStars')
      if (text.includes('function(function(')) cover('jsdocNestedStar')
      file = checked.file
      trace = checked.trace
    }
  }
  const view = sourceView(file)
  const [outer] = file.statements
  const stmt = ts.isFunctionDeclaration(outer) && outer.body ? outer.body.statements[0] : outer
  const loop = ts.isForStatement(stmt)
  const declared = ts.isFunctionDeclaration(stmt) || ts.isTypeAliasDeclaration(stmt) ? stmt.type :
    (loop ? stmt.initializer : stmt.declarationList).declarations[0].type
  const node = signature && !ts.isFunctionDeclaration(stmt) ? (declared.extendsType ?? declared).type : declared
  if (rollback) cover('inferRollback')
  if (!returnType && (loop || stmt !== outer)) cover(loop ? 'loop' : 'async')
  assert.deepEqual(projectFull(file, layouts, node), tree, text)
  const expected = typeMarks(file, view, node, cover, returnType)
  if (signature) {
    const parent = node.parent
    const arrow = ts.isFunctionTypeNode(parent)
    const children = parent.getChildren(file)
    const index = children.indexOf(node)
    const [close, delimiter] = children.slice(index - 2, index)
    assert.deepEqual([close.kind, delimiter.kind, delimiter.pos, delimiter.end],
      [k.CloseParenToken, arrow ? k.EqualsGreaterThanToken : k.ColonToken, close.end, node.pos], text)
    assert.equal(trace[0][0], 'normal', text)
    compareTrace(file, trace.slice(0, 1), delimiter)
    const label = arrow ? 'signature_return.arrow' : 'signature_return.colon'
    expected.unshift([label, view.offset(delimiter.pos), view.offset(node.end)])
    cover(label)
    const active = ts.NodeFlags.YieldContext | ts.NodeFlags.AwaitContext
    if (stmt !== outer && (node.flags & active) === active) cover('signatureNested')
    if (parent.parent.extendsType === parent) {
      const bit = ts.NodeFlags.DisallowConditionalTypesContext
      const predicate = ts.isTypePredicateNode(node)
      const target = predicate ? node.type : node
      assert.deepEqual([parent.flags & bit, node.flags & bit], [bit, 0], text)
      if (target) assert.equal(target.flags & bit, 0, text)
      if (target && ts.isConditionalTypeNode(target)) cover(predicate ? 'signaturePredicateBound' : 'signatureBound')
    }
  }
  const body = signature ? trace.slice(1) : trace
  compareTrace(file, body, node)
  assert.deepEqual(body.map(([goal]) => goal), typeGoals(file, node), text)
  assert.deepEqual(marks, expected, text)
  function witness(n) {
    if (typeNodeKinds.has(n.kind)) cover('kind.' + projectKind(n.kind))
    if (ts.isTypeOperatorNode(n) && ts.isTypeReferenceNode(n.type) &&
        ts.isIdentifier(n.type.typeName) && n.type.typeName.text === 'new') cover('operatorNew')
    ts.forEachChild(n, witness)
  }
  witness(node)
}
assert.equal(missingTypes.size, 0, `Missing types for ${[...missingTypes].join(', ')}`)

const jsdocCodes = new Map([
  ['documentation_only', 8020], ['prefix', 17020], ['postfix', 17019], ['dotted_arguments', 8020],
])
const jsdocDiagnostics = new Set(jsdocCodes.values())
const missingJSDoc = new Set([...jsdocCodes.keys(), 'clean'].flatMap(id => [id + '.ts', id + '.tsx']))
for (const { name, text, tree, issue } of jsdocChecks) {
  const file = parse(name, text)
  assert.deepEqual(file.parseDiagnostics, [], text)
  const node = file.statements[0].declarationList.declarations[0].type
  assert.deepEqual(projectFull(file, layouts, node), tree, text)
  const { syntactic, later } = diagnostics(file)
  assert.deepEqual(syntactic, [], text)
  const first = later.find(d => jsdocDiagnostics.has(d.code))
  const actual = first ? [first.code, ...sourceView(file).diagnostic(first)] : null
  const expected = issue ? [jsdocCodes.get(issue[0]), issue[1], issue[2]] : null
  assert.deepEqual(actual, expected, text)
  missingJSDoc.delete((issue?.[0] ?? 'clean') + name.slice(name.lastIndexOf('.')))
}
assert.equal(missingJSDoc.size, 0, `Missing JSDoc checks for ${[...missingJSDoc].join(', ')}`)

function signatureMember(n) {
  return ts.isCallSignatureDeclaration(n) || ts.isConstructSignatureDeclaration(n) || ts.isMethodSignature(n) || ts.isAccessor(n)
}

const signatures = [
  [callSignatures, n => ts.isCallSignatureDeclaration(n) || ts.isConstructSignatureDeclaration(n)],
  [namedSignatures, n => ts.isPropertySignature(n) || ts.isMethodSignature(n)],
  [indexSignatures, ts.isIndexSignatureDeclaration],
  [accessorSignatures, ts.isAccessor],
].flatMap(([samples, accepts]) => samples.map(sample => ({ ...sample, accepts })))
const missingSignatures = new Set(['call_signature.call', 'call_signature.construct', 'signature_return.colon',
  'accessor_signature.getter', 'accessor_signature.setter', 'accessorGeneric', 'accessorEmpty', 'namedGet', 'namedSet',
  'index_signature.brackets', 'index_parameters.brackets', 'emptyIndex', 'optionalIndex', 'trailingIndex',
  'named_signature.name', 'named_signature.optional', 'named_signature.method', 'named_signature.property',
  'initializer.equal', 'annotation.colon', 'methodGeneric', 'methodEmpty', 1110, 1109,
  'type_member_terminator.comma', 'terminator.explicit', 'automatic_semicolon.line_break',
  'automatic_semicolon.close_brace', 'type_predicate.name', 'empty', 'generic', 1005, 1260]
  .flatMap(label => ['ts', 'tsx', 'd.ts'].map(ext => label + '.' + ext)))
for (const { name, text, tree, trace, marks, code, start, error, accepts } of signatures) {
  const file = parse(name, text)
  const ext = name.slice(name.indexOf('.'))
  const cover = id => missingSignatures.delete(id + ext)
  if (code) {
    assert.equal(file.parseDiagnostics.length, 1, text)
    const first = checkFirstError(file, code, start, error)
    if (code === 1005) assert.equal(first.messageText, text.includes('=>') ? "':' expected." : "';' expected.", text)
    cover(code)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  const [stmt] = file.statements
  const [n] = (stmt.type ?? stmt).members
  assert.ok(accepts(n), text)
  assert.equal(n.body, undefined, text)
  if (ts.isMethodSignature(n) && n.name.text === 'get') cover('namedGet')
  if (ts.isPropertySignature(n) && n.name.text === 'set') cover('namedSet')
  assert.equal(n.typeArguments, undefined, text)
  if (n.typeParameters) cover(n.typeParameters.length ? 'generic' : 'empty')
  const view = sourceView(file)
  assert.deepEqual(projectFull(file, layouts, n), tree, text)
  compareTrace(file, trace, n)
  assert.deepEqual(trace.map(([goal]) => goal), typeGoals(file, n), text)
  assert.deepEqual(marks, typeMarks(file, view, n, cover), text)
}
assert.equal(missingSignatures.size, 0, `Missing signatures for ${[...missingSignatures].join(', ')}`)

function moduleStatement(n) {
  return ts.isImportDeclaration(n) || ts.isImportEqualsDeclaration(n) ||
    ts.isExportDeclaration(n) || ts.isExportAssignment(n) || ts.isNamespaceExportDeclaration(n)
}

function declarationKind(n) {
  return ts.isTypeAliasDeclaration(n) || ts.isInterfaceDeclaration(n) || ts.isFunctionDeclaration(n) ||
    ts.isClassDeclaration(n) || ts.isEnumDeclaration(n) || ts.isModuleDeclaration(n) || moduleStatement(n)
}

function valueCallable(n) {
  return ts.isFunctionDeclaration(n) || ts.isFunctionExpression(n) || ts.isArrowFunction(n) ||
    ts.isMethodDeclaration(n) || ts.isConstructorDeclaration(n) ||
    (ts.isAccessor(n) && (ts.isObjectLiteralExpression(n.parent) || ts.isClassLike(n.parent)))
}

function signatureContext(n) {
  const exported = (ts.isFunctionDeclaration(n) || ts.isClassLike(n)) && n.modifiers?.some(m => m.kind === k.ExportKeyword)
  return (n.flags & (YieldContext | AwaitContext)) | (exported ? AwaitContext : 0)
}

function callableFlags(n) {
  if (!valueCallable(n) || ts.isAccessor(n) || ts.isConstructorDeclaration(n)) return 0
  const async = n.modifiers?.some(m => m.kind === k.AsyncKeyword)
  return (async ? AwaitContext : 0) | (n.asteriskToken ? YieldContext : 0)
}

const missingDeclarations = new Set([
  'await_using_declaration.await_using', 'break_statement.jump', 'case_block.braces', 'case_clause.case',
  'catch_clause.bare', 'catch_clause.binding', 'continue_statement.jump', 'debugger_statement.debugger',
  'declaration_list.await_using', 'declaration_list.const', 'declaration_list.let', 'declaration_list.using',
  'declaration_list.var', 'default_clause.default', 'definite_assignment.bang', 'do_statement.loop',
  'do_while_terminator.ordinary', 'do_while_terminator.same_line', 'finally_clause.finally',
  'for_binding.declaration', 'for_init.binding', 'for_init.expression', 'for_separator.explicit',
  'for_statement.classic', 'for_statement.head', 'for_statement.in', 'for_statement.of', 'if_statement.else',
  'if_statement.then', 'iteration_statement.do', 'iteration_statement.for', 'iteration_statement.while',
  'label_identifier.name', 'labelled_statement.label', 'return_statement.return', 'statement.break',
  'statement.continue', 'statement.debugger', 'statement.if', 'statement.iteration', 'statement.label',
  'statement.return', 'statement.switch', 'statement.throw', 'statement.try', 'statement.variable',
  'statement.with', 'switch_statement.switch', 'throw_statement.expression', 'throw_statement.line_break',
  'try_statement.try', 'using_declaration.using', 'variable_declaration.binding',
  'variable_statement.await_using', 'variable_statement.const', 'variable_statement.let',
  'variable_statement.using', 'variable_statement.var', 'while_statement.loop', 'with_statement.body',
  1472,
  'module_export_name.name', 'module_export_name.string', 'import_specifier.value', 'import_specifier.alias',
  'import_specifier.type', 'import_specifier.type_alias', 'export_specifier.value', 'export_specifier.alias',
  'export_specifier.type', 'export_specifier.type_alias', 'named_imports.braces', 'named_exports.braces',
  'namespace_import.star', 'named_bindings.namespace', 'named_bindings.named', 'import_clause.ordinary',
  'import_clause.type', 'import_clause.defer', 'module_specifier.string', 'module_specifier.expression',
  'import_declaration.side_effect', 'import_declaration.clause', 'import_declaration.deferred_side_effect',
  'module_reference.external', 'module_reference.name', 'module_reference.dot', 'module_reference.type_dot',
  'external_module_reference.require', 'import_equals_declaration.ordinary', 'import_equals_declaration.type',
  'namespace_export.star', 'export_clause.named', 'export_clause.namespace', 'export_declaration.star',
  'export_declaration.named', 'export_declaration.namespace', 'export_default.expression',
  'export_assignment.equals', 'namespace_export_declaration.namespace', 'exported_declaration.named',
  'exported_declaration.default', 'module_attributes.with', 'module_attributes.assert', 'assert_clause.assert',
  'declaration.statement', 'type_alias_declaration.alias', 'type_alias_body.intrinsic', 'type_alias_body.type',
  'interface_declaration.interface', 'heritage_clause.extends', 'heritage_clause.implements', 'heritage_element.base',
  'enum_declaration.enum', 'enum_member.named', 'module_declaration.named', 'module_declaration.ambient',
  'module_declaration.global', 'namespace_body.namespace', 'namespace_body.module', 'namespace_segment.dot',
  'ambient_module.quoted', 'global_augmentation.global', 'module_block.braces', 'block.braces',
  'statement_list.items', 'statement_list_item.statement', 'statement.empty', 'statement.block',
  'statement.declaration', 'statement.expression', 'empty_statement.semicolon', 'expression_statement.value',
  'modifier.const', 'initializer.equal', 'property_name.computed', 'property_name.private',
  1132, 1003, 1109, 1128, 1357, 18024,
  'left_hand_side.instantiation', 'type_arguments.list', 'automatic_semicolon.eof', 'automatic_semicolon.close_brace',
  'automatic_semicolon.line_break', 'terminator.explicit', 'declare', 'miss', 'nested', 1110, 1005, 1142, 1260, 1176,
].flatMap(label => ['ts', 'tsx', 'd.ts'].map(ext => label + '.' + ext)))
for (const { name, text, tree, trace, marks, code, start, error, miss, privateEnumNames } of declarations) {
  const file = parse(name, text)
  const ext = file.isDeclarationFile ? 'd.ts' : file.scriptKind === ts.ScriptKind.TSX ? 'tsx' : 'ts'
  const cover = id => missingDeclarations.delete(id + '.' + ext)
  if (code) {
    checkFirstError(file, code, start, error)
    cover(code)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  const [outer] = file.statements
  if (miss) {
    assert.ok(ts.isExpressionStatement(outer), text)
    cover('miss')
    continue
  }
  const n = ts.isFunctionDeclaration(outer) ? outer.body.statements[0] : outer
  assert.ok(declarationKind(n), text)
  if (n !== outer) cover('nested')
  if (n.modifiers?.some(m => m.kind === k.DeclareKeyword)) {
    assert.ok(n.flags & ts.NodeFlags.Ambient, text)
    cover('declare')
  }
  assert.deepEqual(projectFull(file, layouts, n), tree, text)
  compareTrace(file, trace, n)
  assert.deepEqual(trace.map(([goal]) => goal), typeGoals(file, n), text)
  assert.deepEqual(marks, typeMarks(file, sourceView(file), n, cover), text)
  const view = sourceView(file)
  const names = []
  function collect(node) {
    if (ts.isEnumMember(node) && ts.isPrivateIdentifier(node.name)) names.push(view.span(node.name))
    ts.forEachChild(node, collect)
  }
  collect(n)
  assert.deepEqual(names, privateEnumNames, text)
  if (names.length) {
    const { syntactic, later } = diagnostics(file)
    assert.deepEqual(syntactic, [], text)
    assert.deepEqual(later.filter(d => d.code === 18024).map(d =>
      [view.offset(d.start), view.offset(d.start + d.length)]), privateEnumNames, text)
    cover(18024)
  }
  if (text.endsWith('interface I implements A {}')) {
    const { syntactic, later } = diagnostics(file)
    assert.deepEqual(syntactic, [], text)
    assert.ok(later.some(d => d.code === 1176), text)
    cover(1176)
  }
}
assert.equal(missingDeclarations.size, 0, `Missing declarations for ${[...missingDeclarations].join(', ')}`)

const missingArrows = new Set([
  'assignment_expression.arrow', 'arrow_function.simple', 'arrow_function.async_simple',
  'arrow_function.parenthesized', 'arrow_function.async_parenthesized', 'arrow_function.generic',
  'arrow_function.async_generic', 'async_arrow_head.async', 'single_parameter.identifier',
  'generic_arrow_head.parameters', 'parenthesized_head.parameters', 'return_annotation.colon',
  'concise_body.expression', 'concise_body.block', 'type_predicate.name', 'rollback', 'nested', 1109, 1005,
].flatMap(label => ['ts', 'tsx', 'd.ts'].map(ext => label + '.' + ext)))
missingArrows.add('jsx.tsx')
for (const { name, text, tree, trace, marks, code, start, error, miss } of arrows) {
  const file = parse(name, text)
  const ext = name.slice(name.indexOf('.'))
  const cover = id => missingArrows.delete(id + ext)
  if (code) {
    checkFirstError(file, code, start, error)
    cover(code)
    continue
  }
  const [outer] = file.statements
  const stmt = ts.isFunctionDeclaration(outer) ? outer.body.statements[0] : outer
  const n = stmt.declarationList.declarations[0].initializer
  if (miss) {
    assert.ok(n && !ts.isArrowFunction(n), text)
    if (ts.isJsxElement(n) || ts.isJsxSelfClosingElement(n)) cover('jsx')
    cover('rollback')
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  assert.equal(file.statements.length, 1, text)
  if (stmt !== outer) cover('nested')
  const view = sourceView(file)
  assert.deepEqual(projectFull(file, layouts, n), tree, text)
  compareTrace(file, trace, n)
  assert.deepEqual(trace.map(([goal]) => goal), typeGoals(file, n), text)
  const expected = typeMarks(file, view, n, cover, 'assignment')
  assert.deepEqual(marks, expected, text)
  for (const [id] of expected) cover(id)
}
assert.equal(missingArrows.size, 0, `Missing arrows for ${[...missingArrows].join(', ')}`)

const missingClasses = new Set([
  'class_declaration.class', 'class_expression.class', 'primary_expression.class', 'class_body.braces',
  'class_element.empty', 'class_element.modifiers', 'class_element.static_block', 'class_element.getter',
  'class_element.setter', 'class_element.constructor', 'class_element.index', 'class_element.method',
  'class_element.property', 'class_element.accessor', 'constructor_declaration.keyword',
  'constructor_declaration.quoted', 'property_declaration.field', 'auto_accessor.accessor',
  'static_block.block', 'semicolon_element.semicolon', 'property_name.private', 'property_access.private',
  'private_name.hash', 'definite_assignment.bang', 'automatic_semicolon.line_break',
  'nestedDeclaration', 'nestedExpression', 1005, 1434, 1436, 1441, 1442,
].flatMap(label => ['ts', 'tsx', 'd.ts'].map(ext => label + '.' + ext)))
const missingCallables = new Set([
  ...['function_declaration', 'function_expression', 'method_declaration'].flatMap(rule =>
    ['ordinary', 'generator', 'async', 'async_generator'].map(label => rule + '.' + label)),
  'function_body.block', 'primary_expression.function', 'get_accessor.getter', 'set_accessor.setter',
  'accessor_signature.getter_body', 'accessor_signature.setter_body',
  'property.getter', 'property.setter', 'property.method', 'property.assignment',
  'property.shorthand', 'property.default', 'property.spread', 'yield_expression.bare',
  'yield_expression.value', 'yield_expression.delegate', 'terminator.explicit', 'automatic_semicolon.eof',
  'exported_declaration.default', 'exported_declaration.named', 'modifier.declare',
  'nestedDeclaration', 'nestedExpression', 'separated', 1003, 1005, 1136, 1144,
].flatMap(label => ['ts', 'tsx', 'd.ts'].map(ext => label + '.' + ext)))
for (const { name, text, tree, trace, marks, code, start, error, nested, miss } of [...callables, ...classes]) {
  const file = parse(name, text)
  const ext = name.slice(name.indexOf('.'))
  const missing = name.startsWith('class') ? missingClasses : missingCallables
  const cover = id => missing.delete(id + ext)
  if (code) {
    checkFirstError(file, code, start, error)
    cover(code)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  const [outer, second] = file.statements
  if (miss) {
    assert.ok(ts.isExpressionStatement(outer) && ts.isIdentifier(outer.expression), text)
    assert.equal(outer.expression.text, 'async', text)
    assert.ok(ts.isFunctionDeclaration(second) && !second.modifiers, text)
    cover('separated')
    continue
  }
  assert.equal(file.statements.length, 1, text)
  const stmt = nested ? outer.body.statements[0] : outer
  const value = ts.isVariableStatement(stmt)
  const n = value ? stmt.declarationList.declarations[0].initializer : stmt
  if (nested) cover(value ? 'nestedExpression' : 'nestedDeclaration')
  assert.deepEqual(projectFull(file, layouts, n), tree, text)
  compareTrace(file, trace, n)
  assert.deepEqual(trace.map(([goal]) => goal), typeGoals(file, n), text)
  const expected = typeMarks(file, sourceView(file), n, cover, value ? 'assignment' : false)
  assert.deepEqual(marks, expected, text)
  for (const [id] of expected) cover(id)
}
assert.equal(missingCallables.size, 0, `Missing callables for ${[...missingCallables].join(', ')}`)
assert.equal(missingClasses.size, 0, `Missing classes for ${[...missingClasses].join(', ')}`)

const missingJsx = new Set([
  'jsx_tag_name.identifier', 'jsx_tag_name.this', 'jsx_tag_name.namespace', 'jsx_tag_name.member',
  'jsx_member_name.dot', 'jsx_namespaced_name.colon', 'jsx_attribute_name.identifier',
  'jsx_attribute_name.namespace', 'jsx_opening_element.head', 'jsx_opening_element.open',
  'jsx_opening_element.self_closing', 'jsx_closing_element.tag', 'jsx_attributes.list',
  'jsx_attribute.name', 'jsx_attribute.value', 'jsx_attribute_value.string', 'jsx_attribute_value.expression',
  'jsx_attribute_value.element', 'jsx_attribute_value.fragment', 'jsx_spread_attribute.spread',
  'jsx_expression.container', 'jsx_spread_child.spread', 'jsx_child.text', 'jsx_child.whitespace',
  'jsx_child.expression', 'jsx_child.spread', 'jsx_child.element', 'jsx_child.fragment',
  'jsx_element.tag', 'jsx_fragment.fragment', 'jsx_opening_fragment.open', 'jsx_closing_fragment.close',
  'jsx_children.list', 'update_expression.jsx', 'unary_expression.jsx',
])
const missingJsxErrors = new Set([1003, 1005, 1109, 1145, 1381, 1382, 2657, 17002, 17008, 17014, 17015, 17021])
for (const { name, text, pos, tree, trace, marks, nested, code, error, start } of jsx) {
  const file = parse(name, text)
  if (code) {
    checkFirstError(file, code, start, error)
    rustRule(file, 'assignment_expression_deep', pos, { error, offset: start }, [])
    missingJsxErrors.delete(code)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  assert.equal(file.statements.length, 1, text)
  const [outer] = file.statements
  const stmt = nested ? outer.body.statements[0] : outer
  const n = stmt.declarationList.declarations[0].initializer
  assert.equal(pos, sourceView(file).offset(n.pos), text)
  rustRule(file, 'assignment_expression_deep', pos, tree, trace, nested ? 'asyncGenerator' : 'ordinary')
  assert.deepEqual(projectFull(file, layouts, n), tree, text)
  compareTrace(file, trace, n)
  assert.deepEqual(trace.map(([goal]) => goal), typeGoals(file, n), text)
  const expected = typeMarks(file, sourceView(file), n, undefined, 'assignment')
  assert.deepEqual(marks, expected, text)
  for (const [id] of expected) missingJsx.delete(id)
}
assert.equal(missingJsx.size, 0, `Missing JSX for ${[...missingJsx].join(', ')}`)
assert.equal(missingJsxErrors.size, 0, `Missing JSX errors for ${[...missingJsxErrors].join(', ')}`)

const angleKinds = {
  a: k.TypeAssertionExpression, b: k.ArrowFunction, c: k.ArrowFunction,
  d: k.ArrowFunction, e: k.ArrowFunction, f: k.BinaryExpression,
  g: k.CallExpression, h: k.JsxElement, i: k.BinaryExpression,
}
const angleErrors = { a: 17008, b: 1382, d: 1005, e: 1110, h: 1005, j: 1005 }
const angleRows = new Set()
for (const { name, label, text, tree, trace, marks, stop, start, error } of angles) {
  const ext = name.slice(name.lastIndexOf('.') + 1)
  const file = parse(name, text)
  const invalid = (ext === 'tsx' ? 'abj' : 'dehj').includes(label)
  const key = ext + ':' + text
  assert.ok(!angleRows.has(key), key)
  angleRows.add(key)
  assert.equal(!tree, invalid, key)
  assert.equal(file.parseDiagnostics.length > 0, invalid, key)
  if (invalid) {
    checkFirstError(file, angleErrors[label], start, error)
    rustRule(file, 'statement_list_deep', 0, { error, offset: start }, [])
    continue
  }
  assert.equal(file.statements.length, 1, key)
  const [stmt] = file.statements
  const n = stmt.declarationList.declarations[0].initializer
  assert.equal(n.kind, angleKinds[label], key)
  assert.deepEqual(projectFull(file, layouts, stmt), tree, key)
  assert.equal(stop, sourceView(file).offset(stmt.end), key)
  rustRule(file, 'statement_list_deep', 0, { span: [0, stop], values: [tree], trailingComma: false },
    trace.slice(0, -1))
  compareTrace(file, trace)
  assert.deepEqual(trace.map(([goal]) => goal), [...typeGoals(file, stmt), 'normal'], key)
  const ids = new Set(marks.map(([id]) => id))
  assert.equal(ids.has('type_assertion.angle'), label === 'a', key)
  assert.equal(ids.has('type_arguments_in_expression.list'), label === 'g', key)
  assert.equal(ids.has('assignment_expression.arrow'), 'bcde'.includes(label), key)
  assert.equal(ids.has('update_expression.jsx'), 'deh'.includes(label), key)
  assert.equal(ids.has('relational.less'), 'fi'.includes(label), key)
  if (label === 'a' || label === 'b' || label === 'c') {
    const { syntactic, later } = diagnostics(file)
    assert.deepEqual(syntactic, [], key)
    const restricted = ext === 'mts' || ext === 'cts'
    const expected = restricted && label !== 'c' ? [label === 'a' ? 7059 : 7060] : []
    assert.deepEqual(later.map(d => d.code).filter(code => code === 7059 || code === 7060), expected, key)
  }
}
assert.equal(angleRows.size, 4 * 4 * 10)

function jsxRoot(n) {
  return ts.isJsxElement(n) || ts.isJsxSelfClosingElement(n) || ts.isJsxFragment(n)
}

function typeGoals(file, root, mark = () => {}) {
  const goals = []
  function visit(n, index, children) {
    if (splitTypeOpen(n, index, children)) goals.push('typeDelimiter')
    if (ts.isQualifiedName(n.parent) && n === n.parent.right) mark('property_access.name', n.pos, n.end)
    if (ts.isComputedPropertyName(n)) {
      mark('property_name.computed', n.pos, n.end)
      mark('computed_name.brackets', n.pos, n.end)
    }
    if (ts.isPropertyAccessExpression(n.parent) && n === n.parent.name) {
      mark('left_hand_side.property', n.parent.expression.end, n.end)
      mark(ts.isPrivateIdentifier(n) ? 'property_access.private' : 'property_access.name', n.pos, n.end)
    }
    const goal = ts.isToken(n) ? jsxGoal(n) : undefined
    if (goal) goals.push(goal)
    else if (ts.isJSDocNamepathType(n)) goals.push('jsdocNamepath')
    else if (ts.isJSDocAllType(n) || ts.isJSDocUnknownType(n)) goals.push('typeDelimiter')
    else if (ts.isJSDocNullableType(n) && n.postfix === false) {
      goals.push('typeDelimiter')
      visit(n.type)
    } else if (ts.isRegularExpressionLiteral(n)) goals.push('regex')
    else if (n.kind === k.TemplateHead) goals.push('templateStart')
    else if (ts.isTemplateMiddleOrTemplateTail(n)) goals.push('templateContinuation')
    else if (ts.isToken(n)) {
      const open = n.kind === k.LessThanToken && !ts.isFunctionOrConstructorTypeNode(n.parent) && !valueCallable(n.parent) &&
        !signatureMember(n.parent) && !ts.isClassLike(n.parent) && !ts.isTypeAliasDeclaration(n.parent) &&
        !ts.isInterfaceDeclaration(n.parent) && !ts.isTypeAssertionExpression(n.parent)
      const close = n.kind === k.GreaterThanToken && !heritageInstantiation(file, n.parent) &&
        !ts.isCallExpression(n.parent)
      goals.push((open || close) && !ts.isBinaryExpression(n.parent) ? 'typeDelimiter' : 'normal')
    } else sourceChildren(file, n).forEach(visit)
  }
  visit(root)
  return goals
}

function typeMarks(file, view, node, cover = () => {}, returnType = false, typeProbe = false) {
  const { text } = file
  const expected = []
  function range(id, start, end) {
    expected.push([id, view.offset(start), view.offset(end)])
    cover(id)
  }
  function identifierOrKeyword(n) {
    assert.ok(ts.isIdentifier(n), text)
    const hash = view.raw(n).startsWith('#')
    range(hash ? 'identifier_or_keyword.hash' : 'identifier_or_keyword.name', n.pos, n.end)
    if (!hash) range('property_identifier.name', n.pos, n.end)
  }
  function entity(n) {
    if (ts.isQualifiedName(n)) {
      entity(n.left)
      if (ts.isIdentifier(n.left)) cover('dot.' + n.left.text)
      range('entity_name.qualified', n.left.end, n.end)
      range('qualified_name.dot', n.left.end, n.end)
      range('property_access.name', n.right.pos, n.right.end)
      range('property_identifier.name', n.right.pos, n.right.end)
    } else {
      range('entity_name.head', n.pos, n.end)
      identifierOrKeyword(n)
    }
  }
  function attachedArguments(n, children, rule, start) {
    if (!n.typeArguments) return assert.equal(start, n.end, text)
    if (children.some(splitTypeOpen)) cover('splitTypeOpen')
    range(rule + '.arguments', start, n.end)
    range('type_arguments.list', start, n.end)
    for (const arg of n.typeArguments) {
      range('type_argument.type', arg.pos, arg.end)
      visit(arg)
    }
  }
  function importOptions(n, children, close) {
    const attrs = n.attributes
    const i = children.indexOf(attrs)
    const [comma, open, keyword, colon] = children.slice(i - 4, i)
    const end = children[children.indexOf(close) - 1]
    assert.deepEqual([comma.kind, open.kind, keyword.kind, colon.kind, end.kind],
      [k.CommaToken, k.OpenBraceToken, attrs.token, k.ColonToken, k.CloseBraceToken], text)
    assert.deepEqual([comma.pos, colon.end, end.end], [n.argument.end, attrs.pos, close.pos], text)
    assert.ok(attrs.token === k.WithKeyword || attrs.token === k.AssertKeyword, text)
    range('import_type_attributes.options', comma.pos, end.end)
    range(attrs.token === k.WithKeyword ? 'import_attributes.with_colon' : 'import_attributes.assert_colon',
      keyword.pos, attrs.end)
    attributes(attrs)
  }
  function attributes(attrs) {
    if (attrs.multiLine) cover('attributeMultiLine')
    if (attrs.elements.hasTrailingComma) cover('attributeComma')
    for (const entry of attrs.elements) {
      const quoted = ts.isStringLiteral(entry.name)
      range(quoted ? 'attribute_entry.string' : 'attribute_entry.name', entry.pos, entry.end)
      if (!quoted) identifierOrKeyword(entry.name)
      expected.push(...parameterExpression(view, entry.value, true))
    }
  }
  function imported(n) {
    const children = n.getChildren(file)
    const [keyword, open] = children.slice(n.isTypeOf ? 1 : 0)
    const close = children.find(child => child.kind === k.CloseParenToken)
    assert.ok(file.flags & ts.NodeFlags.PossiblyContainsDynamicImport, text)
    if (n.isTypeOf) assert.equal(children[0].kind, k.TypeOfKeyword, text)
    assert.deepEqual([keyword.kind, open.kind, open.end], [k.ImportKeyword, k.OpenParenToken, n.argument.pos], text)
    range('import_type_body.parentheses', keyword.pos, close.end)
    visit(n.argument)
    if (n.attributes) importOptions(n, children, close)
    else assert.equal(n.argument.end, close.pos, text)
    let start = close.end
    if (n.qualifier) {
      const name = n.qualifier
      const dot = children[children.indexOf(name) - 1]
      assert.deepEqual([dot.kind, dot.pos, dot.end], [k.DotToken, close.end, name.pos], text)
      const trailing = children.find(c => c.kind === k.DotToken && c.pos === name.end)
      start = trailing?.end ?? name.end
      range('import_type_body.qualifier', close.end, start)
      entity(name)
      if (trailing) range('entity_name.type_dot', name.end, start)
    } else if (n.typeArguments) {
      cover('importBareArguments')
    }
    if (n.typeArguments?.length === 0) cover('importEmpty')
    attachedArguments(n, children, 'import_type_body', start)
  }
  function members(n, kind, rule, visitMember) {
    const parts = n.kind === kind ? n.types : [n]
    if (n.kind === kind) {
      assert.deepEqual([parts.pos, parts.end, parts.hasTrailingComma], [n.pos, n.end, false], text)
      assert.ok(parts.length > 1 || (parts.length === 1 && parts[0].pos > n.pos), text)
    }
    let start = n.pos
    for (const [i, part] of parts.entries()) {
      const label = i ? '.more' : part.pos === start ? '.first' : '.leading'
      range(rule + label, start, part.end)
      visitMember(part)
      start = part.end
    }
    assert.equal(start, n.end, text)
  }
  function callableType(n) {
    const member = signatureMember(n)
    const constructor = ts.isConstructorTypeNode(n) || ts.isConstructSignatureDeclaration(n)
    const rule = constructor ? 'constructor' : 'function'
    if (member) range(constructor ? 'call_signature.construct' : 'call_signature.call', n.pos, n.end)
    else {
      const label = constructor ? (n.modifiers ? 'abstract' : 'new') : (n.typeParameters ? 'generic' : 'parenthesized')
      range('type.' + rule, n.pos, n.end)
      range(rule + '_type.' + label, n.pos, n.end)
      if (ts.isTypeAliasDeclaration(n.parent)) cover(rule + 'Alias')
    }
    let start = n.pos
    if (constructor) {
      const keyword = n.getChildren(file)[n.modifiers ? 1 : 0]
      assert.equal(keyword.kind, k.NewKeyword, text)
      if (n.modifiers) {
        assert.deepEqual(n.modifiers.map(m => m.kind), [k.AbstractKeyword], text)
        assert.deepEqual([n.modifiers.pos, n.modifiers.end], [n.pos, keyword.pos], text)
      }
      start = keyword.end
    }
    signatureTail(n, start, rule)
  }
  function propertyName(name) {
    if (ts.isIdentifier(name)) {
      range('property_name.name', name.pos, name.end)
      range('property_identifier.name', name.pos, name.end)
    } else if (ts.isPrivateIdentifier(name)) {
      range('property_name.private', name.pos, name.end)
      range('private_name.hash', name.pos, name.end)
    } else if (ts.isComputedPropertyName(name)) {
      range('property_name.computed', name.pos, name.end)
      range('computed_name.brackets', name.pos, name.end)
      expression(name.expression)
    } else range('property_name.' + typeLiterals.get(name.kind), name.pos, name.end)
  }
  function namedSignature(n) {
    const { name, questionToken, type, initializer } = n
    range('named_signature.name', name.pos, name.end)
    propertyName(name)
    if (questionToken) range('named_signature.optional', questionToken.pos, questionToken.end)
    const start = (questionToken ?? name).end
    if (ts.isMethodSignature(n)) {
      range('named_signature.method', start, n.end)
      return signatureTail(n, start, 'method')
    }
    range('named_signature.property', start, n.end)
    if (type) {
      range('annotation.colon', start, type.end)
      visit(type)
    }
    if (initializer) {
      range('initializer.equal', type?.end ?? start, initializer.end)
      expected.push(...parameterExpression(view, initializer, true))
    }
    memberTerminator(n, (initializer ?? type)?.end ?? start)
  }
  function typeMembers(list, start, stop) {
    assert.deepEqual([list.pos, list.end, list.hasTrailingComma], [start, stop, false], text)
    range('type_member_list.list', start, stop)
    for (const n of list) {
      assert.equal(n.pos, start, text)
      const mods = n.modifiers
      if (mods) {
        assert.deepEqual([mods.pos, mods.end, mods.hasTrailingComma], [start, mods.at(-1).end, false], text)
        range('type_member.modifiers', start, mods.end)
        range('modifier_list.keywords', start, mods.end)
        for (const mod of mods) {
          assert.ok(ts.isModifierKind(mod.kind), text)
          assert.deepEqual([mod.pos, mod.flags], [start, n.flags], text)
          range('modifier.' + ts.tokenToString(mod.kind), start, mod.end)
          start = mod.end
        }
      }
      const branch = ts.isAccessor(n) ? 'accessor' : ts.isIndexSignatureDeclaration(n) ? 'index' :
        ts.isMethodSignature(n) || ts.isPropertySignature(n) ? 'named' : 'signature'
      range('type_member.' + branch, start, n.end)
      visit(n)
      start = n.end
    }
    assert.equal(start, stop, text)
  }
  function indexSignature(n) {
    const [open, , close, delimiter] = n.getChildren(file).slice(n.modifiers ? 1 : 0)
    assert.deepEqual([open.kind, close.kind], [k.OpenBracketToken, k.CloseBracketToken], text)
    assert.deepEqual([n.parameters.pos, n.parameters.end], [open.end, close.pos], text)
    range('index_signature.brackets', open.pos, n.end)
    range('index_parameters.brackets', open.pos, close.end)
    if (!n.parameters.length) cover('emptyIndex')
    if (n.parameters.some(p => p.questionToken)) cover('optionalIndex')
    if (n.parameters.hasTrailingComma) cover('trailingIndex')
    for (const p of n.parameters) {
      expected.push(...parameterMarks(file, view, p, signatureContext(n), false, cover, ts.isClassLike(n.parent)))
    }
    if (n.type) {
      assert.deepEqual([delimiter.kind, delimiter.pos, delimiter.end], [k.ColonToken, close.end, n.type.pos], text)
      range('annotation.colon', close.end, n.type.end)
      visit(n.type)
    }
    memberTerminator(n, (n.type ?? close).end)
  }
  function jsdocParameter(p) {
    const { name, type } = p
    assert.equal(p.flags & (ts.NodeFlags.YieldContext | ts.NodeFlags.AwaitContext), 0, text)
    if (name) {
      assert.ok(ts.isIdentifier(name) && ['this', 'new'].includes(name.text), text)
      const [, colon] = p.getChildren(file)
      assert.deepEqual([colon.kind, colon.pos, colon.end], [k.ColonToken, name.end, type.pos], text)
    }
    assert.deepEqual([(name ?? type).pos, type.end], [p.pos, p.end], text)
    range('jsdoc_parameter.' + (name?.text ?? 'unnamed'), p.pos, p.end)
    if (ts.isJSDocNamepathType(type)) {
      range('jsdoc_parameter_type.namepath', type.pos, type.end)
      return range('jsdoc_namepath_type.module', type.pos, type.end)
    }
    const inner = ts.isJSDocOptionalType(type) ? type.type : type
    const variadic = ts.isJSDocVariadicType(inner)
    range(variadic ? 'jsdoc_parameter_type.variadic' : 'jsdoc_parameter_type.type', inner.pos, inner.end)
    if (variadic) {
      const [dots] = inner.getChildren(file)
      assert.deepEqual([dots.kind, dots.pos, dots.end], [k.DotDotDotToken, inner.pos, inner.type.pos], text)
    }
    typeOrPredicate(variadic ? inner.type : inner)
    if (inner !== type) {
      const [, eq] = type.getChildren(file)
      assert.deepEqual([eq.kind, eq.pos, eq.end], [k.EqualsToken, inner.end, type.end], text)
      range('jsdoc_parameter_type.optional', inner.end, type.end)
    }
  }
  function signatureTail(n, start, rule) {
    const member = signatureMember(n)
    const jsdoc = ts.isJSDocFunctionType(n)
    const isArrow = ts.isArrowFunction(n)
    const flags = callableFlags(n)
    const children = n.getChildren(file)
    const [open, , close, delimiter] = children.slice(children.findIndex(t => t.kind === k.OpenParenToken))
    assert.deepEqual([open.kind, close.kind], [k.OpenParenToken, k.CloseParenToken], text)
    if (n.typeParameters) {
      cover(rule + (n.typeParameters.length ? 'Generic' : 'Empty'))
      if (isArrow) range('generic_arrow_head.parameters', start, open.pos)
      expected.push(...typeParameterMarks(file, view, n, start, open.pos, cover))
    } else assert.equal(start, open.pos, text)
    assert.deepEqual([n.parameters.pos, n.parameters.end], [open.end, close.pos], text)
    if (isArrow) range('parenthesized_head.parameters', open.pos, close.end)
    range(jsdoc ? 'jsdoc_parameters.list' : 'parameter_list.parameters', open.pos, close.end)
    for (const p of n.parameters) {
      if (jsdoc) jsdocParameter(p)
      else expected.push(...parameterMarks(file, view, p, flags, false, cover, valueCallable(n) || !!n.body))
    }
    if (n.type) {
      const colon = member || jsdoc || valueCallable(n)
      assert.deepEqual([delimiter.kind, delimiter.pos, delimiter.end],
        [colon ? k.ColonToken : k.EqualsGreaterThanToken, close.end, n.type.pos], text)
      if (isArrow) range('return_annotation.colon', delimiter.pos, n.type.end)
      if (colon) range('signature_return.colon', delimiter.pos, n.type.end)
      else if (!typeProbe) range('signature_return.arrow', delimiter.pos, n.type.end)
      typeOrPredicate(n.type)
    }
    if (isArrow) return assert.equal((n.type ?? close).end, n.equalsGreaterThanToken.pos, text)
    if (jsdoc) return assert.equal((n.type ?? close).end, n.end, text)
    if (n.body) {
      assert.deepEqual([n.body.pos, n.body.end, n.body.flags & (AwaitContext | YieldContext)],
        [(n.type ?? close).end, n.end, flags], text)
      range('function_body.block', n.body.pos, n.end)
      return block(n.body)
    }
    if (valueCallable(n)) {
      assert.ok(!ts.isFunctionExpression(n), text)
      return terminator(children.at(-1), (n.type ?? close).end, n.end)
    }
    if (!member) return assert.equal(n.type.end, n.end, text)
    memberTerminator(n, (n.type ?? close).end)
  }
  function memberTerminator(n, from) {
    const token = n.getChildren(file).at(-1)
    if (token.kind === k.CommaToken) return range('type_member_terminator.comma', from, n.end)
    range('type_member_terminator.semicolon', from, n.end)
    terminator(token, from, n.end)
  }
  function terminator(token, from, end) {
    if (token.kind === k.SemicolonToken) {
      assert.deepEqual([token.pos, token.end], [from, end], text)
      return range('terminator.explicit', from, end)
    }
    assert.equal(from, end, text)
    range('terminator.automatic', from, end)
    const next = text[ts.skipTrivia(text, from)]
    const reason = next === undefined ? 'eof' : next === '}' ? 'close_brace' : 'line_break'
    range('automatic_semicolon.' + reason, from, end)
  }
  function mappedType(n) {
    const children = n.getChildren(file)
    let i = 0
    function take(kind) {
      const child = children[i++]
      assert.equal(child.kind, kind, text)
      return child
    }
    function modifier(token, rule, plain, kind) {
      if (!token) return
      assert.equal(take(token.kind), token, text)
      const label = token.kind === k.PlusToken ? 'plus' : token.kind === k.MinusToken ? 'minus' : plain
      const last = label === plain ? token : take(kind)
      assert.equal(last.kind, kind, text)
      range(rule + '.' + label, token.pos, last.end)
    }
    take(k.OpenBraceToken)
    modifier(n.readonlyToken, 'readonly_modifier', 'readonly', k.ReadonlyKeyword)
    const open = take(k.OpenBracketToken)
    const p = take(k.TypeParameter)
    assert.equal(p, n.typeParameter, text)
    const [, keyword] = p.getChildren(file)
    assert.deepEqual([p.pos, p.name.pos, keyword.kind, keyword.pos, keyword.end, p.end],
      [open.end, open.end, k.InKeyword, p.name.end, p.constraint.pos, p.constraint.end], text)
    range('mapped_type_parameter.in', p.pos, p.end)
    range('property_identifier.name', p.name.pos, p.name.end)
    visit(p.constraint)
    if (n.nameType) {
      const as = take(k.AsKeyword)
      assert.equal(take(n.nameType.kind), n.nameType, text)
      range('remap.as', as.pos, n.nameType.end)
      visit(n.nameType)
    }
    take(k.CloseBracketToken)
    modifier(n.questionToken, 'optional_modifier', 'question', k.QuestionToken)
    if (n.type) {
      const colon = take(k.ColonToken)
      assert.equal(take(n.type.kind), n.type, text)
      range('annotation.colon', colon.pos, n.type.end)
      visit(n.type)
    }
    const from = children[i - 1].end
    const token = children[i]
    if (token.kind === k.SemicolonToken) i++
    const list = take(k.SyntaxList)
    terminator(token, from, list.pos)
    cover(n.members.length ? 'mappedMembers' : 'mappedEmpty')
    typeMembers(n.members, list.pos, take(k.CloseBraceToken).pos)
    assert.equal(i, children.length, text)
  }
  function enumMarks(n, keyword) {
    assert.deepEqual([keyword.kind, keyword.end], [k.EnumKeyword, n.name.pos], text)
    range('enum_declaration.enum', keyword.pos, n.end)
    range('identifier_reference.name', n.name.pos, n.name.end)
    for (const m of n.members) {
      assert.ok(ts.isEnumMember(m), text)
      assert.equal(m.flags & (ts.NodeFlags.AwaitContext | ts.NodeFlags.YieldContext), 0, text)
      range('enum_member.named', m.pos, m.end)
      propertyName(m.name)
      if (m.initializer) {
        range('initializer.equal', m.name.end, m.end)
        expected.push(...parameterExpression(view, m.initializer, true))
      }
    }
  }
  function block(n) {
    assert.ok(ts.isBlock(n) || ts.isModuleBlock(n), text)
    const [open, list, close] = n.getChildren(file)
    assert.deepEqual([open.kind, list.kind, close.kind], [k.OpenBraceToken, k.SyntaxList, k.CloseBraceToken], text)
    assert.deepEqual([open.end, close.pos], [n.statements.pos, n.statements.end], text)
    range(ts.isBlock(n) ? 'block.braces' : 'module_block.braces', n.pos, n.end)
    statements(n.statements)
  }
  function statements(items) {
    range('statement_list.items', items.pos, items.end)
    for (const item of items) {
      range('statement_list_item.statement', item.pos, item.end)
      statement(item)
    }
  }
  function expression(n, assignmentOnly = false) {
    parameterExpression(view, n, assignmentOnly || 'expression', callable, expected)
  }
  function callable(n) {
    if (jsxRoot(n)) return jsxMarks(file, n, range, expression, visit)
    if (ts.isArrowFunction(n)) return arrow(n)
    if (ts.isClassExpression(n)) return classDefinition(n)
    if (ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n)) {
      const expr = ts.isFunctionExpression(n)
      const keyword = n.getChildren(file)[n.modifiers ? 1 : 0]
      assert.equal(keyword.kind, k.FunctionKeyword, text)
      const rule = expr ? 'function_expression' : 'function_declaration'
      range(rule + '.' + functionLabel(n), expr ? n.pos : keyword.pos, n.end)
      if (n.name) {
        const flags = (n.flags & (YieldContext | AwaitContext)) | (expr ? callableFlags(n) : 0)
        assert.equal(n.name.flags & (YieldContext | AwaitContext), flags, text)
        range('binding_identifier.name', n.name.pos, n.name.end)
      } else assert.ok(expr || n.modifiers?.some(m => m.kind === k.DefaultKeyword), text)
      return signatureTail(n, (n.name ?? n.asteriskToken ?? keyword).end, rule)
    }
    if (ts.isSpreadAssignment(n)) {
      range('property.spread', n.pos, n.end)
      return expression(n.expression, true)
    }
    const shorthand = ts.isShorthandPropertyAssignment(n)
    const label = ts.isGetAccessorDeclaration(n) ? 'getter' : ts.isSetAccessorDeclaration(n) ? 'setter' :
      ts.isMethodDeclaration(n) ? 'method' : shorthand ? (n.equalsToken ? 'default' : 'shorthand') : 'assignment'
    const member = ts.isClassLike(n.parent)
    const start = member ? n.modifiers?.end ?? n.pos : n.pos
    range((member ? 'class_element.' : 'property.') + label, start, n.end)
    if (ts.isMethodDeclaration(n)) range('method_declaration.' + functionLabel(n), start, n.end)
    if (ts.isAccessor(n)) range((label === 'getter' ? 'get_accessor.' : 'set_accessor.') + label, start, n.end)
    if (!member) modifierGroups(n.modifiers ?? [])
    if (shorthand) range('identifier_reference.name', n.name.pos, n.name.end)
    else propertyName(n.name)
    if (valueCallable(n)) {
      return signatureTail(n, (n.exclamationToken ?? n.questionToken ?? n.name).end, label)
    }
    assert.ok(shorthand || ts.isPropertyAssignment(n), text)
    const value = shorthand ? n.objectAssignmentInitializer : n.initializer
    if (value) expression(value, true)
  }
  function functionLabel(n) {
    const flags = callableFlags(n)
    if (flags & AwaitContext) return flags & YieldContext ? 'async_generator' : 'async'
    return flags & YieldContext ? 'generator' : 'ordinary'
  }
  function arrow(n) {
    const { modifiers, parameters, body, equalsGreaterThanToken: marker } = n
    const parens = n.getChildren(file).some(child => child.kind === k.OpenParenToken)
    const label = n.typeParameters ? 'generic' : parens ? 'parenthesized' : 'simple'
    range('assignment_expression.arrow', n.pos, n.end)
    range('arrow_function.' + (modifiers ? 'async_' : '') + label, n.pos, n.end)
    if (modifiers) {
      assert.deepEqual(modifiers.map(m => m.kind), [k.AsyncKeyword], text)
      range('async_arrow_head.async', n.pos, modifiers.end)
    }
    const start = modifiers?.end ?? n.pos
    if (parens) signatureTail(n, start, 'arrow')
    else {
      const [p] = parameters
      assert.equal(parameters.length, 1, text)
      assert.ok(ts.isIdentifier(p.name), text)
      assert.deepEqual([p.pos, p.end, p.flags], [start, marker.pos, n.flags], text)
      range('single_parameter.identifier', p.pos, p.end)
      range('identifier_reference.name', p.name.pos, p.name.end)
    }
    assert.deepEqual([marker.kind, marker.end, marker.flags, body.end],
      [k.EqualsGreaterThanToken, body.pos, n.flags, n.end], text)
    assert.equal(body.flags & (YieldContext | AwaitContext), modifiers ? AwaitContext : 0, text)
    range(ts.isBlock(body) ? 'concise_body.block' : 'concise_body.expression', body.pos, body.end)
    if (ts.isBlock(body)) block(body)
    else expression(body, true)
  }
  function binding(n) {
    expected.push(...bindingMarks(file, view, n.name, true))
    const bang = n.exclamationToken
    if (bang) range('definite_assignment.bang', bang.pos, bang.end)
    if (n.type) {
      range('annotation.colon', (bang ?? n.name).end, n.type.end)
      visit(n.type)
    }
    if (n.initializer) {
      range('initializer.equal', (n.type ?? bang ?? n.name).end, n.end)
      expression(n.initializer, true)
    }
  }
  function variableLabel(n) {
    const kind = projectFlags(n, view).declarationKind
    return kind === 'awaitUsing' ? 'await_using' : kind
  }
  function variableList(n) {
    const label = variableLabel(n)
    range('declaration_list.' + label, n.pos, n.end)
    if (label === 'using' || label === 'await_using') range(label + '_declaration.' + label, n.pos, n.end)
    for (const item of n.declarations) {
      range('variable_declaration.binding', item.pos, item.end)
      binding(item)
    }
  }
  function variable(n) {
    const list = n.declarationList
    range('variable_statement.' + variableLabel(list), list.pos, n.end)
    variableList(list)
    terminator(n.getChildren(file).at(-1), list.end, n.end)
  }
  function statement(n) {
    if (ts.isEmptyStatement(n)) {
      range('statement.empty', n.pos, n.end)
      range('empty_statement.semicolon', n.pos, n.end)
    } else if (ts.isBlock(n)) {
      range('statement.block', n.pos, n.end)
      block(n)
    } else if (ts.isExpressionStatement(n)) {
      range('statement.expression', n.pos, n.end)
      range('expression_statement.value', n.pos, n.end)
      expression(n.expression)
      terminator(n.getChildren(file).at(-1), n.expression.end, n.end)
    } else if (ts.isVariableStatement(n) && !n.modifiers) {
      range('statement.variable', n.pos, n.end)
      variable(n)
    } else if (declarationKind(n) || ts.isVariableStatement(n)) {
      range('statement.declaration', n.pos, n.end)
      declaration(n)
    } else {
      controlMarks(file, n, { range, terminator, block, statement, statements, expression, variableList, binding })
    }
  }
  function lhs(expr) {
    parameterExpression(view, expr, 'lhs', callable, expected)
  }
  function modifierGroups(mods) {
    let i = 0
    let keywords = false
    while (i < mods.length) {
      const decorated = ts.isDecorator(mods[i])
      const from = i
      const trailing = !decorated && keywords && mods[i].kind !== k.StaticKeyword
      while (i < mods.length && ts.isDecorator(mods[i]) === decorated && !(trailing && mods[i].kind === k.StaticKeyword)) i++
      if (!trailing) range(decorated ? 'decorator_list.decorators' : 'modifier_list.keywords', mods[from].pos, mods[i - 1].end)
      keywords ||= !decorated
      for (const m of mods.slice(from, i)) {
        if (decorated) {
          range('decorator.at', m.pos, m.end)
          range('decorator_expression.operand', m.expression.pos, m.expression.end)
          lhs(m.expression)
        } else range('modifier.' + ts.tokenToString(m.kind), m.pos, m.end)
      }
    }
  }
  function classDefinition(n) {
    const children = n.getChildren(file)
    const keyword = children[n.modifiers ? 1 : 0]
    assert.deepEqual([keyword.kind, keyword.pos], [k.ClassKeyword, n.modifiers?.end ?? n.pos], text)
    if (ts.isClassExpression(n)) {
      range('class_expression.class', n.pos, n.end)
      modifierGroups(n.modifiers ?? [])
    } else range('class_declaration.class', keyword.pos, n.end)
    if (n.name) range('binding_identifier.name', n.name.pos, n.name.end)
    if (n.typeParameters) {
      const close = children.find(t => t.kind === k.GreaterThanToken)
      expected.push(...typeParameterMarks(file, view, n, (n.name ?? keyword).end, close.end, cover))
    }
    const flags = signatureContext(n)
    for (const clause of n.heritageClauses ?? []) {
      assert.equal(clause.flags & (YieldContext | AwaitContext), flags, text)
      heritageMarks(file, clause, range, visit, lhs, typeFollow)
    }
    const [open, list, close] = children.slice(-3)
    assert.deepEqual([open.kind, list.kind, close.kind], [k.OpenBraceToken, k.SyntaxList, k.CloseBraceToken], text)
    assert.deepEqual([n.members.pos, n.members.end, n.members.hasTrailingComma], [open.end, close.pos, false], text)
    range('class_body.braces', open.pos, close.end)
    let start = open.end
    for (const member of n.members) {
      assert.deepEqual([member.pos, member.flags & (YieldContext | AwaitContext)], [start, flags], text)
      classElement(member)
      start = member.end
    }
    assert.equal(start, close.pos, text)
  }
  function classElement(n) {
    const { modifiers, name, questionToken, exclamationToken, type, initializer } = n
    const start = modifiers?.end ?? n.pos
    if (modifiers) {
      range('class_element.modifiers', n.pos, start)
      modifierGroups(modifiers)
    }
    if (ts.isMethodDeclaration(n) || ts.isAccessor(n)) return callable(n)
    const children = n.getChildren(file)
    const first = children[modifiers ? 1 : 0]
    assert.equal(first.pos, start, text)
    if (ts.isSemicolonClassElement(n)) {
      range('class_element.empty', start, n.end)
      return range('semicolon_element.semicolon', start, n.end)
    }
    if (ts.isClassStaticBlockDeclaration(n)) {
      assert.deepEqual([first.kind, first.end, n.body.flags & (YieldContext | AwaitContext)],
        [k.StaticKeyword, n.body.pos, AwaitContext], text)
      range('class_element.static_block', start, n.end)
      range('static_block.block', start, n.end)
      return block(n.body)
    }
    if (ts.isConstructorDeclaration(n)) {
      const quoted = first.kind === k.StringLiteral
      assert.ok(quoted || first.kind === k.ConstructorKeyword, text)
      range('class_element.constructor', start, n.end)
      range(quoted ? 'constructor_declaration.quoted' : 'constructor_declaration.keyword', start, n.end)
      return signatureTail(n, first.end, 'constructor')
    }
    if (ts.isIndexSignatureDeclaration(n)) {
      range('class_element.index', start, n.end)
      return indexSignature(n)
    }
    assert.ok(ts.isPropertyDeclaration(n), text)
    const accessor = modifiers?.some(m => m.kind === k.AccessorKeyword)
    range(accessor ? 'class_element.accessor' : 'class_element.property', start, n.end)
    if (accessor) range('auto_accessor.accessor', start, n.end)
    range('property_declaration.field', start, n.end)
    propertyName(name)
    if (exclamationToken) range('definite_assignment.bang', exclamationToken.pos, exclamationToken.end)
    const head = exclamationToken ?? questionToken ?? name
    if (type) {
      range('annotation.colon', head.end, type.end)
      visit(type)
    }
    if (initializer) {
      assert.equal(initializer.flags & (YieldContext | AwaitContext | ts.NodeFlags.DisallowInContext), 0, text)
      range('initializer.equal', (type ?? head).end, initializer.end)
      expression(initializer, true)
    }
    terminator(children.at(-1), (initializer ?? type ?? head).end, n.end)
  }
  function declaration(n) {
    range('declaration.statement', n.pos, n.end)
    const mods = n.modifiers ?? []
    if (mods.some(m => m.kind === k.ExportKeyword)) {
      const byDefault = mods.some(m => m.kind === k.DefaultKeyword)
      range(byDefault ? 'exported_declaration.default' : 'exported_declaration.named', n.pos, n.end)
    }
    modifierGroups(mods)
    if (ts.isFunctionDeclaration(n)) return callable(n)
    if (ts.isClassDeclaration(n)) return classDefinition(n)
    if (ts.isVariableStatement(n)) return variable(n)
    const alias = ts.isTypeAliasDeclaration(n)
    const children = n.getChildren(file)
    const keyword = children[n.modifiers ? 1 : 0]
    if (ts.isEnumDeclaration(n)) return enumMarks(n, keyword)
    if (ts.isModuleDeclaration(n)) return namespaceMarks(file, n, keyword, range, terminator, block, identifierOrKeyword)
    if (moduleStatement(n)) {
      return moduleMarks(file, n, keyword, range, terminator, identifierOrKeyword, expr => expression(expr, true), attributes)
    }
    assert.deepEqual([keyword.kind, keyword.pos, keyword.end],
      [alias ? k.TypeKeyword : k.InterfaceKeyword, n.modifiers?.end ?? n.pos, n.name.pos], text)
    range(alias ? 'type_alias_declaration.alias' : 'interface_declaration.interface', keyword.pos, n.end)
    range('identifier_reference.name', n.name.pos, n.name.end)
    if (n.typeParameters) {
      const close = children.find(c => c.kind === k.GreaterThanToken)
      expected.push(...typeParameterMarks(file, view, n, n.name.end, close.end, cover))
    }
    if (alias) {
      const intrinsic = n.type.kind === k.IntrinsicKeyword
      range(intrinsic ? 'type_alias_body.intrinsic' : 'type_alias_body.type', n.type.pos, n.type.end)
      if (!intrinsic) visit(n.type)
      return terminator(children.at(-1), n.type.end, n.end)
    }
    for (const clause of n.heritageClauses ?? []) heritageMarks(file, clause, range, visit, lhs, typeFollow)
    const [open, list, close] = children.slice(-3)
    assert.deepEqual([open.kind, list.kind, close.kind], [k.OpenBraceToken, k.SyntaxList, k.CloseBraceToken], text)
    typeMembers(n.members, open.end, close.pos)
  }
  function visit(n) {
    if (declarationKind(n)) return declaration(n)
    if (ts.isAccessor(n)) {
      const getter = ts.isGetAccessorDeclaration(n)
      const keyword = n.getChildren(file)[n.modifiers ? 1 : 0]
      assert.deepEqual([keyword.kind, keyword.end], [getter ? k.GetKeyword : k.SetKeyword, n.name.pos], text)
      const label = getter ? 'getter' : 'setter'
      range('accessor_signature.' + label + (n.body ? '_body' : ''), keyword.pos, n.end)
      propertyName(n.name)
      return signatureTail(n, n.name.end, 'accessor')
    }
    if (ts.isIndexSignatureDeclaration(n)) return indexSignature(n)
    if (ts.isPropertySignature(n) || ts.isMethodSignature(n)) return namedSignature(n)
    if (ts.isFunctionOrConstructorTypeNode(n) || signatureMember(n)) return callableType(n)
    range('type.conditional', n.pos, n.end)
    const check = ts.isConditionalTypeNode(n) ? n.checkType : n
    range('conditional_type.union', check.pos, check.end)
    members(check, k.UnionType, 'union_type', part =>
      members(part, k.IntersectionType, 'intersection_type', visitOperator))
    if (check === n) return
    const { extendsType: bound, trueType: yes, falseType: no } = n
    const [, keyword, , question, , colon] = n.getChildren(file)
    assert.deepEqual([keyword.kind, question.kind, colon.kind], [k.ExtendsKeyword, k.QuestionToken, k.ColonToken], text)
    assert.deepEqual([keyword.pos, question.pos, colon.pos], [check.end, bound.end, yes.end], text)
    assert.deepEqual([keyword.end, question.end, colon.end, no.end], [bound.pos, yes.pos, no.pos, n.end], text)
    if (bound.flags & ts.NodeFlags.DisallowConditionalTypesContext) cover('conditionalBound')
    if (ts.isConditionalTypeNode(yes) && ts.isConditionalTypeNode(no)) cover('conditionalArms')
    if (question.getFullText(file).includes('\n')) cover('conditionalBreak')
    range('conditional_type.extends', check.end, n.end)
    visit(bound)
    visit(yes)
    visit(no)
  }
  function visitOperator(n) {
    if (ts.isInferTypeNode(n)) {
      const param = n.typeParameter
      const { name, constraint } = param
      const [word] = n.getChildren(file)
      assert.deepEqual([word.kind, word.end, param.pos, param.end], [k.InferKeyword, name.pos, name.pos, n.end], text)
      assert.deepEqual([param.modifiers, param.default, param.expression], [undefined, undefined, undefined], text)
      assert.ok(ts.isIdentifier(name), text)
      const bit = ts.NodeFlags.DisallowConditionalTypesContext
      assert.deepEqual([param.flags & bit, name.flags & bit], [n.flags & bit, n.flags & bit], text)
      range('type_operator.infer', n.pos, n.end)
      range('infer_type.parameter', n.pos, name.end)
      range('identifier_reference.name', name.pos, name.end)
      if (constraint) {
        if (n.flags & bit) cover('inferBound')
        range('infer_type.constraint', name.end, constraint.end)
        visit(constraint)
      } else if (ts.isConditionalTypeNode(n.parent) && n.parent.checkType === n) cover('inferCheck')
      return
    }
    if (ts.isTypeOperatorNode(n)) {
      const [op] = n.getChildren(file)
      assert.ok(typeOperators.includes(n.operator), text)
      assert.deepEqual([op.kind, op.pos, op.end, n.end], [n.operator, n.pos, n.type.pos, n.type.end], text)
      range('type_operator.' + ts.tokenToString(n.operator), n.pos, n.end)
      if (ts.isTypeOperatorNode(n.type)) cover('nestedTypeOperator')
      return visitOperator(n.type)
    }
    range('type_operator.postfix', n.pos, n.end)
    visitPostfix(n)
  }
  function visitPostfix(n) {
    const nullable = ts.isOptionalTypeNode(n) || (n.postfix === true && ts.isJSDocNullableType(n))
    if (nullable || (n.postfix === true && ts.isJSDocNonNullableType(n))) {
      const [, op] = n.getChildren(file)
      const kind = nullable ? k.QuestionToken : k.ExclamationToken
      assert.deepEqual([op.kind, op.pos, op.end], [kind, n.type.end, n.end], text)
      visitPostfix(n.type)
      range(nullable ? 'postfix_type.nullable' : 'postfix_type.non_nullable', n.type.end, n.end)
      return
    }
    if (ts.isArrayTypeNode(n) || ts.isIndexedAccessTypeNode(n)) {
      const base = n.elementType ?? n.objectType
      assert.equal(base.pos, n.pos, text)
      visitPostfix(base)
      range(n.indexType ? 'postfix_type.indexed' : 'postfix_type.array', base.end, n.end)
      if (n.indexType ? ts.isArrayTypeNode(base) : ts.isIndexedAccessTypeNode(base)) cover('mixedPostfix')
      if (n.indexType) visit(n.indexType)
      return
    }
    range('postfix_type.primary', n.pos, n.end)
    visitPrimary(n)
  }
  function tupleElement(n) {
    assert.equal(n.flags, n.parent.flags, text)
    if (!ts.isNamedTupleMember(n)) {
      range('tuple_element.unnamed', n.pos, n.end)
      return tupleElementType(n)
    }
    const { dotDotDotToken: dots, name, questionToken: question, type } = n
    const colon = n.getChildren(file).at(-2)
    assert.deepEqual([colon.kind, colon.pos, colon.end, type.end],
      [k.ColonToken, (question ?? name).end, type.pos, n.end], text)
    assert.deepEqual([name.kind, name.pos], [k.Identifier, dots?.end ?? n.pos], text)
    assert.equal(name.flags & ~ts.NodeFlags.IdentifierHasExtendedUnicodeEscape, n.flags, text)
    assert.equal(type.flags, n.flags, text)
    range('tuple_element.named', n.pos, n.end)
    if (dots) {
      assert.deepEqual([dots.kind, dots.pos, dots.flags], [k.DotDotDotToken, n.pos, n.flags], text)
      range('named_tuple_member.rest', dots.pos, dots.end)
    }
    if (question) {
      assert.deepEqual([question.kind, question.pos, question.flags], [k.QuestionToken, name.end, n.flags], text)
    }
    range(question ? 'named_tuple_member.optional' : 'named_tuple_member.name', name.pos, n.end)
    range('property_identifier.name', name.pos, name.end)
    tupleElementType(type)
  }
  function tupleElementType(n) {
    const rest = ts.isRestTypeNode(n)
    range(rest ? 'tuple_element_type.rest' : 'tuple_element_type.element', n.pos, n.end)
    range(rest ? 'rest_type.dots' : 'optional_type.type', n.pos, n.end)
    if (rest) {
      const [dots] = n.getChildren(file)
      assert.deepEqual([dots.kind, dots.pos, dots.end], [k.DotDotDotToken, n.pos, n.type.pos], text)
    }
    visit(rest ? n.type : n)
    if (ts.isOptionalTypeNode(n)) {
      assert.equal(n.pos, n.type.pos, text)
      range('optional_type.question', n.end, n.end)
    }
  }
  function visitPrimary(n, afterBang = false) {
    function mark(id) {
      range(id, n.pos, n.end)
    }
    function atom(kind, rule, label) {
      mark('primary_type.' + kind)
      mark(rule + '.' + label)
      if (!rule.startsWith('jsdoc_')) cover(label)
    }
    if (ts.isTypePredicateNode(n)) {
      const { assertsModifier: modifier, parameterName: name, type } = n
      const self = ts.isThisTypeNode(name)
      assert.equal(name.flags & ~ts.NodeFlags.IdentifierHasExtendedUnicodeEscape, n.flags, text)
      if (modifier) {
        assert.ok(self || ts.isIdentifier(name), text)
        assert.deepEqual([modifier.kind, modifier.pos, modifier.end, modifier.flags],
          [k.AssertsKeyword, n.pos, name.pos, n.flags], text)
        mark('primary_type.asserts')
        range(self ? 'asserts_predicate.this' : 'asserts_predicate.name', n.pos, name.end)
      } else {
        assert.ok(self && type && name.pos === n.pos, text)
        mark('primary_type.this_predicate')
        mark('type_predicate.this')
      }
      range(self ? 'this_type.this' : 'identifier_reference.name', name.pos, name.end)
      if (type) {
        const is = n.getChildren(file).at(-2)
        assert.deepEqual([is.kind, is.pos, is.end, type.end], [k.IsKeyword, name.end, type.pos, n.end], text)
        if (modifier) range('asserts_predicate.is', name.end, n.end)
        visit(type)
      } else {
        assert.equal(name.end, n.end, text)
        cover('assertsOnly')
      }
    } else if (ts.isTemplateLiteralTypeNode(n)) {
      atom('template', 'template_literal_type', 'substituted')
      const { head, templateSpans: spans } = n
      assert.deepEqual([head.kind, head.pos, head.flags], [k.TemplateHead, n.pos, n.flags], text)
      assert.deepEqual([spans.pos, spans.end, spans.hasTrailingComma], [head.end, n.end, false], text)
      assert.ok(spans.length > 0, text)
      let start = head.end
      for (const [i, span] of spans.entries()) {
        const { type, literal } = span
        const last = i === spans.length - 1
        assert.deepEqual([span.kind, span.pos, span.flags, type.pos],
          [k.TemplateLiteralTypeSpan, start, n.flags, start], text)
        assert.deepEqual([literal.kind, literal.pos, literal.end, literal.flags],
          [last ? k.TemplateTail : k.TemplateMiddle, type.end, span.end, n.flags], text)
        range('template_type_span.type', start, type.end)
        visit(type)
        range(last ? 'template_type_span.tail' : 'template_type_span.middle', type.end, span.end)
        start = span.end
      }
      assert.equal(start, n.end, text)
    } else if (ts.isMappedTypeNode(n)) {
      atom('mapped', 'mapped_type', 'braces')
      mappedType(n)
    } else if (ts.isTypeLiteralNode(n)) {
      atom('object', 'type_literal', 'braces')
      const [open, , close] = n.getChildren(file)
      assert.deepEqual([open.kind, close.kind], [k.OpenBraceToken, k.CloseBraceToken], text)
      if (!n.members.length) cover('emptyObjectType')
      typeMembers(n.members, open.end, close.pos)
    } else if (ts.isTupleTypeNode(n)) {
      atom('tuple', 'tuple_type', 'brackets')
      const [open, , close] = n.getChildren(file)
      assert.deepEqual([open.kind, close.kind], [k.OpenBracketToken, k.CloseBracketToken], text)
      assert.deepEqual([n.elements.pos, n.elements.end], [open.end, close.pos], text)
      if (!n.elements.length) cover('emptyTuple')
      if (n.elements.hasTrailingComma) cover('tupleComma')
      n.elements.forEach(tupleElement)
    } else if (ts.isJSDocAllType(n)) {
      atom('all', 'jsdoc_all_type', 'star')
    } else if (ts.isJSDocUnknownType(n)) {
      atom('question', 'jsdoc_question_type', 'unknown')
    } else if (ts.isJSDocNullableType(n)) {
      assert.equal(n.postfix, false, text)
      atom('question', 'jsdoc_question_type', 'nullable')
      visit(n.type)
    } else if (ts.isJSDocNonNullableType(n)) {
      assert.equal(n.postfix, false, text)
      atom('bang', 'jsdoc_non_nullable_type', 'bang')
      visitPrimary(n.type, true)
    } else if (ts.isJSDocFunctionType(n)) {
      atom('jsdoc_function', 'jsdoc_function_type', 'signature')
      const [keyword] = n.getChildren(file)
      assert.deepEqual([keyword.kind, keyword.pos], [k.FunctionKeyword, n.pos], text)
      signatureTail(n, keyword.end, 'jsdoc')
    } else if (ts.isTypeReferenceNode(n) && ts.isIdentifier(n.typeName) && n.typeName.text === 'function') {
      assert.deepEqual([n.typeName.pos, n.typeName.end, n.typeArguments], [n.pos, n.end, undefined], text)
      atom('jsdoc_function', 'jsdoc_function_type', 'reference')
    } else if (ts.isImportTypeNode(n)) {
      atom('import', 'import_type', n.isTypeOf ? 'typeof' : 'plain')
      imported(n)
    } else if (ts.isTypeReferenceNode(n) || ts.isTypeQueryNode(n)) {
      const query = ts.isTypeQueryNode(n)
      const name = query ? n.exprName : n.typeName
      const children = n.getChildren(file)
      if (query) {
        assert.deepEqual([children[0].kind, children[0].end], [k.TypeOfKeyword, name.pos], text)
        if (!n.typeArguments) cover('queryAbsent')
        else if (!n.typeArguments.length) cover('queryEmpty')
        else if (n.typeArguments.some(arg => arg.typeArguments?.length)) cover('queryNested')
      }
      let head = name
      while (ts.isQualifiedName(head)) head = head.left
      if (query) mark('primary_type.query')
      else if (!afterBang || !['keyof', 'readonly', 'unique', 'infer', 'new'].includes(head.text)) {
        mark('primary_type.reference')
      }
      const dot = children.find(child => child.kind === k.DotToken)
      const end = dot?.end ?? name.end
      range(query ? 'type_query.name' : 'type_reference.entity', n.pos, end)
      entity(name)
      if (dot) range('entity_name.type_dot', name.end, dot.end)
      attachedArguments(n, children, query ? 'type_query' : 'type_reference', end)
    } else if (ts.isParenthesizedTypeNode(n)) {
      atom('group', 'parenthesized_type', 'group')
      visit(n.type)
    } else if (ts.isThisTypeNode(n)) {
      atom('this', 'this_type', 'this')
    } else if (ts.isLiteralTypeNode(n)) {
      const negative = ts.isPrefixUnaryExpression(n.literal)
      if (negative) assert.equal(n.literal.operator, k.MinusToken, text)
      const label = typeLiterals.get((negative ? n.literal.operand : n.literal).kind)
      assert.ok(label, text)
      atom('literal', 'literal_type', negative ? 'negative_' + label : label)
    } else {
      const label = ts.tokenToString(n.kind)
      assert.ok(typeKeywords.includes(label), text)
      atom('keyword', 'keyword_type', label)
    }
  }
  function typeOrPredicate(node) {
    const mask = ts.NodeFlags.YieldContext | ts.NodeFlags.AwaitContext
    const named = ts.isTypePredicateNode(node) && !node.assertsModifier && ts.isIdentifier(node.parameterName)
    const active = named ? signatureContext(node.parent) : 0
    assert.equal(node.flags & mask, active, text)
    if (named) {
      const { parameterName: name, type } = node
      const [, is] = node.getChildren(file)
      assert.deepEqual([is.kind, is.pos, is.end, name.pos, type.end],
        [k.IsKeyword, name.end, type.pos, node.pos, node.end], text)
      assert.deepEqual([name.flags & mask, type.flags & mask], [active, 0], text)
      if (active === mask) cover('nestedPredicate')
      range('type_or_predicate.predicate', node.pos, node.end)
      range('type_predicate.name', node.pos, node.end)
      range('identifier_reference.name', name.pos, name.end)
      return visit(type)
    }
    range('type_or_predicate.type', node.pos, node.end)
    visit(node)
  }
  if (returnType === 'assignment') expression(node, true)
  else if (returnType === 'classElement') classElement(node)
  else if (returnType === 'function') callable(node)
  else if (returnType === 'classDefinition') classDefinition(node)
  else if (returnType === 'declaration') declaration(node)
  else if (returnType === 'statement') statement(node)
  else if (returnType === 'file') {
    range('file.elements', node.statements.pos, node.statements.end)
    statements(node.statements)
  }
  else if (returnType === 'variable') {
    if (ts.isVariableStatement(node)) variable(node)
    else if (ts.isVariableDeclarationList(node)) variableList(node)
    else {
      assert.ok(ts.isVariableDeclaration(node), text)
      range('variable_declaration.binding', node.pos, node.end)
      binding(node)
    }
  }
  else if (returnType) {
    assert.ok(ts.isFunctionDeclaration(node.parent) || ts.isFunctionOrConstructorTypeNode(node.parent) ||
      signatureMember(node.parent), text)
    typeOrPredicate(node)
  } else visit(node)
  return expected
}

const missingFollows = new Set([...followLabels, 'miss', genericFunctionCall, ...callableErrors.keys(),
  1260, 1110, 1003, 1005, 1109, 1138, 1359, 1433, 18009]
  .flatMap(label => [label + '.ts', label + '.tsx']))
const fallbackDiagnostics = new Map([
  ['f<T>>=x', [[1005, 3]]], ['f<T>>>=x', [[1005, 3]]], ['f<T> >=x', [[1109, 5]]], ['f<T>\n>x', [[1109, 5]]],
  ['f<T,,U>+x', [[1109, 4]]], ['f<T U>(x)', [[1005, 4]]], ['f<(T>+x', [[1005, 7]]],
  ['f<if>(x)', [[1109, 2], [1005, 4], [1005, 8]]], ['f<T, if>(x)', [[1109, 5], [1005, 7], [1005, 11]]],
  ['f<,>+x', [[1109, 2], [1109, 3]]], ['f<A|>+x', [[1109, 4]]], ['f<A[T>+x', [[1005, 8]]],
  ['f<??T>(x)', [[1109, 2]]], ['f<(??T)>(x)', [[1109, 3]]],
  ['f<A extends B ? T : U>+x', [[1005, 4]]], ['f<A\nextends B ? T : U>(x)', [[1128, 4]]],
  ['f<A extends B ? F<K : U>+x', [[1005, 4]]], ['f<A extends B ? T : U(x)', [[1005, 4]]],
  ['f<A extends B ? T : F<U>(x)', [[1005, 4]]], ['f<A extends B ? F<K : U(x)', [[1005, 4]]],
  ['f<A extends B ? F<K : U>>x', [[1005, 4]]],
  ['f<T.>+x', [[1003, 4]]], ['f<T. + y>(x)', [[1003, 5]]], ['f<typeof !>+x', [[1109, 10]]],
  ['f<A extends B. ? X : Y>+x', [[1005, 4], [1003, 15]]],
  ['f<infer U>+x', [[1005, 8]]], ['f<infer const>(x)', [[1005, 8], [1134, 13]]],
  ['f<infer U\nextends V ? X : Y>(x)', [[1005, 8], [1128, 10]]],
  ['f<[x:T]>+z', [[1005, 4]]], ['f<[if:T]>(z)', [[1137, 3], [1005, 5], [1434, 6], [1128, 7], [1109, 8]]],
  ['f<asserts if>(x)', [[1005, 10], [1005, 12], [1005, 16]]], ['f<this\nis X>(x)', [[1228, 7]]],
  ['f<A & () => T>+x', [[1109, 7], [1005, 9]]], ['f<A | new() => T>+x', [[1109, 10], [1005, 12]]],
  ['f<(x,1,y)=>T>(g)', [[1005, 9]]], ['f<(x:T T<U>>(g)', [[1005, 4], [1434, 5]]],
  ['f<(T,U T<U>>(g)', [[1005, 7]]],
  ['f<(public x)>(x)', [[1005, 10], [1128, 11], [1109, 12]]],
  ['f<(p\\u0075blic x)>(x)', [[1005, 15], [1128, 16], [1109, 17]]],
  ['f<(public ...x)=>T>(x)', [[1005, 10], [1434, 13], [1128, 14], [1128, 15]]],
  ['f<(@d x)>(x)', [[1109, 5], [1005, 6], [1128, 7], [1109, 8]]],
  ['f<new (public 1,y)=>T>(x)', [[1005, 14], [1005, 17], [1128, 18]]],
  ['f<new (public if)=>T>(x)', [[1005, 14], [1005, 16], [1005, 17]]],
  ['f<(#p)=>T>(x)', [[1005, 6]]], ['f<(...class)=>T>(x)', [[1109, 3], [1005, 11], [1128, 12]]],
  ['f<(x,:T)=>T>(x)', [[1109, 5], [1434, 6], [1128, 7], [1128, 8]]],
  ['f<(?)=>T>(x)', [[1109, 3], [1109, 4], [1005, 5]]],
  ['f<new (:T)=>T>(x)', [[1109, 7], [1434, 8], [1128, 9], [1128, 10]]],
  ['f<(x=1>(x)', [[1005, 10]]], ['f<(x= /*π*/ >(x)', [[1109, 13], [1005, 17]]],
  ['f<([x=])=>T>(x)', [[1109, 6], [1005, 8]]], ['f<({x=})=>T>(x)', [[1109, 6], [1005, 8]]],
  ['f<([x=, y])=>T>(x)', [[1109, 6], [1005, 11]]], ['f<({x:y=})=>T>(x)', [[1109, 8], [1005, 10]]],
])
function compareDelimited(file, view, owner, pos, { args, stop, trace }) {
  const { text } = file
  const formal = ts.isFunctionDeclaration(owner)
  const call = ts.isCallExpression(owner) && !owner.typeArguments
  const parens = formal || call
  const alias = ts.isTypeAliasDeclaration(owner)
  const children = owner.getChildren(file)
  const index = formal || alias ? children.indexOf(owner.name) + 1 : 1
  const open = children[index]
  const gap = splitTypeOpen(open, index, children)
  const [list, close] = children.slice(gap ? index : index + 1)
  assert.deepEqual([list.kind, close.kind], [k.SyntaxList, parens ? k.CloseParenToken : k.GreaterThanToken], text)
  const values = call ? owner.arguments : formal ? owner.parameters : alias ? owner.typeParameters : owner.typeArguments
  assert.deepEqual([values.pos, values.end], [list.pos, close.pos], text)
  let start
  if (gap) {
    assert.ok(ts.isFunctionTypeNode(values[0]) && values[0].pos === list.pos, text)
    assert.equal(view.offset(children[index - 1].end), pos, text)
    const scan = scannerOracle(file, view)
    start = view.offset(list.pos) - 1
    assert.deepEqual(scan(pos, 'normal').split('\t').slice(0, 3), ['leftShift', String(start), String(start + 2)], text)
    assert.deepEqual(trace[0], ['typeDelimiter', scan(pos, 'typeDelimiter')], text)
  } else {
    assert.equal(open.kind, parens ? k.OpenParenToken : k.LessThanToken, text)
    assert.deepEqual([view.offset(open.pos), open.end], [pos, values.pos], text)
    start = view.span(open)[0]
    compareTrace(file, trace.slice(0, 1), open)
  }
  const span = [view.offset(values.pos), view.offset(values.end)]
  assert.deepEqual(args, { span: [start, view.offset(close.end)], items: { span,
    trailingComma: values.hasTrailingComma, values: values.map(n => projectFull(file, layouts, n)) } }, text)
  assert.equal(stop, view.offset(close.end), text)
  compareTrace(file, trace.slice(1, -1), list)
  compareTrace(file, trace.slice(-1), close)
  const first = parens || alias ? 'normal' : 'typeDelimiter'
  const last = alias || ts.isTypeReferenceNode(owner) ? 'typeDelimiter' : 'normal'
  assert.deepEqual(trace.map(([goal]) => goal), [first, ...typeGoals(file, list), last], text)
  return close
}

for (const sample of expressionTypes) {
  const { name, text, args, stop, trace, marks, start, code } = sample
  const file = parse(name, text)
  const view = sourceView(file)
  const ext = name.slice(name.lastIndexOf('.'))
  const loop = ts.isForInStatement(file.statements[0])
  const pos = loop ? 6 : 1
  function find(n) {
    const callee = n.expression ?? n.tag
    if (n.typeArguments && callee?.text === 'f' && view.offset(callee.end) === pos) return n
    return ts.forEachChild(n, find)
  }
  const owner = find(file)
  if (fallbackDiagnostics.has(text)) assert.equal(owner, undefined, text)
  const diagnostics = file.parseDiagnostics.map(d => [d.code, view.offset(d.start)])
  if (code) {
    assert.ok(owner, text)
    const expected = [[code, start]]
    if (text === 'f<new (const x)=>T>(x)') expected.push([1005, 13])
    assert.deepEqual(diagnostics, expected, text)
    checkCallableRange(file, owner, file.parseDiagnostics[0])
    missingFollows.delete(code + ext)
    continue
  }
  if (!owner) {
    assert.deepEqual(diagnostics, fallbackDiagnostics.get(text) ?? [], text)
    assert.deepEqual([args, stop, trace, marks], [null, pos, [], []], text)
    missingFollows.delete('miss' + ext)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  const close = compareDelimited(file, view, owner, pos, sample)
  if (text === genericFunctionCall) missingFollows.delete(text + ext)
  const label = typeFollow(file, close, loop)
  assert.equal(ts.isCallExpression(owner), label === 'call', text)
  assert.equal(ts.isTaggedTemplateExpression(owner), label === 'template', text)
  const expected = [['type_arguments_in_expression.list', pos, stop]]
  for (const arg of owner.typeArguments) {
    expected.push(['type_argument.type', view.offset(arg.pos), view.offset(arg.end)], ...typeMarks(file, view, arg))
  }
  expected.push(['type_arguments_in_expression.' + label, stop, stop])
  assert.deepEqual(marks, expected, text)
  missingFollows.delete(label + ext)
}
assert.equal(missingFollows.size, 0, `Missing type argument decisions for ${[...missingFollows].join(', ')}`)

function parameterExpression(view, root, assignmentRoot = false, callable, expected = []) {
  function visitCallable(n) {
    if (callable) return callable(n)
    expected.push(...typeMarks(n.getSourceFile(), view, n, undefined, 'function'))
  }
  function mark(n, ...ids) {
    for (const id of ids) expected.push([id, view.offset(n.pos), view.offset(n.end)])
  }
  function unary(n, operand = false) {
    if (jsxRoot(n)) {
      if (operand) mark(n, 'unary_expression.jsx')
      else mark(n, 'unary_expression.update', 'update_expression.jsx')
      return visitCallable(n)
    }
    if (ts.isPrefixUnaryExpression(n) && prefixMarks.has(n.operator)) {
      mark(n, prefixMarks.get(n.operator))
      return unary(n.operand, true)
    }
    if (ts.isAwaitExpression(n) || ts.isDeleteExpression(n) || ts.isVoidExpression(n) || ts.isTypeOfExpression(n)) {
      if (ts.isAwaitExpression(n)) mark(n, 'unary_expression.await', 'await_expression.operand')
      else mark(n, ts.isDeleteExpression(n) ? 'unary_expression.delete' :
        ts.isVoidExpression(n) ? 'unary_expression.void' : 'unary_expression.typeof')
      return unary(n.expression, true)
    }
    if (ts.isPostfixUnaryExpression(n)) {
      mark(n, 'unary_expression.update')
      mark(n.operand, 'update_expression.operand')
      leftHandSide(n.operand)
      expected.push([updateMarks.get(n.operator)[1], view.offset(n.operand.end), view.offset(n.end)])
      return
    }
    const update = ts.isPrefixUnaryExpression(n) && updateMarks.get(n.operator)
    mark(n, 'unary_expression.update', update ? update[0] : 'update_expression.operand')
    leftHandSide(update ? n.operand : n)
  }
  function instantiation(base, owner) {
    const file = base.getSourceFile()
    const close = base.getChildren(file).find(n => n.kind === k.GreaterThanToken)
    const start = view.offset(base.expression.end)
    const stop = view.offset(close.end)
    expected.push([owner + '.instantiation', start, stop], ['type_arguments_in_expression.list', start, stop])
    for (const arg of base.typeArguments) {
      expected.push(['type_argument.type', view.offset(arg.pos), view.offset(arg.end)],
        ...typeMarks(file, view, arg))
    }
    const label = typeFollow(file, close, base.flags & ts.NodeFlags.DisallowInContext)
    expected.push(['type_arguments_in_expression.' + label, stop, stop])
  }
  function argumentsList(base, rule) {
    const start = base.typeArguments ? typeEnd(base.getSourceFile(), base) : base.expression.end
    const span = [view.offset(start), view.offset(base.end)]
    expected.push([rule, ...span], ['arguments.parentheses', ...span])
    for (const arg of base.arguments) {
      if (ts.isSpreadElement(arg)) {
        mark(arg, 'argument.spread', 'spread_element.dots')
        assignment(arg.expression)
      } else {
        mark(arg, 'argument.assignment')
        assignment(arg)
      }
    }
  }
  function leftHandSide(base, owner = 'left_hand_side') {
    if (base.questionDotToken) {
      assert.equal(owner, 'left_hand_side')
      leftHandSide(base.expression)
      const stop = view.offset(base.end)
      const start = view.offset(base.expression.end)
      const suffix = view.offset(base.questionDotToken.end)
      expected.push(['left_hand_side.optional', start, stop], ['optional_chain.start', start, stop])
      if (ts.isElementAccessExpression(base)) {
        expected.push(['optional_suffix.element', suffix, stop], ['element_access.brackets', suffix, stop])
        return expression(base.argumentExpression)
      }
      assert.ok(ts.isPropertyAccessExpression(base))
      expected.push(['optional_suffix.property', suffix, stop])
      return mark(base.name, 'property_access.name', 'property_identifier.name')
    }
    if (ts.isNonNullExpression(base)) {
      leftHandSide(base.expression, owner)
      expected.push([owner + '.non_null', view.offset(base.expression.end), view.offset(base.end)])
      return
    }
    if (ts.isElementAccessExpression(base)) {
      leftHandSide(base.expression, owner)
      const span = [view.offset(base.expression.end), view.offset(base.end)]
      expected.push([owner + '.element', ...span], ['element_access.brackets', ...span])
      return expression(base.argumentExpression)
    }
    if (ts.isCallExpression(base)) {
      leftHandSide(base.expression)
      if (base.typeArguments) instantiation(base, 'left_hand_side')
      return argumentsList(base, 'left_hand_side.call')
    }
    if (ts.isPropertyAccessExpression(base)) {
      leftHandSide(base.expression, owner)
      expected.push([owner + '.property', view.offset(base.expression.end), view.offset(base.end)])
      if (ts.isPrivateIdentifier(base.name)) mark(base.name, 'property_access.private', 'private_name.hash')
      else mark(base.name, 'property_access.name', 'property_identifier.name')
      return
    }
    if (base.kind === k.ImportKeyword && owner === 'left_hand_side') {
      assert.ok(ts.isCallExpression(base.parent))
      return mark(base, 'left_hand_side.import', 'import_head.arguments')
    }
    if (base.kind === k.SuperKeyword && owner === 'left_hand_side') {
      const label = ts.isCallExpression(base.parent) ? 'call' : ts.isElementAccessExpression(base.parent) ? 'element' : 'property'
      return mark(base, 'left_hand_side.super', 'super_expression.' + label, 'super_keyword.token')
    }
    mark(base, owner + '.primary')
    if (ts.isIdentifier(base)) mark(base, 'primary_expression.name', 'identifier_reference.name')
    else if (ts.isPrivateIdentifier(base)) mark(base, 'primary_expression.private', 'private_name.hash')
    else if (base.kind === k.ThisKeyword) mark(base, 'primary_expression.this', 'this_expression.keyword')
    else if (ts.isNewExpression(base)) {
      mark(base, 'primary_expression.new')
      const end = base.typeArguments ? typeEnd(base.getSourceFile(), base) : base.expression.end
      expected.push(['new_expression.constructor', view.offset(base.pos), view.offset(end)])
      leftHandSide(base.expression, 'member_expression')
      if (base.typeArguments) instantiation(base, 'member_expression')
      if (base.arguments) argumentsList(base, 'new_expression.arguments')
    } else if (ts.isTemplateExpression(base)) {
      mark(base, 'primary_expression.template', 'template_expression.substituted')
      for (const { expression: value, literal } of base.templateSpans) {
        mark(value, 'template_span.expression')
        expression(value)
        mark(literal, literal.kind === k.TemplateTail ? 'template_span.tail' : 'template_span.middle')
      }
    } else if (ts.isFunctionExpression(base) || ts.isClassExpression(base)) {
      mark(base, ts.isClassExpression(base) ? 'primary_expression.class' : 'primary_expression.function')
      visitCallable(base)
    } else if (ts.isArrayLiteralExpression(base)) {
      mark(base, 'primary_expression.array', 'array_literal.brackets')
      mark(base.elements, 'array_elements.list')
      for (const item of base.elements) {
        if (ts.isOmittedExpression(item)) {
          const file = item.getSourceFile()
          const comma = ts.getTokenAtPosition(file, ts.skipTrivia(file.text, item.pos))
          assert.equal(comma.kind, k.CommaToken)
          mark(comma, 'array_element.elision')
        } else if (ts.isSpreadElement(item)) {
          mark(item, 'array_element.spread', 'spread_element.dots')
          assignment(item.expression)
        } else {
          mark(item, 'array_element.assignment')
          assignment(item)
        }
      }
    } else if (ts.isObjectLiteralExpression(base)) {
      mark(base, 'primary_expression.object', 'object_literal.braces')
      mark(base.properties, 'property_list.list')
      for (const property of base.properties) visitCallable(property)
    } else if (ts.isParenthesizedExpression(base)) {
      mark(base, 'primary_expression.group')
      expression(base.expression)
    } else {
      const [literal] = [...literalKinds].find(([, kind]) => kind === base.kind)
      mark(base, 'primary_expression.literal', 'literal.' + literal)
    }
  }
  const levels = ['logical_or', 'logical_and', 'bitwise_or', 'bitwise_xor', 'bitwise_and',
    'equality', 'relational', 'shift', 'additive', 'multiplicative']
  function binary(n, from) {
    if (!ts.isBinaryExpression(n)) {
      mark(n, ...levels.slice(from).map(level => level + '.operand'), 'exponentiation_expression.unary')
      return unary(n)
    }
    const label = suffixes[ts.tokenToString(n.operatorToken.kind)]
    const power = n.operatorToken.kind === k.AsteriskAsteriskToken
    const index = power ? levels.length : levels.indexOf(label.split('.')[0])
    assert.ok(index >= from, view.raw(n))
    mark(n, ...levels.slice(from, index).map(level => level + '.operand'))
    binary(n.left, index)
    expected.push([label, view.offset(n.operatorToken.pos), view.offset(n.end)])
    binary(n.right, power ? index : index + 1)
  }
  function assignment(n) {
    if (ts.isArrowFunction(n)) return visitCallable(n)
    if (ts.isYieldExpression(n)) {
      const label = n.asteriskToken ? 'delegate' : n.expression ? 'value' : 'bare'
      mark(n, 'assignment_expression.yield', 'yield_expression.' + label)
      if (n.expression) assignment(n.expression)
      return
    }
    if (ts.isBinaryExpression(n) && ts.isAssignmentOperator(n.operatorToken.kind)) {
      assignment(n.left)
      expected.push(...assignmentMarks(view, n))
      return assignment(n.right)
    }
    mark(n, 'assignment_expression.conditional')
    const test = ts.isConditionalExpression(n) ? n.condition : n
    mark(test, 'conditional_expression.binary')
    binary(test, 0)
    if (test !== n) {
      expected.push(['conditional_expression.ternary', view.offset(test.end), view.offset(n.end)])
      assignment(n.whenTrue)
      assignment(n.whenFalse)
    }
  }
  function expression(n) {
    if (ts.isBinaryExpression(n) && n.operatorToken.kind === k.CommaToken) {
      expression(n.left)
      expected.push(['expression.comma', view.offset(n.left.end), view.offset(n.end)])
      return assignment(n.right)
    }
    mark(n, 'expression.assignment')
    assignment(n)
  }
  if (assignmentRoot === 'lhs') leftHandSide(root)
  else if (assignmentRoot === 'exponentiation_expression') binary(root, levels.length)
  else if (levels.includes(assignmentRoot)) binary(root, levels.indexOf(assignmentRoot))
  else if (assignmentRoot === 'expression') expression(root)
  else if (assignmentRoot) assignment(root)
  else unary(root)
  return expected
}

assert.equal(modifierKinds.length, 15)
const missingModifiers = new Set()
for (const kind of modifierKinds) {
  assert.deepEqual(layouts.get(projectKind(kind)), [[], []])
  for (const ext of ['ts', 'tsx', 'd.ts']) for (const active of [false, true]) {
    for (const escaped of [false, true]) missingModifiers.add([ts.tokenToString(kind), ext, active, escaped].join('/'))
  }
}
for (const ext of ['ts', 'tsx', 'd.ts']) {
  for (const label of ['enum', 'newline', 'escaped', 'variable', 'destructuring']) missingModifiers.add(label + '/' + ext)
}
for (const { name, text, tree, trace, marks, code, start, error, miss } of modifiers) {
  const file = parse(name, text)
  const view = sourceView(file)
  const [outer] = file.statements
  const ext = file.isDeclarationFile ? 'd.ts' : file.scriptKind === ts.ScriptKind.TSX ? 'tsx' : 'ts'
  assert.equal(!!miss, ts.isVariableStatement(outer), text)
  if (miss) {
    assert.deepEqual(file.parseDiagnostics, [], text)
    assert.deepEqual(outer.modifiers.map(m => m.kind), [k.ExportKeyword], text)
    const token = outer.declarationList.getFirstToken(file)
    assert.deepEqual([token.kind, token.pos], [k.ConstKeyword, outer.modifiers[0].end], text)
    const binding = outer.declarationList.declarations[0].name
    missingModifiers.delete((ts.isIdentifier(binding) ? 'variable/' : 'destructuring/') + ext)
    if (!file.isDeclarationFile) rustRule(file, 'modifier', view.offset(token.pos), null, [], 'root')
    continue
  }
  const active = ts.isFunctionDeclaration(outer)
  const owner = active ? outer.body.statements[0] : outer
  const isEnum = ts.isEnumDeclaration(owner)
  assert.ok(isEnum || ts.isTypeAliasDeclaration(owner), text)
  const [first, modifier] = isEnum ? owner.modifiers : owner.typeParameters[0].modifiers
  assert.deepEqual([first.kind, first.end], [isEnum ? k.ExportKeyword : k.OutKeyword, modifier.pos], text)
  assert.ok(ts.isModifierKind(modifier.kind), text)
  const word = ts.tokenToString(modifier.kind)
  const escaped = view.raw(modifier).includes('\\')
  assert.equal(escaped, !!code, text)
  if (isEnum) {
    assert.equal(modifier.kind, k.ConstKeyword, text)
    missingModifiers.delete((escaped ? 'escaped/' : text.includes('\n') ? 'newline/' : 'enum/') + ext)
  } else missingModifiers.delete([word, ext, active, escaped].join('/'))
  if (code) {
    assert.equal(code, 1260, text)
    assert.equal(file.parseDiagnostics.length, 1, text)
    assert.deepEqual(view.diagnostic(checkFirstError(file, code, start, error)), view.span(modifier), text)
    if (!active && !file.isDeclarationFile) {
      rustRule(file, 'modifier', view.offset(modifier.pos), { error, offset: start }, [], isEnum ? 'root' : 'permitConst')
    }
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  assert.equal(modifier.flags, owner.flags, text)
  assert.deepEqual(projectFull(file, layouts, modifier), tree, text)
  compareTrace(file, trace, modifier)
  assert.deepEqual(trace.map(([goal]) => goal), ['normal'], text)
  assert.deepEqual(marks, [['modifier.' + word, view.offset(modifier.pos), view.offset(modifier.end)]], text)
  if (!active && !file.isDeclarationFile) {
    rustRule(file, 'modifier', view.offset(modifier.pos), tree, trace, isEnum ? 'root' : 'permitConst')
  }
}
assert.equal(missingModifiers.size, 0, `Missing modifiers for ${[...missingModifiers].join(', ')}`)

const missingParameters = new Set(['empty', 'trailing', 'nested', 'plain', 'constrained', 'default',
  'expression', 'expressionDefault', 'expressionRegex', 'expressionAwait', 'modifiedExpression',
  'staticName', 'activeModifiers', 'escapedModifier', 'escapedName', 'allModifiers',
  1003, 1005, 1109, 1110, 1139, 1260, 1359, 17006, 18016]
  .flatMap(label => [label + '.ts', label + '.tsx']))
for (const sample of typeParameters) {
  const { name, text, marks, code, start, error } = sample
  const file = parse(name, text)
  function cover(label) {
    if (!file.isDeclarationFile) missingParameters.delete(label + name.slice(name.lastIndexOf('.')))
  }
  const [outer] = file.statements
  const alias = ts.isFunctionDeclaration(outer) ? outer.body.statements[0] : outer
  assert.ok(ts.isTypeAliasDeclaration(alias), text)
  if (code) {
    const first = checkFirstError(file, code, start, error)
    if (code === 1260 && alias.typeParameters.some(p =>
      p.modifiers?.some(m => m.getStart(file) === first.start))) cover('escapedModifier')
    cover(code)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  const view = sourceView(file)
  const pos = view.offset(alias.name.end)
  const close = compareDelimited(file, view, alias, pos, sample)
  assert.deepEqual(marks, typeParameterMarks(file, view, alias, alias.name.end, close.end, cover), text)
}
assert.equal(missingParameters.size, 0, `Missing type parameters for ${[...missingParameters].join(', ')}`)

function typeParameterMarks(file, view, owner, start, stop, cover) {
  const { text } = file
  const expected = [['type_parameters.list', view.offset(start), view.offset(stop)]]
  if (!owner.typeParameters.length) cover('empty')
  if (owner.typeParameters.hasTrailingComma) cover('trailing')
  const active = ts.NodeFlags.YieldContext | ts.NodeFlags.AwaitContext
  for (const p of owner.typeParameters) {
    assert.ok(ts.isTypeParameterDeclaration(p) && ts.isIdentifier(p.name), text)
    const list = p.modifiers
    if (list) {
      assert.ok(list.length > 0, text)
      assert.deepEqual([list.pos, list.end, list.hasTrailingComma], [p.pos, p.name.pos, false], text)
      const span = [view.offset(list.pos), view.offset(list.end)]
      expected.push(['type_parameter.modifiers', ...span], ['modifier_list.keywords', ...span])
      let end = list.pos
      for (const modifier of list) {
        assert.ok(ts.isModifierKind(modifier.kind), text)
        assert.deepEqual([modifier.pos, modifier.flags], [end, p.flags], text)
        const word = ts.tokenToString(modifier.kind)
        expected.push(['modifier.' + word, view.offset(end), view.offset(modifier.end)])
        end = modifier.end
      }
      assert.equal(end, p.name.pos, text)
      if (list.length === modifierKinds.length && new Set(list.map(m => m.kind)).size === list.length) {
        cover('allModifiers')
      }
      const statics = list.filter(m => m.kind === k.StaticKeyword).length
      assert.ok(statics <= 1, text)
      if (statics && p.name.text === 'static') cover('staticName')
      if ((p.flags & active) === active) cover('activeModifiers')
      if (p.expression && p.default) cover('modifiedExpression')
    } else assert.equal(p.pos, p.name.pos, text)
    if (view.raw(p.name).includes('\\') && ts.isModifierKind(ts.stringToToken(p.name.text))) cover('escapedName')
    assert.deepEqual([p.flags, p.name.flags & ~ts.NodeFlags.IdentifierHasExtendedUnicodeEscape],
      [owner.flags, owner.flags], text)
    const span = [view.offset(p.name.pos), view.offset(p.name.end)]
    expected.push(['type_parameter.plain', ...span], ['identifier_reference.name', ...span])
    cover('plain')
    let end = p.name.end
    if (p.expression) {
      const expr = p.expression
      assert.deepEqual([p.constraint, expr.flags], [undefined, p.flags], text)
      expected.push(['type_parameter.expression', view.offset(end), view.offset(expr.end)],
        ...parameterExpression(view, expr))
      cover('expression')
      if (p.default) cover('expressionDefault')
      if (ts.isRegularExpressionLiteral(expr)) cover('expressionRegex')
      if (ts.isAwaitExpression(expr)) cover('expressionAwait')
      end = expr.end
    }
    for (const [label, child] of [['constrained', p.constraint], ['default', p.default]]) {
      if (!child) continue
      assert.equal(child.flags & active, 0, text)
      if ((p.flags & active) === active) cover('nested')
      expected.push(['type_parameter.' + label, view.offset(end), view.offset(child.end)],
        ...typeMarks(file, view, child))
      cover(label)
      end = child.end
    }
    assert.equal(end, p.end, text)
  }
  return expected
}

const bindingIds = new Set([
  'binding_name.identifier', 'binding_name.array', 'binding_name.object', 'binding_identifier.name',
  'array_binding_pattern.brackets', 'object_binding_pattern.braces',
  'binding_element.item', 'binding_element.elision', 'binding_property.shorthand',
  'binding_property.renamed', 'rest_binding.dots', 'initializer.equal',
])
const parameterIds = ['parameter.this', 'parameter.binding', 'parameter.optional', 'parameter.annotation',
  'parameter.modifiers', 'modifier_list.keywords', 'decorator_list.decorators', 'decorator.at', 'decorator_expression.operand',
  'parameter.default', 'rest_parameter.dots', 'this_parameter.this', 'annotation.colon']
const parameterCoverage = labels => new Set([...functions.values()].flatMap(flags =>
  ['ts', 'tsx', 'd.ts'].flatMap(ext => labels.map(label => [flags, ext, label].join('/')))))
const missingDecorators = parameterCoverage(['single', 'list', 'stacked', 'await', 'yield', '@d<T>()', '@d?.[x]', '@(d[x])'])
for (const flags of [YieldContext, AwaitContext]) {
  for (const ext of ['ts', 'tsx', 'd.ts']) missingDecorators.add([flags, ext, 'binding'].join('/'))
}
assert.deepEqual(layouts.get('Decorator'), [['expression'], [['expression', 'child']]])
for (const sample of decorators.concat(decoratorLists.map(s => ({ ...s, list: true })))) {
  const { name, text, tree, args, stop, trace, marks, code, start, error, list } = sample
  const file = parse(name, text)
  const view = sourceView(file)
  const [outer] = file.statements
  const target = outer.body?.statements[0] ?? outer
  const owner = target.parameters?.[0] ?? target
  const nodes = owner.modifiers
  assert.ok(nodes.length && nodes.every(ts.isDecorator), text)
  const ext = file.isDeclarationFile ? 'd.ts' : file.scriptKind === ts.ScriptKind.TSX ? 'tsx' : 'ts'
  const flags = nodes[0].flags & (AwaitContext | YieldContext)
  const cover = label => missingDecorators.delete([flags, ext, label].join('/'))
  const word = text.match(/@(await|yield)\b/)?.[1]
  if (word) cover(word)
  const active = word === 'await' ? flags & AwaitContext : word === 'yield' && flags & YieldContext
  assert.equal(code, active ? 1109 : undefined, text)
  if (code) {
    assert.equal(file.parseDiagnostics.length, 1, text)
    checkFirstError(file, code, start, error)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  assert.ok(ts.isClassDeclaration(owner) || ts.isParameter(owner), text)
  const span = [view.offset(nodes.pos), view.offset(nodes.end)]
  if (ts.isParameter(owner) && ts.isArrayBindingPattern(owner.name)) {
    assert.equal(nodes.end, owner.name.pos, text)
    cover('binding')
  }
  const values = nodes.map(n => projectFull(file, layouts, n))
  const expected = []
  if (list) {
    cover(nodes.length > 1 ? 'stacked' : 'list')
    assert.equal(nodes.hasTrailingComma, false, text)
    assert.deepEqual(args, { span, items: { span, values, trailingComma: false } }, text)
    assert.equal(stop, span[1], text)
    expected.push(['decorator_list.decorators', ...span])
  } else {
    cover('single')
    assert.deepEqual([tree], values, text)
  }
  const root = list ? owner.getChildren(file)[0] : nodes[0]
  assert.deepEqual([root.pos, root.end], [nodes.pos, nodes.end], text)
  compareTrace(file, trace, root)
  const goals = []
  function visit(n) {
    if (ts.isToken(n)) goals.push(n.kind === k.LessThanToken ? 'typeDelimiter' : 'normal')
    else n.getChildren(file).forEach(visit)
  }
  visit(root)
  assert.deepEqual(trace.map(([goal]) => goal), goals, text)
  for (const n of nodes) {
    cover(n.getText(file))
    const [at] = n.getChildren(file)
    assert.deepEqual([at.kind, at.end, n.expression.end], [k.AtToken, n.expression.pos, n.end], text)
    expected.push(['decorator.at', view.offset(n.pos), view.offset(n.end)],
      ['decorator_expression.operand', view.offset(at.end), view.offset(n.end)])
  }
  assert.deepEqual(marks.filter(([id]) => id.startsWith('decorator')), expected, text)
}
assert.equal(missingDecorators.size, 0, `Missing decorators for ${[...missingDecorators].join(', ')}`)
const missingThis = parameterCoverage(['bare', 'fixed', 'braced', 'generic', 1003, 1005, 1110, 1260])
const parameterLabels = [...parameterIds, 'binding_name.array', 'binding_name.object', 'initializer.equal',
  'await', 'yield', 'regex', 'staticName', 'escapedName', 'secondKeywords', 1003, 1109, 1110, 1260, 1359, 1433, 18009]
const missingParams = parameterCoverage(parameterLabels)
const missingLists = parameterCoverage([...parameterLabels, 'empty', 'trailing', 'multiple', 1005, 1138, 1390])
const parameterCases = thisParameters.map(sample => ({ ...sample, direct: true })).concat(parameters)
for (const sample of parameterCases.concat(parameterLists.map(sample => ({ ...sample, list: true })))) {
  const { name, text, tree, trace, marks, code, start, error, direct, list } = sample
  const file = parse(name, text)
  const [fn] = file.statements
  assert.ok(ts.isFunctionDeclaration(fn), text)
  const flags = (fn.asteriskToken ? YieldContext : 0) |
    (fn.modifiers?.some(m => m.kind === k.AsyncKeyword) ? AwaitContext : 0)
  const ext = file.isDeclarationFile ? 'd.ts' : file.scriptKind === ts.ScriptKind.TSX ? 'tsx' : 'ts'
  const missing = list ? missingLists : direct ? missingThis : missingParams
  const cover = label => missing.delete([flags, ext, label].join('/'))
  const view = sourceView(file)
  if (code) {
    const first = checkFirstError(file, code, start, error)
    if (code === 1433) {
      const m = fn.parameters.find(p => p.name.text === 'this').modifiers[0]
      assert.deepEqual(view.diagnostic(first), [view.offset(m.pos), view.offset(m.end)], text)
    }
    if (text.includes('@d this:')) assert.deepEqual(file.parseDiagnostics.map(d => d.code), [1110, 1433], text)
    if (direct) assert.equal(file.parseDiagnostics.length, 1, text)
    cover(code)
    continue
  }
  const expected = []
  if (list) {
    assert.deepEqual(file.parseDiagnostics, [], text)
    const pos = view.offset(fn.name.end)
    const close = compareDelimited(file, view, fn, pos, sample)
    expected.push(['parameter_list.parameters', pos, view.offset(close.end)])
    if (!fn.parameters.length) cover('empty')
    if (fn.parameters.length > 1) cover('multiple')
    if (fn.parameters.hasTrailingComma) cover('trailing')
  } else {
    assert.equal(fn.parameters.length, 1, text)
    const [p] = fn.parameters
    assert.deepEqual(projectFull(file, layouts, p), tree, text)
    compareTrace(file, trace, p)
    assert.deepEqual(trace.map(([goal]) => goal), typeGoals(file, p), text)
  }
  for (const p of fn.parameters) expected.push(...parameterMarks(file, view, p, flags, direct, cover))
  const actual = direct ? marks : marks.filter(([id, start, end]) =>
    id === 'parameter_list.parameters' || bindingIds.has(id) || parameterIds.includes(id) || id.startsWith('modifier.') ||
    fn.parameters.some(p => p.type && start >= view.offset(p.type.pos) && end <= view.offset(p.type.end)))
  assert.deepEqual(actual, expected, text)
}
assert.equal(missingThis.size, 0, `Missing this parameters for ${[...missingThis].join(', ')}`)
assert.equal(missingParams.size, 0, `Missing parameters for ${[...missingParams].join(', ')}`)
assert.equal(missingLists.size, 0, `Missing parameter lists for ${[...missingLists].join(', ')}`)

function parameterMarks(file, view, p, flags, direct, cover, complete = false) {
  const { text } = file
  const isThis = ts.isIdentifier(p.name) && p.name.text === 'this'
  if (direct) assert.ok(isThis, text)
  assert.equal(p.flags & (YieldContext | AwaitContext), flags, text)
  assert.equal(p.name.flags & ~ts.NodeFlags.IdentifierHasExtendedUnicodeEscape, p.flags, text)
  const raw = view.raw(p.name)
  if (isThis && raw !== 'this') cover(raw.includes('{') ? 'braced' : 'fixed')
  const expected = []
  function mark(id, node, from = node.pos) {
    expected.push([id, view.offset(from), view.offset(node.end)])
  }
  const mods = p.modifiers
  if (mods) {
    assert.deepEqual([mods.pos, mods.end, mods.hasTrailingComma], [p.pos, (p.dotDotDotToken ?? p.name).pos, false], text)
    mark('parameter.modifiers', mods)
    const outerAwait = ts.isIndexSignatureDeclaration(p.parent) ? 0 : signatureContext(p.parent) & AwaitContext
    let keywords = false
    let groupEnd = -1
    for (const [i, m] of mods.entries()) {
      assert.equal(m.flags, (p.flags & ~AwaitContext) | outerAwait, text)
      const decorator = ts.isDecorator(m)
      if (i > groupEnd && (decorator || !keywords || m.kind === k.StaticKeyword)) {
        groupEnd = i
        while (groupEnd + 1 < mods.length && ts.isDecorator(mods[groupEnd + 1]) === decorator) groupEnd++
        mark(decorator ? 'decorator_list.decorators' : 'modifier_list.keywords', mods[groupEnd], m.pos)
        if (!decorator && keywords) cover('secondKeywords')
        keywords ||= !decorator
      }
      if (decorator) {
        mark('decorator.at', m)
        mark('decorator_expression.operand', m.expression)
        if (complete) {
          expected.push(...parameterExpression(view, m.expression, 'lhs'))
          if (m.expression.questionDotToken) cover('optional_suffix')
        }
        else if (ts.isFunctionOrConstructorTypeNode(p.parent)) {
          assert.ok(ts.isIdentifier(m.expression), text)
          mark('left_hand_side.primary', m.expression)
          mark('primary_expression.name', m.expression)
          mark('identifier_reference.name', m.expression)
        }
      } else mark('modifier.' + ts.tokenToString(m.kind), m)
    }
    if (p.name.text === 'static' && mods.some(m => m.kind === k.StaticKeyword)) cover('staticName')
  }
  if (p.name.text === 'public' && raw.includes('\\')) cover('escapedName')
  if (!direct) mark(isThis ? 'parameter.this' : 'parameter.binding', isThis ? p : p.name, mods?.end ?? p.pos)
  if (isThis) mark('this_parameter.this', p)
  else {
    if (p.dotDotDotToken) mark('rest_parameter.dots', p.dotDotDotToken)
    expected.push(...bindingMarks(file, view, p.name, complete))
    if (p.questionToken) mark('parameter.optional', p.questionToken)
  }
  if (p.type) {
    const inheritsBound = ts.isFunctionOrConstructorTypeNode(p.type) || ts.isInferTypeNode(p.type) ||
      ts.isTypeOperatorNode(p.type) || ts.isUnionTypeNode(p.type) || ts.isIntersectionTypeNode(p.type)
    const clear = YieldContext | AwaitContext | (inheritsBound ? 0 : ts.NodeFlags.DisallowConditionalTypesContext)
    assert.equal(p.type.flags, p.flags & ~clear, text)
    const from = (p.questionToken ?? p.name).end
    if (!isThis) mark('parameter.annotation', p.type, from)
    mark('annotation.colon', p.type, from)
    expected.push(...typeMarks(file, view, p.type))
    if (p.type.typeArguments?.length === 2) cover('generic')
  } else if (raw === 'this') cover('bare')
  if (p.initializer) {
    const init = p.initializer
    assert.equal(init.flags, p.flags, text)
    const from = (p.type ?? p.questionToken ?? p.name).end
    mark('parameter.default', init, from)
    mark('initializer.equal', init, from)
    if (complete) expected.push(...typeMarks(file, view, init, cover, 'assignment'))
    if (ts.isRegularExpressionLiteral(init)) cover('regex')
    for (const [word, bit, kind] of [['await', AwaitContext, k.AwaitExpression], ['yield', YieldContext, k.YieldExpression]]) {
      if (!view.raw(init).startsWith(word + ' +')) continue
      assert.equal(init.kind, flags & bit ? kind : k.BinaryExpression, text)
      cover(word)
    }
  }
  for (const [id] of expected) cover(id)
  return expected
}

const missingBindings = new Set([...bindingIds, 'loop', 'async', 'error'].flatMap(id => [id + '.ts', id + '.tsx']))
for (const { name, text, tree, trace, marks, code, start, error } of bindings) {
  const file = parse(name, text)
  const ext = name.slice(name.lastIndexOf('.'))
  if (code) {
    checkFirstError(file, code, start, error)
    missingBindings.delete('error' + ext)
    continue
  }
  const view = sourceView(file)
  assert.deepEqual(file.parseDiagnostics, [], text)
  const [outer] = file.statements
  const stmt = ts.isFunctionDeclaration(outer) ? outer.body.statements[0] : outer
  const loop = ts.isForStatement(stmt)
  const node = (loop ? stmt.initializer : stmt.declarationList).declarations[0].name
  assert.equal(node.flags & (ts.NodeFlags.DisallowInContext | AwaitContext),
    loop ? ts.NodeFlags.DisallowInContext : stmt === outer ? 0 : AwaitContext, text)
  if (loop || stmt !== outer) missingBindings.delete((loop ? 'loop' : 'async') + ext)
  assert.deepEqual(projectFull(file, layouts, node), tree, text)
  compareTrace(file, trace, node)
  for (const [goal, row] of trace) assert.equal(goal, row.startsWith('regex\t') ? 'regex' : 'normal', text)
  const expected = bindingMarks(file, view, node)
  for (const [id] of expected) missingBindings.delete(id + ext)
  assert.deepEqual(marks.filter(([id]) => bindingIds.has(id)), expected, text)
}
assert.equal(missingBindings.size, 0, `Missing bindings for ${[...missingBindings].join(', ')}`)

function bindingMarks(file, view, node, complete = false) {
  const expected = []
  function visit(n, index, siblings) {
    function mark(id, end = n.end) {
      expected.push([id, view.offset(n.pos), view.offset(end)])
    }
    if (ts.isArrayBindingPattern(n)) {
      mark('binding_name.array')
      mark('array_binding_pattern.brackets')
    } else if (ts.isObjectBindingPattern(n)) {
      mark('binding_name.object')
      mark('object_binding_pattern.braces')
    } else if (ts.isBindingElement(n)) {
      if (ts.isArrayBindingPattern(n.parent)) mark('binding_element.item')
      else mark(n.propertyName ? 'binding_property.renamed' : 'binding_property.shorthand')
    } else if (ts.isOmittedExpression(n) && ts.isArrayBindingPattern(n.parent)) {
      const comma = siblings[index + 1]
      assert.equal(comma?.kind, k.CommaToken, file.text)
      mark('binding_element.elision', comma.end)
    } else if (ts.isBindingElement(n.parent)) {
      if (complete && n === n.parent.initializer) {
        expected.push(...typeMarks(file, view, n, undefined, 'assignment'))
        return
      }
      if (complete && n === n.parent.propertyName) {
        assert.ok(ts.isIdentifier(n), file.text)
        mark('property_name.name')
        mark('property_identifier.name')
      }
      if (n === n.parent.dotDotDotToken) mark('rest_binding.dots')
      if (n.kind === k.EqualsToken) mark('initializer.equal', n.parent.initializer.end)
      if (n === n.parent.name && (n.parent.propertyName || ts.isArrayBindingPattern(n.parent.parent))) {
        mark('binding_name.identifier')
      }
      if (n === n.parent.name) mark('binding_identifier.name')
    } else if (n === node) {
      mark('binding_name.identifier')
      mark('binding_identifier.name')
    }
    if (!ts.isToken(n)) n.getChildren(file).forEach(visit)
  }
  visit(node)
  return expected
}

const roles = new Map([
  ['identifier_reference', s => s.expression],
  ['binding_identifier', s => s.declarationList?.declarations[0]?.name],
  ['label_identifier', s => s.label],
  ['property_identifier', s => s.expression?.name],
])
const words = new Set(Array.from({ length: k.LastKeyword - k.FirstKeyword + 1 },
  (_, i) => ts.tokenToString(k.FirstKeyword + i)))

const starts = new Map([['.ts', new Map()], ['.tsx', new Map()]])
for (const { name, text, start, hit } of typeStarts) {
  const file = parse(name, text)
  const view = sourceView(file)
  const input = text.slice(9, -1)
  assert.equal(text, 'let x:T? ' + input + ';')
  assert.equal(start, view.offset(8), text)
  const type = file.statements[0].declarationList.declarations[0].type
  const node = ts.isConditionalTypeNode(type) ? type.checkType : type
  const first = file.parseDiagnostics[0]
  assert.equal(hit, first?.code === 1005 && first.start === 7, text)
  assert.equal(node.kind, hit ? k.TypeReference : k.JSDocNullableType, text)
  assert.deepEqual(view.span(node), [6, hit ? 7 : 8], text)
  if (!hit) assert.equal(node.postfix, true, text)
  const base = hit ? node : node.type
  assert.equal(base.kind, k.TypeReference, text)
  assert.deepEqual(view.span(base), [6, 7], text)
  assert.equal(view.raw(base.typeName), 'T', text)
  const results = starts.get(name.slice(name.lastIndexOf('.')))
  assert.ok(results && !results.has(input), name)
  results.set(input, hit)
}
for (const [ext, results] of starts) {
  for (const word of words) {
    assert.ok(results.has(word) && results.has('(' + word + ')'), word + ext)
  }
  for (const input of ['X', '1__0', "'\\8'", '\\u{61', '-1n', '(#1)', '(const)', '((-1n))']) {
    assert.equal(results.get(input), true, input + ext)
  }
  for (const input of ['#1', '#x', '\\u{30', '/*', '- x', '(#!)', 'const', '(((+1)))']) {
    assert.equal(results.get(input), false, input + ext)
  }
}

function compareLeaf(file, node, tree, trace) {
  assert.deepEqual(projectFull(file, layouts, node), tree, file.text)
  compareTrace(file, trace, node)
  const goal = node.kind === k.RegularExpressionLiteral ? 'regex' : 'normal'
  assert.deepEqual(trace.map(([g]) => g), [goal], file.text)
}

const terminalNodes = new Map([
  ['empty_statement', s => s],
  ['semicolon_element', s => s.members[0]],
  ['rest_binding', s => s.declarationList.declarations[0].name.elements[0].dotDotDotToken],
  ['rest_parameter', s => s.parameters[0].dotDotDotToken],
  ['definite_assignment', s => s.declarationList.declarations[0].exclamationToken],
  ['jsdoc_all_type', s => s.declarationList.declarations[0].type],
  ['assignment_operator', s => s.expression.operatorToken],
])
const terminalLabels = new Map(['ts', 'tsx', 'd.ts'].map(ext => [ext, new Set()]))
for (const { name, text, rule, label, tree, trace } of terminals) {
  const file = parse(name, text)
  assert.deepEqual(file.parseDiagnostics, [], text)
  const node = terminalNodes.get(rule)(file.statements[0])
  assert.deepEqual(projectFull(file, layouts, node), tree, text)
  compareTrace(file, trace, node)
  const type = rule === 'jsdoc_all_type'
  assert.deepEqual(trace.map(([g]) => g), [type ? 'typeDelimiter' : 'normal'], text)
  const seen = terminalLabels.get(name.slice(name.indexOf('.') + 1))
  const id = type && text.endsWith('*=v;') ? 'splitStar' : rule + '.' + label
  assert.ok(!seen.has(id), name)
  seen.add(id)
  rustRule(file, rule, sourceView(file).offset(node.pos), tree, trace)
}
for (const [ext, labels] of terminalLabels) {
  assert.ok(labels.has('splitStar') && labels.has('jsdoc_all_type.star'), ext)
  assert.equal(labels.size, 23, ext)
}

const terminalNext = new Map([
  ['empty_statement', s => ts.isExpressionStatement(s) && s],
  ['semicolon_element', s => ts.isPropertyDeclaration(s.members[0]) && s.members[0]],
  ['rest_binding', s => s.declarationList.declarations[0].name.elements[0]],
  ['rest_parameter', s => s.parameters[0]],
  ['definite_assignment', (s, next) => !s.declarationList.declarations[0].exclamationToken &&
    ts.isPrefixUnaryExpression(next.expression) && next.expression.operator === ts.SyntaxKind.ExclamationToken && next],
  ['jsdoc_all_type', s => s.declarationList.declarations[0].type],
  ['assignment_operator', s => s.expression.operatorToken],
])
for (const { name, text, rule, pos } of terminalMisses) {
  const file = parse(name, text)
  assert.deepEqual(file.parseDiagnostics, [], text)
  const next = terminalNext.get(rule)(...file.statements)
  assert.ok(next, text)
  assert.equal(sourceView(file).offset(next.pos), pos, text)
  if (rule.startsWith('rest_')) assert.equal(next.dotDotDotToken, undefined, text)
  if (rule === 'jsdoc_all_type') assert.ok(ts.isTypeReferenceNode(next), text)
  if (rule === 'assignment_operator') assert.equal(next.kind, ts.SyntaxKind.EqualsEqualsToken, text)
  rustRule(file, rule, pos, null, [])
}

const partKinds = new Map([
  ['module_export_name.name', k.Identifier], ['module_export_name.string', k.StringLiteral],
  ['namespace_segment.dot', k.Identifier], ['single_parameter.identifier', k.Parameter],
  ['property_access.name', k.Identifier], ['property_access.private', k.PrivateIdentifier],
])
const missingParts = new Map(['ts', 'tsx', 'd.ts'].map(ext => [ext, new Set(partKinds.keys())]))
for (const { name, text, rule, label, tree, trace } of nameParts) {
  const file = parse(name, text)
  assert.deepEqual(file.parseDiagnostics, [], text)
  const [stmt] = file.statements
  let node, dot
  if (rule === 'module_export_name') {
    const [spec] = stmt.importClause.namedBindings.elements
    assert.equal(spec.name.text, 'local', text)
    node = spec.propertyName
  } else if (rule === 'namespace_segment') {
    assert.ok(ts.isModuleDeclaration(stmt.body), text)
    node = stmt.body.name
    dot = stmt.getChildren(file).at(-2)
    assert.deepEqual([dot.kind, dot.pos, dot.end], [k.DotToken, stmt.name.end, node.pos], text)
    assert.equal(trace[0][0], 'normal', text)
    compareTrace(file, trace.slice(0, 1), dot)
  } else if (rule === 'single_parameter') {
    const arrow = stmt.declarationList.declarations[0].initializer
    assert.ok(ts.isArrowFunction(arrow) && arrow.parameters.length === 1, text)
    node = arrow.parameters[0]
  } else {
    const expr = stmt.expression
    const access = ts.isBinaryExpression(expr) ? expr.left : expr
    assert.ok(ts.isPropertyAccessExpression(access), text)
    node = access.name
  }
  const id = rule + '.' + label
  assert.equal(node.kind, partKinds.get(id), text)
  missingParts.get(name.slice(name.indexOf('.') + 1)).delete(id)
  compareLeaf(file, node, tree, dot ? trace.slice(1) : trace)
  const start = (dot ?? node).pos
  assert.equal(start, text.indexOf(' /*🍐*/ '), text)
  rustRule(file, rule, sourceView(file).offset(start), tree, trace)
}
for (const [ext, missing] of missingParts) assert.deepEqual([...missing], [], ext)

for (const { name, text, rule, pos } of namePartMisses) {
  const file = parse(name, text)
  const [stmt] = file.statements
  const view = sourceView(file)
  let next
  if (rule === 'property_access') {
    next = stmt.expression.name
    assert.ok(ts.isIdentifier(next) && next.pos === next.end, text)
    const [error] = file.parseDiagnostics
    const at = text.endsWith('in y;') ? pos : view.offset(ts.skipTrivia(text, next.pos))
    assert.deepEqual([error.code, view.offset(error.start)], [1003, at], text)
  } else {
    assert.deepEqual(file.parseDiagnostics, [], text)
    if (rule === 'module_export_name') {
      next = stmt.importClause.namedBindings.elements
      assert.equal(next.length, 0, text)
    } else if (rule === 'namespace_segment') {
      next = stmt.body
      assert.ok(ts.isModuleBlock(next), text)
    } else {
      const arrow = stmt.declarationList.declarations[0].initializer
      assert.ok(ts.isArrowFunction(arrow), text)
      next = arrow.getFirstToken(file)
      assert.equal(next.kind, k.OpenParenToken, text)
    }
  }
  assert.equal(view.offset(next.pos), pos, text)
  rustRule(file, rule, pos, null, [])
}

function typeWordNode(file, rule) {
  const { type, initializer } = file.statements[0].declarationList.declarations[0]
  if (rule !== 'async_arrow_head') return ts.isTypePredicateNode(type) ? type.parameterName : type
  assert.ok(ts.isArrowFunction(initializer) && initializer.modifiers?.length === 1, file.text)
  return initializer.modifiers[0]
}

const typeWordLabels = [...typeKeywords, 'this', 'async']
const typeWordCoverage = new Map(['ts', 'tsx', 'd.ts'].map(ext => [ext, new Set()]))
for (const [probe, samples] of [[false, typeWords], [true, probedWords]]) {
  for (const { name, text, rule, label, tree, trace } of samples) {
    const file = parse(name, text)
    const view = sourceView(file)
    const node = typeWordNode(file, rule)
    const pos = view.offset(node.pos)
    const raw = view.raw(node)
    const seen = typeWordCoverage.get(name.slice(name.indexOf('.') + 1))
    assert.equal(node.pos, text.indexOf(' /*🍐*/ '), text)
    assert.equal(node.kind, label === 'this' ? k.ThisType : ts.stringToToken(label), text)
    assert.equal(rule, label === 'this' ? 'this_type' : label === 'async' ? 'async_arrow_head' : 'keyword_type')
    if (probe && raw.includes('\\')) {
      const span = view.span(node)
      assert.deepEqual(file.parseDiagnostics.map(d => [d.code, view.diagnostic(d)]), [[1260, span]], text)
      const clean = parse(name, text.replace(raw, label))
      const plain = typeWordNode(clean, rule)
      assert.equal(node.flags, plain.flags | ts.NodeFlags.ThisNodeHasError, text)
      assert.deepEqual(tree, { ...projectFull(clean, layouts, plain), span }, text)
      assert.deepEqual(trace, [['normal', scannerOracle(file, view)(pos, 'normal')]], text)
      seen.add('escaped.' + rule)
    } else {
      assert.equal(raw, label, text)
      compareLeaf(file, node, tree, trace)
      seen.add(probe ? 'probe.' + rule : label)
    }
    const context = probe ? (file.isDeclarationFile ? 'ambientProbe' : 'typeProbe') : undefined
    rustRule(file, rule, pos, tree, trace, context)
  }
}

for (const { name, text, rule, pos } of typeWordMisses) {
  const file = parse(name, text)
  assert.deepEqual(file.parseDiagnostics, [], text)
  const { type, initializer } = file.statements[0].declarationList.declarations[0]
  const seen = typeWordCoverage.get(name.slice(name.indexOf('.') + 1))
  const next = type ?? initializer
  assert.equal(sourceView(file).offset(next.pos), pos, text)
  if (rule === 'async_arrow_head') {
    if (ts.isIdentifier(next)) {
      assert.equal(next.text, 'async', text)
      assert.ok(ts.isArrowFunction(file.statements[1].expression), text)
      seen.add('lineBreak')
    } else assert.ok(ts.isArrowFunction(next) && !next.modifiers, text)
  } else {
    assert.ok(ts.isTypeReferenceNode(next), text)
    if (ts.isQualifiedName(next.typeName)) seen.add('dot.' + next.typeName.left.text)
  }
  seen.add('miss.' + rule)
  rustRule(file, rule, pos, null, [])
}
for (const [ext, seen] of typeWordCoverage) {
  const rules = ['this_type', 'async_arrow_head', 'keyword_type']
  assert.deepEqual(seen, new Set([...typeWordLabels, 'lineBreak',
    ...typeKeywords.filter(x => x !== 'void').map(x => 'dot.' + x),
    ...rules.flatMap(rule => ['probe.', 'escaped.', 'miss.'].map(tag => tag + rule))]), ext)
}

const namespaceCoverage = new Map(['ts', 'tsx', 'd.ts'].map(ext => [ext, new Set()]))
for (const { name, text, rule, label, tree, trace, pos: miss } of [...namespaceWords, ...namespaceWordMisses]) {
  const file = parse(name, text)
  assert.deepEqual(file.parseDiagnostics, [], text)
  const [stmt] = file.statements
  const importing = rule === 'namespace_import'
  assert.equal(rule, ts.isImportDeclaration(stmt) ? 'namespace_import' : 'namespace_export', text)
  const node = importing ? stmt.importClause.namedBindings : stmt.exportClause
  const start = node ?? stmt.getChildren(file).find(child => child.kind === k.AsteriskToken)
  assert.equal(start.pos, text.indexOf(' /*🍐*/ '), text)
  const pos = sourceView(file).offset(start.pos)
  const scope = importing ? undefined : file.isDeclarationFile ? 'ambientExport' : 'exportBody'
  const seen = namespaceCoverage.get(name.slice(name.indexOf('.') + 1))
  if (miss !== undefined) {
    assert.equal(miss, pos, text)
    if (node) assert.ok(importing ? ts.isNamedImports(node) : ts.isNamedExports(node), text)
    else assert.ok(!importing && stmt.moduleSpecifier, text)
    seen.add(node ? rule + '.miss' : 'bareStar')
    rustRule(file, rule, pos, null, [], scope)
    continue
  }
  assert.equal(label, 'star', text)
  assert.equal(node.kind, importing ? k.NamespaceImport : k.NamespaceExport, text)
  assert.equal(Boolean(node.flags & ts.NodeFlags.AwaitContext), !importing, text)
  assert.equal(Boolean(node.name.flags & ts.NodeFlags.AwaitContext), !importing, text)
  assert.deepEqual(projectFull(file, layouts, node), tree, text)
  compareTrace(file, trace, node)
  assert.deepEqual(trace.map(([goal]) => goal), ['normal', 'normal', 'normal'], text)
  const string = ts.isStringLiteral(node.name)
  assert.ok(string ? !importing : ts.isIdentifier(node.name), text)
  seen.add(string ? 'string' : node.name.text.startsWith('#') ? 'hash' : rule)
  rustRule(file, rule, pos, tree, trace, scope)
}
for (const [ext, seen] of namespaceCoverage) {
  assert.deepEqual(seen, new Set(['namespace_import', 'namespace_export', 'hash', 'string',
    'namespace_import.miss', 'namespace_export.miss', 'bareStar']), ext)
}

const signedCoverage = new Map(['ts', 'tsx', 'd.ts'].map(ext => [ext, new Set()]))
for (const sample of [...signed, ...signedMisses]) {
  const { name, text, tree, trace, marks } = sample
  const file = parse(name, text)
  assert.deepEqual(file.parseDiagnostics, [], text)
  const view = sourceView(file)
  const { type } = file.statements[0]
  const seen = signedCoverage.get(name.slice(name.indexOf('.') + 1))
  const path = ts.isJSDocFunctionType(type)
  const readonly = text.startsWith('type R =')
  const rule = path ? 'jsdoc_namepath_type' : readonly ? 'readonly_modifier' : 'optional_modifier'
  const node = path ? type.parameters[0].type : readonly ? type.readonlyToken : type.questionToken
  const pos = view.offset(text.indexOf(' /*🍐*/ '))
  if (!path) assert.ok(ts.isMappedTypeNode(type), text)
  if (sample.pos !== undefined) {
    assert.deepEqual([sample.rule, sample.pos], [rule, pos], text)
    if (path) {
      assert.ok(ts.isTypeReferenceNode(node), text)
      assert.equal(view.offset(node.pos), pos, text)
    } else {
      assert.equal(node, undefined, text)
      const next = type.getChildren(file).find(n => n.kind === (readonly ? k.OpenBracketToken : k.ColonToken))
      assert.equal(view.offset(next.pos), pos, text)
    }
    seen.add(rule + '.miss')
    rustRule(file, rule, pos, null, [])
    continue
  }
  assert.equal(view.offset(node.pos), pos, text)
  assert.deepEqual(projectFull(file, layouts, node), tree, text)
  let end = node.end
  let label = 'module'
  if (path) {
    assert.ok(ts.isJSDocNamepathType(node), text)
    compareTrace(file, trace, node)
    assert.deepEqual(trace.map(([g]) => g), ['jsdocNamepath'], text)
  } else {
    const required = readonly ? k.ReadonlyKeyword : k.QuestionToken
    const sign = node.kind === k.PlusToken || node.kind === k.MinusToken
    compareTrace(file, trace.slice(0, 1), node)
    if (sign) {
      label = node.kind === k.PlusToken ? 'plus' : 'minus'
      const children = type.getChildren(file)
      const next = children[children.indexOf(node) + 1]
      assert.deepEqual([next.kind, next.pos], [required, node.end], text)
      compareTrace(file, trace.slice(1), next)
      end = next.end
    } else {
      label = readonly ? 'readonly' : 'question'
      assert.equal(node.kind, required, text)
    }
    assert.deepEqual(trace.map(([g]) => g), sign ? ['normal', 'normal'] : ['normal'], text)
  }
  const id = rule + '.' + label
  const stop = view.offset(end)
  assert.deepEqual(marks, [[id, pos, stop]], text)
  seen.add(id)
  rustRule(file, rule, pos, path ? tree : [tree, stop], trace)
}
for (const [ext, seen] of signedCoverage) {
  assert.deepEqual(seen, new Set(['readonly_modifier.readonly', 'readonly_modifier.plus',
    'readonly_modifier.minus', 'optional_modifier.question', 'optional_modifier.plus',
    'optional_modifier.minus', 'jsdoc_namepath_type.module', 'readonly_modifier.miss',
    'optional_modifier.miss', 'jsdoc_namepath_type.miss']), ext)
}

const literalTypeCoverage = new Map(['ts', 'tsx', 'd.ts'].map(ext => [ext, new Set()]))
for (const [probe, samples] of [[false, literalTypes], [true, probedLiteralTypes]]) {
  for (const { name, text, rule, label, tree, trace } of samples) {
    const file = parse(name, text)
    const view = sourceView(file)
    const node = file.statements[0].type
    assert.ok(ts.isLiteralTypeNode(node), text)
    assert.equal(rule, 'literal_type')
    assert.equal(node.pos, text.indexOf(' /*🍐*/ '), text)
    const pos = view.offset(node.pos)
    const { literal } = node
    const signed = ts.isPrefixUnaryExpression(literal)
    if (signed) assert.equal(literal.operator, k.MinusToken, text)
    const leaf = signed ? literal.operand : literal
    assert.equal(label, (signed ? 'negative_' : '') + typeLiterals.get(leaf.kind), text)
    assert.deepEqual(trace.map(([g]) => g), signed ? ['normal', 'normal'] : ['normal'], text)
    const seen = literalTypeCoverage.get(name.slice(name.indexOf('.') + 1))
    if (probe) {
      const span = view.span(node)
      assert.deepEqual(file.parseDiagnostics.map(d => [d.code, view.diagnostic(d)]), [[1260, span]], text)
      const clean = parse(name, text.replace(view.raw(node), label))
      const plain = clean.statements[0].type
      assert.equal(node.flags, plain.flags, text)
      assert.equal(literal.flags, plain.literal.flags | ts.NodeFlags.ThisNodeHasError, text)
      assert.deepEqual(view.span(literal), span, text)
      const expected = projectFull(clean, layouts, plain)
      expected.span = span
      expected.fields[0][1].span = span
      assert.deepEqual(tree, expected, text)
      assert.deepEqual(trace, [['normal', scannerOracle(file, view)(pos, 'normal')]], text)
    } else {
      assert.deepEqual(projectFull(file, layouts, node), tree, text)
      compareTrace(file, trace, node)
      if (leaf.templateFlags & ts.TokenFlags.ContainsInvalidEscape) seen.add('invalidEscape')
    }
    seen.add((probe ? 'probe.' : '') + label)
    const context = probe ? (file.isDeclarationFile ? 'ambientProbe' : 'typeProbe') : undefined
    rustRule(file, rule, pos, tree, trace, context)
  }
}
for (const { name, text, rule, pos } of literalTypeMisses) {
  const file = parse(name, text)
  const [stmt] = file.statements
  const next = stmt.type ?? stmt.declarationList.declarations[0].initializer
  assert.deepEqual(file.parseDiagnostics, [], text)
  assert.equal(rule, 'literal_type')
  assert.equal(sourceView(file).offset(next.pos), pos, text)
  assert.ok(!ts.isLiteralTypeNode(next), text)
  const seen = literalTypeCoverage.get(name.slice(name.indexOf('.') + 1))
  seen.add(next.operator === k.MinusToken ? 'minusMiss' : 'miss')
  rustRule(file, rule, pos, null, [])
}
for (const [ext, seen] of literalTypeCoverage) {
  assert.deepEqual(seen, new Set([...typeLiterals.values(), 'negative_number', 'negative_bigint',
    'probe.null', 'probe.true', 'probe.false', 'invalidEscape', 'miss', 'minusMiss']), ext)
}

const jsxPartCoverage = new Set()
for (const { name, text, rule, scope, pos, tree, trace, marks } of jsxParts) {
  const file = parse(name, text)
  assert.deepEqual(file.parseDiagnostics, [], text)
  const view = sourceView(file)
  const root = file.statements[0].declarationList.declarations[0].initializer
  let node
  let goals
  const ids = []
  if (rule === 'jsx_namespaced_name' || rule === 'jsx_attribute_name') {
    assert.ok(ts.isJsxSelfClosingElement(root), text)
    const attr = rule === 'jsx_attribute_name'
    const first = root.attributes.properties[0]
    node = attr ? first.name ?? first : root.tagName
    if (ts.isJsxNamespacedName(node)) {
      if (attr) ids.push('jsx_attribute_name.namespace')
      ids.push('jsx_namespaced_name.colon')
      goals = ['jsxTag', 'normal', 'jsxTag']
    } else if (attr && ts.isIdentifier(node)) {
      ids.push('jsx_attribute_name.identifier')
      goals = ['jsxTag']
    } else assert.ok(attr ? ts.isJsxSpreadAttribute(node) : ts.isIdentifier(node), text)
  } else {
    const target = scope === 'jsxUnary' ? root.operand : scope === 'jsxChild' ? root.children[0]
      : scope === 'jsxAttribute' ? root.attributes.properties[0].initializer : root
    if (rule === 'jsx_opening_fragment') {
      node = target.openingFragment ?? target
      if (ts.isJsxOpeningFragment(node)) {
        ids.push('jsx_opening_fragment.open')
        goals = [scope === 'jsxChild' || scope === 'jsxAttribute' ? scope : 'normal', 'jsxTag']
      } else assert.ok(ts.isJsxText(node) || ts.isJsxSelfClosingElement(node), text)
    } else {
      assert.equal(rule, 'jsx_closing_fragment')
      const closing = target.closingFragment
      node = view.offset(closing.pos) === pos ? closing : target.children[0]
      if (ts.isJsxClosingFragment(node)) {
        ids.push('jsx_closing_fragment.close')
        goals = ['jsxChild', 'jsxTag']
      } else assert.ok(ts.isJsxExpression(node) || ts.isJsxSelfClosingElement(node), text)
    }
  }
  assert.equal(view.offset(node.pos), pos, text)
  assert.deepEqual(marks, ids.map(id => [id, pos, view.offset(node.end)]), text)
  if (ids.length) {
    assert.deepEqual(projectFull(file, layouts, node), tree, text)
    compareTrace(file, trace, node)
    assert.deepEqual(trace.map(([goal]) => goal), goals, text)
    jsxPartCoverage.add(ids[0] + '.' + scope)
  } else {
    assert.deepEqual([tree, trace], [null, []], text)
    jsxPartCoverage.add(rule + '.miss')
  }
  rustRule(file, rule, pos, tree, trace, scope)
  const plain = parse(name.slice(0, -1), text)
  assert.ok(plain.parseDiagnostics.length, text)
  rustRule(plain, rule, pos, null, [], scope)
}
assert.deepEqual(jsxPartCoverage, new Set([
  ...['ordinary', 'jsxUnary', 'jsxChild', 'jsxAttribute'].flatMap(scope =>
    ['jsx_opening_fragment.open.' + scope, 'jsx_closing_fragment.close.' + scope]),
  'jsx_namespaced_name.colon.ordinary', 'jsx_attribute_name.namespace.ordinary',
  'jsx_attribute_name.identifier.ordinary', 'jsx_opening_fragment.miss',
  'jsx_closing_fragment.miss', 'jsx_namespaced_name.miss', 'jsx_attribute_name.miss',
]))

const modifierPairs = ['root/export', 'root/default', 'permitConst/out',
  'stopStatic/static', 'stopStatic/const', 'stopStatic/async', 'stopStatic/readonly']
const missingModifierPairs = new Set(modifierPairs.flatMap(pair =>
  ['ts', 'tsx'].flatMap(ext => ['hit', 'miss'].map(result => [pair, ext, result].join('/')))))
for (const { name, text, scope, pos, tree, trace, marks } of modifierFollows) {
  const file = parse(name, text)
  assert.deepEqual(file.parseDiagnostics, [], text)
  const view = sourceView(file)
  const token = ts.getTokenAtPosition(file, ts.skipTrivia(text, view.utf16(pos)))
  assert.equal(view.offset(token.pos), pos, text)
  const word = ts.isIdentifier(token) ? token.text : ts.tokenToString(token.kind)
  const hit = token.parent.modifiers?.includes(token)
  if (hit) {
    assert.ok(ts.isModifierKind(token.kind), text)
    compareLeaf(file, token, tree, trace)
    assert.deepEqual(marks, [['modifier.' + word, pos, view.offset(token.end)]], text)
  } else {
    assert.deepEqual([tree, trace, marks], [null, [], []], text)
  }
  const ext = file.scriptKind === ts.ScriptKind.TSX ? 'tsx' : 'ts'
  missingModifierPairs.delete([scope, word, ext, hit ? 'hit' : 'miss'].join('/'))
  rustRule(file, 'modifier', pos, tree, trace, scope)
}
assert.equal(missingModifierPairs.size, 0, `Missing modifier comparisons for ${[...missingModifierPairs].join(', ')}`)

const qualifiedCoverage = new Map(['ts', 'tsx', 'd.ts'].map(ext => [ext, new Set()]))
for (const { name, text, pos, probe, tree, trace, marks, start, error } of qualified) {
  const file = parse(name, text)
  const view = sourceView(file)
  const seen = qualifiedCoverage.get(name.slice(name.indexOf('.') + 1))
  const token = ts.getTokenAtPosition(file, ts.skipTrivia(text, view.utf16(pos)))
  assert.equal(view.offset(token.pos), pos, text)
  if (error) {
    assert.ok(!probe && token.kind === k.DotToken, text)
    const code = text.endsWith('/*') ? 1010 : 1003
    checkFirstError(file, code, start, error)
    rustRule(file, 'qualified_name', pos, { error, offset: start }, [])
    seen.add(code)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  const scope = probe ? (file.isDeclarationFile ? 'ambientProbe' : 'typeProbe') : undefined
  const mode = probe ? 'probe' : 'strict'
  const [stmt] = file.statements
  if (tree === null) {
    const ref = stmt.type
    assert.ok(ts.isTypeReferenceNode(ref), text)
    assert.equal(view.offset(ref.typeName.end), pos, text)
    if (token.kind === k.DotToken) {
      assert.equal(token.parent, ref, text)
      const next = ts.getTokenAtPosition(file, ts.skipTrivia(text, token.end))
      assert.ok(ref.typeArguments && next.kind === k.LessThanToken, text)
      assert.equal(next.pos, token.end, text)
      seen.add(mode + '.typeDot')
    } else {
      assert.ok(token.kind === k.LessThanToken || token.kind === k.SemicolonToken, text)
      seen.add(mode + '.noDot')
    }
    assert.deepEqual([trace, marks], [[], []], text)
  } else {
    assert.equal(token.kind, k.DotToken, text)
    const owner = token.parent
    const privateName = ts.isExpressionStatement(stmt)
    if (privateName) {
      assert.ok(probe && ts.isPropertyAccessExpression(owner) && ts.isPrivateIdentifier(owner.name), text)
      seen.add('private')
    } else {
      assert.ok(ts.isQualifiedName(owner) && ts.isIdentifier(owner.right), text)
      seen.add(mode + '.name')
    }
    const node = privateName ? owner.name : owner.right
    const left = privateName ? owner.expression : owner.left
    assert.deepEqual([left.end, node.pos, node.end], [token.pos, token.end, owner.end], text)
    compareTrace(file, trace.slice(0, 1), token)
    compareLeaf(file, node, tree, trace.slice(1))
    assert.deepEqual(trace.map(([goal]) => goal), ['normal', 'normal'], text)
    const first = view.offset(node.pos)
    const end = view.offset(node.end)
    assert.deepEqual(marks, [
      ['qualified_name.dot', pos, end],
      [privateName ? 'property_access.private' : 'property_access.name', first, end],
      [privateName ? 'private_name.hash' : 'property_identifier.name', first, end],
    ], text)
  }
  rustRule(file, 'qualified_name', pos, tree, trace, scope)
}
for (const [ext, seen] of qualifiedCoverage) {
  assert.deepEqual(seen, new Set(['strict.name', 'strict.typeDot', 'strict.noDot',
    'probe.name', 'probe.typeDot', 'probe.noDot', 'private', 1003, 1010]), ext)
}

const jumpKinds = new Map([['break', k.BreakStatement], ['continue', k.ContinueStatement], ['debugger', k.DebuggerStatement]])
const jumpCoverage = new Map()
for (const word of jumpKinds.keys()) {
  for (const ext of ['ts', 'tsx', 'd.ts']) jumpCoverage.set(word + '.' + ext, new Set())
}
for (const { name, text, context, word, pos, code, error, start, tree, trace, marks } of jumps) {
  const file = parse(name, text)
  const view = sourceView(file)
  const rule = word + '_statement'
  const seen = jumpCoverage.get(word + name.slice(name.indexOf('.')))
  if (error) {
    checkFirstError(file, code, start, error)
    rustRule(file, rule, pos, { error, offset: start }, [], context)
    seen.add(code)
    continue
  }
  const [outer] = file.statements
  const node = ts.isFunctionDeclaration(outer) ? outer.body.statements[0] :
    ts.isBlock(outer) ? outer.statements[0] : outer
  assert.equal(view.offset(node.pos), pos, text)
  rustRule(file, rule, pos, tree, trace, context)
  if (tree === null) {
    assert.ok(ts.isExpressionStatement(node) && ts.isIdentifier(node.expression), text)
    assert.equal(node.expression.text, word + 'able', text)
    assert.deepEqual([code, file.parseDiagnostics, trace, marks], [0, [], [], []], text)
    seen.add('miss')
    continue
  }
  assert.equal(node.kind, jumpKinds.get(word), text)
  if (ts.isFunctionDeclaration(outer)) seen.add(context)
  if (code) {
    assert.equal(context, file.isDeclarationFile ? 'ambientProbe' : 'typeProbe', text)
    const escaped = code === 1260
    const at = escaped ? view.span(node)[0] : view.offset(ts.skipTrivia(text, node.end))
    checkFirstError(file, code, at, 'syntaxError')
    const clean = parse(name, escaped ? text.slice(0, node.getStart(file)) + word : text.slice(0, node.end))
    const [plain] = clean.statements
    assert.deepEqual(tree, { ...projectFull(clean, layouts, plain), span: view.span(node) }, text)
    if (escaped) assert.deepEqual(trace, [['normal', scannerOracle(file, view)(pos, 'normal')]], text)
    else compareTrace(clean, trace, plain)
    seen.add('probe.' + code)
  } else {
    assert.deepEqual(projectFull(file, layouts, node), tree, text)
    compareTrace(file, trace, node)
  }
  assert.ok(trace.every(([goal]) => goal === 'normal'), text)
  const end = view.offset(node.end)
  const expected = [[rule + (word === 'debugger' ? '.debugger' : '.jump'), pos, end]]
  if (node.label) {
    expected.push(['label_identifier.name', view.offset(node.label.pos), view.offset(node.label.end)])
    seen.add('label')
  }
  if (text[node.end - 1] === ';') {
    const semicolon = node.getChildren(file).at(-1)
    assert.equal(semicolon.kind, k.SemicolonToken, text)
    expected.push(['terminator.explicit', view.offset(semicolon.pos), end])
    seen.add('explicit')
  } else if (code !== 1005) {
    const next = text[ts.skipTrivia(text, node.end)]
    const reason = next === undefined ? 'eof' : next === '}' ? 'close_brace' : 'line_break'
    expected.push(['terminator.automatic', end, end], ['automatic_semicolon.' + reason, end, end])
    seen.add(reason)
  }
  assert.deepEqual(marks, expected, text)
}
for (const [key, seen] of jumpCoverage) {
  assert.deepEqual(seen, new Set(['miss', 'explicit', 'line_break', 'close_brace', 'eof', 1005, 1010, 1260,
    'probe.1260', 'probe.1005', ...(key.startsWith('debugger.') ? [] : ['label', 1003]),
    ...(key.endsWith('.d.ts') ? [] : functions.keys())]), key)
}

const exportNamespaceCoverage = new Map(['ts', 'tsx', 'd.ts'].map(ext => [ext, new Set()]))
for (const { name, text, probe, pos, code, error, start, tree, trace, marks } of exportNamespaces) {
  const file = parse(name, text)
  const view = sourceView(file)
  const seen = exportNamespaceCoverage.get(name.slice(name.indexOf('.') + 1))
  const rule = 'namespace_export_declaration'
  const context = probe ? (file.isDeclarationFile ? 'ambientProbe' : 'typeProbe') : undefined
  if (error) {
    checkFirstError(file, code, start, error)
    rustRule(file, rule, pos, { error, offset: start }, [], context)
    seen.add((probe ? 'probe.' : 'error.') + code)
    continue
  }
  const [outer] = file.statements
  const node = ts.isModuleDeclaration(outer) ? outer.body.statements[0] : outer
  assert.equal(view.offset(node.pos), pos, text)
  rustRule(file, rule, pos, tree, trace, context)
  if (tree === null) {
    assert.ok(ts.isImportDeclaration(node) || ts.isExportDeclaration(node), text)
    assert.deepEqual([code, file.parseDiagnostics, trace, marks], [0, [], [], []], text)
    seen.add(ts.isImportDeclaration(node) ? 'miss.export' : 'miss.as')
    continue
  }
  assert.ok(ts.isNamespaceExportDeclaration(node) && ts.isIdentifier(node.name), text)
  const children = node.getChildren(file)
  assert.deepEqual(children.slice(0, 3).map(t => t.kind), [k.ExportKeyword, k.AsKeyword, k.NamespaceKeyword], text)
  if (code) {
    assert.ok(probe, text)
    const escaped = children.slice(0, 3).find(t => view.raw(t).includes('\\u'))
    const at = escaped ? view.span(escaped)[0] : view.offset(ts.skipTrivia(text, node.end))
    checkFirstError(file, code, at, 'syntaxError')
    const plain = escaped
      ? text.slice(0, escaped.getStart(file)) + ts.tokenToString(escaped.kind).padEnd(escaped.getWidth(file)) +
        text.slice(escaped.end)
      : text.slice(0, node.end)
    const clean = parse(name, plain)
    assert.deepEqual(projectFull(clean, layouts, clean.statements[0]), tree, text)
    const scan = scannerOracle(file, view)
    assert.deepEqual(trace, children.map(t => ['normal', scan(view.offset(t.pos), 'normal')]), text)
    seen.add(escaped ? ts.tokenToString(escaped.kind) : 'missingStop')
  } else {
    assert.deepEqual(projectFull(file, layouts, node), tree, text)
    compareTrace(file, trace, node)
    seen.add(probe ? 'probe.hit' : 'hit')
  }
  assert.ok(trace.every(([goal]) => goal === 'normal'), text)
  const end = view.offset(node.end)
  const expected = [[rule + '.namespace', pos, end],
    ['identifier_reference.name', view.offset(node.name.pos), view.offset(node.name.end)]]
  if (children.at(-1).kind === k.SemicolonToken) {
    assert.equal(children.at(-1).pos, node.name.end, text)
    expected.push(['terminator.explicit', view.offset(node.name.end), end])
    seen.add('explicit')
  } else if (code !== 1005) {
    const next = text[ts.skipTrivia(text, node.end)]
    const reason = next === undefined ? 'eof' : next === '}' ? 'close_brace' : 'line_break'
    expected.push(['terminator.automatic', end, end], ['automatic_semicolon.' + reason, end, end])
    seen.add(reason)
  }
  assert.deepEqual(marks, expected, text)
}
for (const [ext, seen] of exportNamespaceCoverage) {
  const errors = [1003, 1005, 1010, 1359, 18016]
  assert.deepEqual(seen, new Set(['hit', 'probe.hit', 'miss.export', 'miss.as', 'export', 'as', 'namespace',
    'missingStop', 'explicit', 'line_break', 'close_brace', 'eof', 'error.1260',
    ...errors.flatMap(code => ['error.' + code, 'probe.' + code])]), ext)
}

const jsxMemberCoverage = new Set()
for (const { name, text, rule, pos, code, error, start, tree, trace, marks } of jsxMembers) {
  const file = parse(name, text)
  const plain = parse(name.slice(0, -1), text)
  rustRule(plain, rule, pos, null, [])
  if (code) {
    checkFirstError(file, code, start, error)
    rustRule(file, rule, pos, { error, offset: start }, [])
    jsxMemberCoverage.add(rule + '.' + code)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  const view = sourceView(file)
  const expr = file.statements[0].declarationList.declarations[0].initializer
  const root = ts.isBinaryExpression(expr) ? expr.left : expr
  const closing = rule === 'jsx_closing_element'
  const member = rule === 'jsx_member_name'
  rustRule(file, rule, pos, tree, trace)
  if (tree === null) {
    let next
    if (closing) {
      assert.ok(ts.isJsxElement(root), text)
      next = root.children[0]
      assert.ok(ts.isJsxSelfClosingElement(next) || ts.isJsxText(next) || ts.isJsxExpression(next), text)
    } else if (member) {
      assert.ok(ts.isJsxSelfClosingElement(root), text)
      next = root.tagName
      assert.ok(ts.isIdentifier(next) || ts.isJsxNamespacedName(next) || next.kind === k.ThisKeyword, text)
    } else {
      assert.ok(ts.isJsxFragment(root), text)
      next = root.openingFragment.getChildren(file).at(-1)
      assert.equal(next.kind, k.GreaterThanToken, text)
    }
    assert.equal(view.offset(next.pos), pos, text)
    assert.deepEqual([trace, marks], [[], []], text)
    jsxMemberCoverage.add(rule + '.miss')
    continue
  }
  const node = closing ? root.closingElement : root.tagName
  assert.equal(view.offset(node.pos), pos, text)
  if (closing) {
    assert.ok(ts.isJsxElement(root) && ts.isJsxClosingElement(node), text)
    assert.equal(expr.operatorToken.kind, k.EqualsEqualsEqualsToken, text)
    assert.equal(node.end, expr.operatorToken.pos, text)
  } else {
    assert.ok(ts.isJsxSelfClosingElement(root), text)
    if (member) assert.ok(ts.isPropertyAccessExpression(node), text)
  }
  assert.deepEqual(projectFull(file, layouts, node), tree, text)
  compareTrace(file, trace, node)
  assert.deepEqual(trace.map(([goal]) => goal), typeGoals(file, node), text)
  const expected = []
  jsxMarks(file, root, (id, from, to) => {
    if (view.offset(from) < pos || to > node.end || id === 'jsx_attributes.list') return
    if (member && id === 'jsx_tag_name.member') return
    expected.push([id, view.offset(from), view.offset(to)])
  }, assert.fail, assert.fail)
  assert.deepEqual(marks, expected, text)
  assert.ok(expected[0][0].startsWith(rule + '.'), text)
  jsxMemberCoverage.add(expected[0][0])
  if (closing) jsxMemberCoverage.add('close.' + expected[1][0])
  if (member && ts.isPropertyAccessExpression(node.expression)) jsxMemberCoverage.add('chain')
}
assert.deepEqual(jsxMemberCoverage, new Set([
  'jsx_member_name.dot', 'chain', 'jsx_closing_element.tag',
  ...['identifier', 'this', 'member', 'namespace'].flatMap(label =>
    ['jsx_tag_name.' + label, 'close.jsx_tag_name.' + label]),
  ...['jsx_member_name', 'jsx_tag_name', 'jsx_closing_element'].flatMap(rule =>
    [rule + '.miss', rule + '.1003', rule + '.17021']),
  'jsx_member_name.1010', 'jsx_tag_name.1010', 'jsx_closing_element.1005',
  'jsx_closing_element.1381', 'jsx_closing_element.1382',
]))

const entityCoverage = new Map(['ts', 'tsx', 'd.ts'].map(ext => [ext, new Set()]))
const entityMark = /^(entity_name|identifier_or_keyword|property_identifier|qualified_name|property_access)\./
for (const { name, text, probe, pos, code, error, start, tree, stop, trace, marks } of entities) {
  const file = parse(name, text)
  const view = sourceView(file)
  const seen = entityCoverage.get(name.slice(name.indexOf('.') + 1))
  const scope = probe ? (file.isDeclarationFile ? 'ambientProbe' : 'typeProbe') : undefined
  if (code) {
    checkFirstError(file, code, start, error)
    rustRule(file, 'entity_name', pos, { error, offset: start }, [], scope)
    seen.add(code)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  const { type } = file.statements[0]
  const query = ts.isTypeQueryNode(type)
  const owner = query ? type.exprName : type.typeName
  if (tree === null) {
    assert.ok(!query && !ts.isTypeReferenceNode(type), text)
    assert.equal(view.offset(type.pos), pos, text)
    assert.deepEqual([trace, marks], [[], []], text)
    rustRule(file, 'entity_name', pos, null, [], scope)
    seen.add(probe ? 'probe.miss' : 'miss')
    continue
  }
  assert.ok(query || ts.isTypeReferenceNode(type), text)
  assert.equal(view.offset(owner.pos), pos, text)
  assert.deepEqual(projectFull(file, layouts, owner), tree, text)
  const dot = type.getChildren(file).find(n => n.kind === k.DotToken)
  const end = view.offset(owner.end)
  assert.equal(tree.span[1], end, text)
  compareTrace(file, dot ? trace.slice(0, -1) : trace, owner)
  if (dot) {
    assert.equal(dot.pos, owner.end, text)
    assert.ok(type.typeArguments && text[ts.skipTrivia(text, dot.end)] === '<', text)
    assert.equal(stop, view.offset(dot.end), text)
    assert.ok(stop > end, text)
    compareTrace(file, trace.slice(-1), dot)
    seen.add(probe ? 'probe.typeDot' : 'typeDot')
  } else {
    assert.equal(stop, end, text)
    seen.add(probe ? 'probe.name' : 'name')
    if (type.typeArguments) seen.add('plainArgs')
  }
  let head = owner
  let parts = 0
  while (ts.isQualifiedName(head)) {
    assert.ok(ts.isIdentifier(head.right), text)
    head = head.left
    parts++
  }
  assert.ok(ts.isIdentifier(head), text)
  if (parts >= 64) seen.add('long')
  if (query && head.text === 'if') seen.add('reserved')
  if (head.text.startsWith('#')) seen.add('hash')
  const count = 1 + 2 * parts + (dot ? 1 : 0)
  assert.deepEqual(trace.map(([goal]) => goal), Array(count).fill('normal'), text)
  const expected = typeMarks(file, view, type).filter(([id, from, to]) =>
    from >= pos && to <= stop && entityMark.test(id))
  assert.deepEqual(marks, expected, text)
  rustRule(file, 'entity_name', pos, [tree, stop], trace, scope)
}
for (const [ext, seen] of entityCoverage) {
  assert.deepEqual(seen, new Set(['name', 'miss', 'plainArgs', 'typeDot', 'long', 'reserved', 'hash',
    'probe.name', 'probe.miss', 'probe.typeDot', 1003, 1010]), ext)
}

const specifierCoverage = new Map()
for (const rule of ['import_specifier', 'export_specifier']) {
  for (const ext of ['ts', 'tsx', 'd.ts']) specifierCoverage.set(rule + '.' + ext, new Set())
}
for (const { name, text, rule, label, pos, code, error, start, tree, trace, marks } of specifiers) {
  const file = parse(name, text)
  const view = sourceView(file)
  const seen = specifierCoverage.get(rule + name.slice(name.indexOf('.')))
  const importing = rule === 'import_specifier'
  const scope = importing ? undefined : file.isDeclarationFile ? 'ambientExport' : 'exportBody'
  if (code) {
    checkFirstError(file, code, start, error)
    rustRule(file, rule, pos, { error, offset: start }, [], scope)
    seen.add(code)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  const [stmt] = file.statements
  assert.ok(importing ? ts.isImportDeclaration(stmt) : ts.isExportDeclaration(stmt), text)
  const group = importing ? stmt.importClause.namedBindings : stmt.exportClause
  assert.ok(importing ? ts.isNamedImports(group) : ts.isNamedExports(group), text)
  const { elements } = group
  assert.equal(elements[0].name.text, 'π', text)
  rustRule(file, rule, pos, tree, trace, scope)
  if (label === 'miss') {
    const close = group.getChildren(file).at(-1)
    assert.deepEqual([elements.length, elements.hasTrailingComma, close.kind, view.offset(close.pos)],
      [1, true, k.CloseBraceToken, pos], text)
    assert.deepEqual([tree, trace, marks], [null, [], []], text)
    seen.add(label)
    continue
  }
  const node = elements[1]
  assert.equal(elements.length, 2, text)
  assert.ok(importing ? ts.isImportSpecifier(node) : ts.isExportSpecifier(node), text)
  assert.equal(Boolean(node.flags & ts.NodeFlags.AwaitContext), !importing, text)
  assert.equal(view.offset(node.pos), pos, text)
  assert.equal(node.isTypeOnly, label === 'type' || label === 'type_alias', text)
  assert.equal(Boolean(node.propertyName), label === 'alias' || label === 'type_alias', text)
  if (importing) assert.ok(ts.isIdentifier(node.name), text)
  assert.deepEqual(projectFull(file, layouts, node), tree, text)
  compareTrace(file, trace, node)
  const count = 1 + Number(node.isTypeOnly) + (node.propertyName ? 2 : 0)
  assert.deepEqual(trace.map(([goal]) => goal), Array(count).fill('normal'), text)
  const end = view.offset(node.end)
  const expected = typeMarks(file, view, stmt).filter(([, from, to]) => from >= pos && to <= end)
  assert.deepEqual(expected[0], [rule + '.' + label, pos, end], text)
  assert.deepEqual(marks, expected, text)
  seen.add(label)
  if (expected.some(([id]) => id === 'module_export_name.string')) seen.add('string')
  if (expected.some(([id]) => id === 'identifier_or_keyword.hash')) seen.add('hash')
  if (view.raw(node).includes('\\u')) seen.add('escaped')
}
for (const [key, seen] of specifierCoverage) {
  assert.deepEqual(seen, new Set(['value', 'alias', 'type', 'type_alias', 'miss', 'string', 'hash', 'escaped',
    1002, 1003, 1010, 1260]), key)
}

const namedListCoverage = new Map()
for (const rule of ['named_imports', 'named_exports']) {
  for (const ext of ['ts', 'tsx', 'd.ts']) namedListCoverage.set(rule + '.' + ext, new Set())
}
for (const { name, text, rule, pos, code, error, start, tree, trace, marks } of namedLists) {
  const file = parse(name, text)
  const view = sourceView(file)
  const seen = namedListCoverage.get(rule + name.slice(name.indexOf('.')))
  const importing = rule === 'named_imports'
  const scope = importing ? undefined : file.isDeclarationFile ? 'ambientExport' : 'exportBody'
  if (code) {
    const first = checkFirstError(file, code, start, error)
    rustRule(file, rule, pos, { error, offset: start }, [], scope)
    seen.add(code)
    if (code === 1005 && text.startsWith('from', first.start)) seen.add('from')
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  const [stmt] = file.statements
  assert.ok(importing ? ts.isImportDeclaration(stmt) : ts.isExportDeclaration(stmt), text)
  const group = importing ? stmt.importClause.namedBindings : stmt.exportClause
  assert.equal(view.offset(group.pos), pos, text)
  rustRule(file, rule, pos, tree, trace, scope)
  if (ts.isNamespaceImport(group) || ts.isNamespaceExport(group)) {
    assert.deepEqual([tree, trace, marks], [null, [], []], text)
    seen.add('miss')
    continue
  }
  assert.ok(importing ? ts.isNamedImports(group) : ts.isNamedExports(group), text)
  const { elements } = group
  const left = group.getFirstToken(file)
  const right = group.getLastToken(file)
  assert.deepEqual([left.kind, right.kind], [k.OpenBraceToken, k.CloseBraceToken], text)
  assert.deepEqual([elements.pos, elements.end], [left.end, right.pos], text)
  assert.equal(Boolean(group.flags & ts.NodeFlags.AwaitContext), !importing, text)
  assert.deepEqual(projectFull(file, layouts, group), tree, text)
  compareTrace(file, trace, group)
  const commas = Math.max(0, elements.length - 1) + Number(elements.hasTrailingComma)
  const count = elements.reduce((n, e) => n + 1 + Number(e.isTypeOnly) + (e.propertyName ? 2 : 0), 2 + commas)
  assert.deepEqual(trace.map(([goal]) => goal), Array(count).fill('normal'), text)
  const end = view.offset(group.end)
  const inside = typeMarks(file, view, stmt).filter(([, from, to]) => from >= pos && to <= end)
  const index = inside.findIndex(([id]) => id === rule + '.braces')
  assert.deepEqual(inside[index], [rule + '.braces', pos, end], text)
  assert.deepEqual(marks, inside.slice(index), text)
  if (!elements.length) seen.add('empty')
  if (elements.hasTrailingComma) seen.add('trailing')
  if (elements.length === 32) seen.add('long')
  for (const item of elements) {
    seen.add(item.isTypeOnly ? item.propertyName ? 'type_alias' : 'type' : item.propertyName ? 'alias' : 'value')
  }
}
for (const [key, seen] of namedListCoverage) {
  assert.deepEqual(seen, new Set(['empty', 'trailing', 'long', 'miss', 'from', 'value', 'alias', 'type', 'type_alias',
    1002, 1003, 1005, 1010, 1260]), key)
}

const clauseCoverage = new Map(['ts', 'tsx', 'd.ts'].map(ext => [ext, new Set()]))
for (const { name, text, rule, pos, code, error, start, tree, trace, marks } of clauses) {
  const seen = clauseCoverage.get(name.slice(name.indexOf('.') + 1))
  const exporting = rule === 'export_clause'
  const original = parse(name, text)
  const scope = exporting ? original.isDeclarationFile ? 'ambientExport' : 'exportBody' : undefined
  if (code) {
    checkFirstError(original, code, start, error)
    rustRule(original, rule, pos, { error, offset: start }, [], scope)
    seen.add(rule + '.error')
    seen.add(code)
    continue
  }
  assert.deepEqual(original.parseDiagnostics, [], text)
  rustRule(original, rule, pos, tree, trace, scope)
  let file = original
  const [statement] = file.statements
  if (ts.isImportEqualsDeclaration(statement)) {
    assert.equal(rule, 'import_clause', text)
    file = parse(name, text.slice(0, statement.name.end) + " from 'm';")
    assert.deepEqual(file.parseDiagnostics, [], text)
    const { importClause } = file.statements[0]
    assert.equal(importClause.isTypeOnly, statement.isTypeOnly, text)
    assert.deepEqual(projectFull(file, layouts, importClause.name), projectFull(original, layouts, statement.name), text)
    seen.add('equals.' + statement.name.text)
  }
  const view = sourceView(file)
  const [stmt] = file.statements
  assert.ok(exporting ? ts.isExportDeclaration(stmt) : ts.isImportDeclaration(stmt), text)
  const node = exporting ? stmt.exportClause
    : rule === 'import_clause' ? stmt.importClause : stmt.importClause.namedBindings
  if (!node) {
    if (exporting) {
      const star = stmt.getChildren(file).find(t => t.kind === k.AsteriskToken)
      assert.equal(view.offset(star.pos), pos, text)
    } else if (rule === 'named_bindings') {
      assert.equal(view.offset(stmt.importClause.name.pos), pos, text)
    } else {
      assert.ok(ts.isStringLiteral(stmt.moduleSpecifier), text)
      assert.equal(view.offset(stmt.getFirstToken(file).end), pos, text)
      if (view.offset(stmt.moduleSpecifier.pos) !== pos) seen.add('deferredSideEffect')
    }
    assert.deepEqual([tree, trace, marks], [null, [], []], text)
    seen.add(rule + '.miss')
    continue
  }
  assert.equal(view.offset(node.pos), pos, text)
  assert.equal(Boolean(node.flags & ts.NodeFlags.AwaitContext), exporting, text)
  assert.deepEqual(projectFull(file, layouts, node), tree, text)
  compareTrace(file, trace, node)
  assert.ok(trace.every(([goal]) => goal === 'normal'), text)
  let label
  if (rule === 'import_clause') {
    label = node.phaseModifier === undefined ? 'ordinary' : ts.tokenToString(node.phaseModifier)
    assert.equal(node.isTypeOnly, label === 'type', text)
    if (node.name && node.namedBindings) seen.add('combined')
    if (node.name?.text === 'from') seen.add(label + '.from')
    if (view.raw(node).includes('\\u')) seen.add('escaped.' + label)
  } else {
    label = ts.isNamespaceImport(node) || ts.isNamespaceExport(node) ? 'namespace' : 'named'
  }
  const id = rule + '.' + label
  const end = view.offset(node.end)
  const inside = typeMarks(file, view, stmt).filter(([, from, to]) => from >= pos && to <= end)
  const index = inside.findIndex(([key]) => key === id)
  assert.deepEqual(inside[index], [id, pos, end], text)
  assert.deepEqual(marks, inside.slice(index), text)
  seen.add(id)
}
for (const [ext, seen] of clauseCoverage) {
  assert.deepEqual(seen, new Set(['import_clause.ordinary', 'import_clause.type', 'import_clause.defer',
    'named_bindings.namespace', 'named_bindings.named', 'export_clause.namespace', 'export_clause.named',
    'import_clause.miss', 'named_bindings.miss', 'export_clause.miss', 'deferredSideEffect', 'combined',
    'ordinary.from', 'type.from', 'defer.from', 'escaped.type', 'escaped.defer',
    'equals.type', 'equals.from', 'equals.defer', 'import_clause.error', 'named_bindings.error', 'export_clause.error',
    1003, 1005, 1010, 1260, 1359]), ext)
}

const modifierListCoverage = new Map(['ts', 'tsx', 'd.ts'].map(ext => [ext, new Set()]))
for (const { name, text, scope, pos, code, error, start, tree, trace, marks } of modifierLists) {
  const file = parse(name, text)
  const view = sourceView(file)
  const seen = modifierListCoverage.get(name.slice(name.indexOf('.') + 1))
  if (error) {
    checkFirstError(file, code, start, error)
    rustRule(file, 'modifier_list', pos, { error, offset: start }, [], scope)
    seen.add(code)
    continue
  }
  rustRule(file, 'modifier_list', pos, tree, trace, scope)
  const first = ts.getTokenAtPosition(file, ts.skipTrivia(text, view.utf16(pos)))
  assert.equal(view.offset(first.pos), pos, text)
  const owner = first.parent
  const mods = owner.modifiers
  if (!mods?.includes(first)) {
    assert.deepEqual([code, file.parseDiagnostics, tree, trace, marks], [0, [], null, [], []], text)
    seen.add('miss.' + scope)
    continue
  }
  const begin = mods.indexOf(first)
  let end = begin
  while (end < mods.length && ts.isModifierKind(mods[end].kind)) end++
  const group = mods.slice(begin, end)
  assert.ok(group.length > 0, text)
  const span = [pos, view.offset(group.at(-1).end)]
  if (begin === 0 && end === mods.length) {
    assert.deepEqual([view.offset(mods.pos), view.offset(mods.end)], span, text)
  } else {
    assert.ok(ts.isDecorator(mods[begin ? begin - 1 : end]), text)
    seen.add('decorator')
  }
  assert.equal(mods.hasTrailingComma, false, text)
  assert.ok(group.filter(m => m.kind === k.StaticKeyword).length <= 1, text)
  if (group.some(m => m.kind === k.StaticKeyword) && owner.name?.text === 'static') seen.add('secondStatic')
  if (ts.isClassStaticBlockDeclaration(owner)) seen.add('staticBlock')
  if (group.length === modifierKinds.length) {
    assert.deepEqual(new Set(group.map(m => m.kind)), new Set(modifierKinds), text)
    seen.add('all')
  }
  const expected = [['modifier_list.keywords', ...span]]
  const scan = scannerOracle(file, view)
  let plain = file
  let projected = group
  if (code) {
    assert.equal(scope, file.isDeclarationFile ? 'ambientProbe' : 'typeProbe', text)
    assert.equal(code, 1260, text)
    const escaped = group.find(m => view.raw(m).includes('\\'))
    assert.deepEqual(file.parseDiagnostics.map(d => [d.code, view.diagnostic(d)]), [[code, view.span(escaped)]], text)
    plain = parse(name, text.replace(view.raw(escaped), ts.tokenToString(escaped.kind)))
    projected = plain.statements[0].parameters[0].modifiers
    assert.deepEqual(projected.map(m => m.kind), group.map(m => m.kind), text)
    seen.add('probe')
  }
  assert.deepEqual(plain.parseDiagnostics, [], text)
  const values = group.map((m, i) => {
    assert.equal(m.pos, i ? group[i - 1].end : view.utf16(pos), text)
    expected.push(['modifier.' + ts.tokenToString(m.kind), view.offset(m.pos), view.offset(m.end)])
    const node = projectFull(plain, layouts, projected[i])
    return code ? { ...node, span: view.span(m) } : node
  })
  assert.deepEqual(tree, { span, values, trailingComma: false }, text)
  assert.deepEqual(trace, group.map(m => ['normal', scan(view.offset(m.pos), 'normal')]), text)
  assert.deepEqual(marks, expected, text)
  if (!code) seen.add('hit.' + scope)
}
for (const [ext, seen] of modifierListCoverage) {
  const ordinary = ext === 'd.ts' ? 'ambient' : 'root'
  const extra = ext === 'd.ts' ? [] : ['hit.permitConst', 'miss.permitConst', 'hit.stopStatic',
    'miss.stopStatic', 'hit.asyncGeneratorOuterAwait', 'secondStatic', 'staticBlock', 'all']
  assert.deepEqual(seen, new Set(['hit.' + ordinary, 'miss.' + ordinary, 1010, 1260,
    'probe', 'decorator', ...extra]), ext)
}

function driverGenericHead(file, pos, flags) {
  const scan = ts.createScanner(file.languageVersion, true, file.languageVariant, file.text, undefined, pos)
  if (scan.scan() !== k.LessThanToken) return false
  const name = kind => (kind === k.Identifier || (kind > k.LastReservedWord && kind <= k.LastKeyword)) &&
    !(kind === k.YieldKeyword && (flags & YieldContext)) && !(kind === k.AwaitKeyword && (flags & AwaitContext))
  const first = scan.scan()
  if (first !== k.ConstKeyword && !name(first)) return false
  if (file.scriptKind !== ts.ScriptKind.TSX) return true
  if (first === k.ConstKeyword) {
    const identifier = scan.scan()
    if (identifier !== k.Identifier && (identifier < k.FirstKeyword || identifier > k.LastKeyword)) return false
  }
  const next = scan.scan()
  return next === k.CommaToken || next === k.EqualsToken ||
    (next === k.ExtendsKeyword && ![k.EqualsToken, k.GreaterThanToken, k.SlashToken].includes(scan.scan()))
}

function driverAssignmentFailure(file, node, depth = 64) {
  if (depth < 2) return { error: 'exhausted' }
  if (ts.isYieldExpression(node)) {
    return node.expression ? driverAssignmentFailure(file, node.expression, depth - 2) : null
  }
  if (ts.isArrowFunction(node)) {
    for (const p of node.typeParameters ?? []) {
      if (p.expression) {
        const failure = unaryFailure(file, p.expression)
        if (failure) return failure
      }
    }
    for (const p of node.parameters) {
      if (p.initializer) {
        const failure = driverAssignmentFailure(file, p.initializer, depth - 6)
        if (failure) return failure
      }
    }
    if (ts.isBlock(node.body)) return null
    return driverAssignmentFailure(file, node.body, depth - 3)
  }
  if (ts.isConditionalExpression(node)) {
    return unaryFailure(file, node.condition) ?? driverAssignmentFailure(file, node.whenTrue, depth - 2) ??
      driverAssignmentFailure(file, node.whenFalse, depth - 2)
  }
  if (ts.isBinaryExpression(node) && ts.isAssignmentOperator(node.operatorToken.kind)) {
    return unaryFailure(file, node.left) ?? driverAssignmentFailure(file, node.right, depth - 1)
  }
  return unaryFailure(file, node) ?? null
}

function driverStatus(failure, marks) {
  return failure?.pending ?? failure?.error ?? (marks.some(([id]) => id === 'primary_expression.group') ? 'group' : 'hit')
}

function driverYield(file, node, rule, depth = 64) {
  const direct = rule === 'yield_expression'
  if (direct && !ts.isYieldExpression(node)) return [null, []]
  const failure = driverAssignmentFailure(file, node, depth + Number(direct))
  if (failure) return [failure, []]
  const view = sourceView(file)
  const marks = parameterExpression(view, node, true)
  return [projectFull(file, layouts, node), direct ? marks.slice(1) : marks]
}

const driverYieldCoverage = new Map()
for (const { name, text, context, pos, rule, tree, trace, marks } of driverYields) {
  const { file, node } = returnOperand(name, text, context)
  assert.equal(pos, sourceView(file).offset(node.pos), text)
  assert.deepEqual([tree, marks], driverYield(file, node, rule), text)
  rustRule(file, rule, pos, tree, trace, context)
  const key = [name.split('.').at(-1), context, rule].join('/')
  if (!driverYieldCoverage.has(key)) driverYieldCoverage.set(key, new Set())
  const seen = driverYieldCoverage.get(key)
  if (rule === 'assignment_expression' && ts.isBinaryExpression(node) &&
      ts.isAssignmentOperator(node.operatorToken.kind)) {
    assert.ok(tree?.kind, text)
    seen.add('assign.' + ts.tokenToString(node.operatorToken.kind))
    const rhs = node.right
    if (ts.isBinaryExpression(rhs) && ts.isAssignmentOperator(rhs.operatorToken.kind)) seen.add('rhs.assignment')
    if (ts.isConditionalExpression(rhs)) seen.add('rhs.conditional')
    if (ts.isArrowFunction(rhs) && rhs.parameters.some(p => p.type)) seen.add('rhs.typed')
    if (ts.isArrowFunction(rhs) && ts.isArrowFunction(rhs.body)) seen.add('rhs.nestedArrow')
    if (ts.isArrowFunction(rhs) && marks.some(([id]) => id === 'class_declaration.class')) {
      seen.add('rhs.class_declaration.class')
    }
    if (ts.isArrowFunction(rhs) && marks.some(([id]) => id === 'parenthesized_head.parameters')) {
      seen.add(rhs.typeParameters ? 'rhs.generic' : 'rhs.parenthesized')
    }
  }
  if (tree?.kind) {
    if (ts.isYieldExpression(node)) seen.add(yieldLabel(node))
    else if (ts.isArrowFunction(node)) {
      seen.add(marks[1][0].split('.')[1])
      if (node.parameters.some(p => p.type)) seen.add('typed')
      if (marks.some(([id]) => id === 'class_declaration.class')) seen.add('class_declaration.class')
    }
    else if (ts.isParenthesizedExpression(node)) seen.add('group')
    else seen.add('fallback')
    if (marks.some(([id]) => id === 'optional_suffix.property')) seen.add('optional_suffix')
    compareTrace(file, trace, node)
    assert.deepEqual(trace.map(([goal]) => goal), typeGoals(file, node), text)
  } else {
    assert.deepEqual(trace, [], text)
    seen.add(tree?.error ?? 'miss')
  }
}
for (const ext of ['ts', 'tsx']) {
  for (const context of ['ordinary', 'generator']) {
    for (const rule of ['yield_expression', 'assignment_expression']) {
      const expected = new Set(['value'])
      if (rule === 'yield_expression') expected.add('miss')
      else {
        for (const label of ['fallback', 'group', 'simple', 'async_simple', 'parenthesized', 'async_parenthesized',
          'generic', 'async_generic', 'typed', 'optional_suffix', 'class_declaration.class']) {
          expected.add(label)
        }
      }
      if (context === 'generator') {
        for (const label of ['bare', 'delegate', 'exhausted']) expected.add(label)
      }
      if (rule === 'assignment_expression') {
        for (const op of assignmentOps) expected.add('assign.' + op)
        for (const label of ['assignment', 'conditional', 'nestedArrow', 'class_declaration.class', 'parenthesized',
          'typed', 'generic']) expected.add('rhs.' + label)
      }
      const key = [ext, context, rule].join('/')
      assert.deepEqual(driverYieldCoverage.get(key), expected, key)
    }
  }
}

function driverExpressionFailure(file, node, depth = 64) {
  if (ts.isBinaryExpression(node) && node.operatorToken.kind === k.CommaToken) {
    const failure = driverExpressionFailure(file, node.left, depth)
    if (failure) return failure
    node = node.right
  }
  return driverAssignmentFailure(file, node, depth - 1)
}

const lowerLevels = ['multiplicative', 'additive', 'shift']
const upperLevels = ['relational', 'equality', 'bitwise_and', 'bitwise_xor', 'bitwise_or', 'logical_and', 'logical_or']
const driverExpressionCoverage = new Map()
for (const { name, text, context, pos, full, driver, levels } of driverExpressions) {
  const key = [name.split('.').at(-1), context].join('/')
  if (!driverExpressionCoverage.has(key)) driverExpressionCoverage.set(key, new Set())
  const seen = driverExpressionCoverage.get(key)
  if (text.endsWith('/*')) {
    const file = parse(name, text)
    checkFirstError(file, 1010, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    assert.deepEqual(driver, full, text)
    rustRule(file, 'expression', pos, driver.tree, driver.trace, context)
    seen.add(text.endsWith(', /*') ? 'comma.lexical' : 'lexical')
    continue
  }
  const { file, node } = returnOperand(name, text, context)
  const view = sourceView(file)
  assert.equal(pos, view.offset(node.pos), text)
  assert.deepEqual(full.tree, projectFull(file, layouts, node), text)
  assert.deepEqual(full.marks, parameterExpression(view, node, 'expression'), text)
  compareTrace(file, full.trace, node)
  assert.ok(full.trace.every(([goal]) => goal === 'normal'), text)
  const failure = driverExpressionFailure(file, node)
  const result = driverStatus(failure, full.marks)
  seen.add(result)
  if (!failure && text.includes(' << ')) seen.add('shift')
  if (ts.isBinaryExpression(node) && node.operatorToken.kind === k.CommaToken && ts.isYieldExpression(node.left)) {
    seen.add('comma.' + result)
  }
  if (driver.tree?.kind && full.marks.some(([id]) => id === 'yield_expression.delegate')) seen.add('delegate')
  assert.deepEqual(driver, failure ? { tree: failure, trace: [], marks: [] } : full, text)
  rustRule(file, 'expression', pos, driver.tree, driver.trace, context)
  if (levels.length) {
    assert.deepEqual(levels.map(([rule]) => rule), upperLevels, text)
    for (const [rule, reply] of levels) {
      const marks = parameterExpression(view, node, rule)
      assert.deepEqual(reply, { tree: full.tree, trace: full.trace, marks }, text)
      rustRule(file, rule, pos, reply.tree, reply.trace, context)
    }
    seen.add('levels')
  }
}
for (const ext of ['ts', 'tsx']) {
  for (const [context, flags] of functions) {
    const expected = new Set(['hit', 'shift', 'group', 'lexical', 'levels'])
    if (flags & YieldContext) {
      for (const label of ['delegate', 'exhausted', 'comma.hit', 'comma.group',
        'comma.exhausted', 'comma.lexical']) expected.add(label)
    }
    const key = [ext, context].join('/')
    assert.deepEqual(driverExpressionCoverage.get(key), expected, key)
  }
}

const driverTemplateRules = new Map([
  ['template_expression', 'template_span'],
  ['tagged_template', 'tagged_template_span'],
  ['template_literal_type', 'template_type_span'],
])

function compareDriverResult(file, row, rule, context, failure) {
  const expected = failure ? { tree: failure, trace: [], marks: [] } : row.full
  assert.deepEqual(row.driver, expected, file.text)
  rustRule(file, rule, row.pos, row.driver.tree, row.driver.trace, context)
}

function templateValue(file, row, node, marks, goals) {
  const { tree, trace } = row.full
  assert.equal(row.pos, sourceView(file).offset(node.pos), file.text)
  assert.deepEqual(tree, projectFull(file, layouts, node), file.text)
  assert.deepEqual(row.full.marks, marks, file.text)
  compareTrace(file, trace, node)
  assert.deepEqual(trace.map(([goal]) => goal), goals, file.text)
}

for (const row of driverContainerCursors) {
  const { name, text, rule, pos, stop } = row
  const file = parse(name, text)
  const fixed = parse(name, text.replace(/ \.(?=[yb]\b)/g, '  '))
  assert.deepEqual(fixed.parseDiagnostics, [], text)
  const statement = fixed.statements[0]
  function target() {
    switch (rule) {
      case 'array_element':
      case 'spread_element': return statement.expression.elements[0]
      case 'argument': return statement.expression.arguments[0]
      case 'property': return statement.expression.expression.properties[0]
      case 'binding_element':
      case 'binding_property': return statement.declarationList.declarations[0].name.elements[0]
      case 'parameter': return statement.parameters[0]
      case 'jsdoc_function_type':
      case 'type_reference': return statement.type
      case 'attribute_entry': return statement.type.attributes.elements[0]
      case 'array_literal': return statement.expression
      case 'array_binding_pattern':
      case 'object_binding_pattern': return statement.declarationList.declarations[0].name
      default: assert.fail(rule)
    }
  }
  const root = target()
  const view = sourceView(file)
  assert.equal(view.offset(root.getStart(fixed)), pos, text)
  assert.equal(view.offset(root.end), stop, text)
  compareRecoveredCursor(row, file, view, fixed, root, stop)
}

for (const row of driverExpressionCursors) {
  const { name, text, rule } = row
  const file = parse(name, text)
  const view = sourceView(file)
  const stop = view.offset(text.indexOf(';'))
  const fixed = parse(name, text.replaceAll(' .', '  '))
  assert.deepEqual(fixed.parseDiagnostics, [], text)
  const statement = fixed.statements[0]
  const root = rule === 'template_literal_type' ? statement.type : statement.expression
  compareRecoveredCursor(row, file, view, fixed, root, stop)
}

function compareRecoveredCursor(row, file, view, fixed, root, stop) {
  const { text, pos, rule, full } = row
  const tree = projectFull(fixed, layouts, root)
  const missing = new Map()
  for (const match of text.matchAll(/ \.[yb]/g)) {
    const start = view.offset(match.index)
    const end = view.offset(match.index + match[0].length)
    missing.set(end, start)
    assert.ok(full.marks.some(([label, p, q]) =>
      label === 'primary_type.reference' && p === start && q === end), text)
  }
  let recovered = 0
  function restore(value) {
    if (!value || typeof value !== 'object') return
    if (value.kind && Array.isArray(value.span) && missing.has(value.span[1])) {
      const start = missing.get(value.span[1])
      if (value.kind === 'TypeReference') {
        value.span = [start, start]
        const id = Object.fromEntries(value.fields).typeName
        id.span = [start, start]
        id.fields = [['escapedText', ['', '']]]
        recovered++
        return
      }
      if (!['Parameter', 'JSDocFunctionType'].includes(value.kind)) value.span[1] = start
    }
    for (const child of Object.values(value)) restore(child)
    if (value.kind === 'TemplateLiteralTypeSpan') {
      value.span[0] = Object.fromEntries(value.fields).type.span[0]
    }
  }
  restore(tree)
  assert.equal(recovered, missing.size, text)
  assert.deepEqual(full.tree, tree.span[1] === stop ? tree : [tree, stop], text)
  const scan = scannerOracle(file, view)
  let cursor = pos
  for (const [goal, token] of full.trace) {
    assert.equal(token, scan(cursor, goal), text)
    const end = Number(token.split('\t')[2])
    assert.ok(cursor < end && end <= stop, text)
    cursor = end
  }
  assert.equal(cursor, stop, text)
  compareDriverResult(file, row, rule, 'typeProbe')
}

const driverTemplateCoverage = new Map()
for (const row of driverTemplates) {
  const { name, text, context, rule, pos, code, full, spans } = row
  const key = [name.split('.').at(-1), context, rule].join('/')
  if (!driverTemplateCoverage.has(key)) driverTemplateCoverage.set(key, new Set())
  const seen = driverTemplateCoverage.get(key)
  const spanRule = driverTemplateRules.get(rule)
  const typed = rule === 'template_literal_type'
  const tagged = rule === 'tagged_template'
  if (code) {
    const file = parse(name, text)
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks, spans], [[], [], []], text)
    compareDriverResult(file, row, rule, context)
    seen.add(code)
    continue
  }
  const { file, node: expr } = typed ? { file: parse(name, text) } : returnOperand(name, text, context)
  assert.deepEqual(file.parseDiagnostics, [], text)
  const view = sourceView(file)
  const node = typed ? file.statements[0].type : tagged ? expr.template : expr
  const matches = typed ? ts.isTemplateLiteralTypeNode(node)
    : node && (ts.isNoSubstitutionTemplateLiteral(node) || ts.isTemplateExpression(node))
  if (!matches) {
    assert.equal(pos, view.offset((tagged ? expr.operatorToken : node).pos), text)
    assert.deepEqual(full, { tree: null, trace: [], marks: [] }, text)
    assert.deepEqual(spans, [], text)
    compareDriverResult(file, row, rule, context)
    seen.add('miss')
    continue
  }
  const children = node.templateSpans ?? []
  assert.equal(spans.length, children.length, text)
  const variant = children.length ? 'substituted' : 'literal'
  const marks = [[rule + '.' + variant, pos, view.offset(node.end)]]
  const goals = [tagged ? 'normal' : 'templateStart']
  if (children.length > 1) seen.add('multi')
  if (!children.length) seen.add('literal')
  if ((node.head ?? node).templateFlags & ts.TokenFlags.ContainsInvalidEscape) seen.add('invalidStart')
  let failure
  for (const [i, span] of children.entries()) {
    const child = typed ? span.type : span.expression
    const part = spans[i]
    const last = i === children.length - 1
    assert.equal(span.literal.kind, last ? k.TemplateTail : k.TemplateMiddle, text)
    const end = view.offset(child.end)
    const inner = typed ? typeMarks(file, view, child) : parameterExpression(view, child, 'expression')
    const labels = [[spanRule + (typed ? '.type' : '.expression'), part.pos, end], ...inner,
      [spanRule + (last ? '.tail' : '.middle'), end, view.offset(span.end)]]
    const scope = [...typeGoals(file, child), tagged ? 'taggedTemplateContinuation' : 'templateContinuation']
    templateValue(file, part, span, labels, scope)
    if (typed && ts.isTypeReferenceNode(child)) seen.add('reference')
    const direct = typed ? null : driverExpressionFailure(file, child, 63)
    compareDriverResult(file, part, spanRule, context, direct)
    const issue = typed ? direct : driverExpressionFailure(file, child, 62)
    if (!failure && (issue || ts.isParenthesizedExpression(child))) {
      failure = issue
      seen.add((i ? 'later.' : '') + driverStatus(issue, inner))
    }
    marks.push(...labels)
    goals.push(...scope)
  }
  templateValue(file, row, node, marks, goals)
  compareDriverResult(file, row, rule, context, failure)
  if (!failure && children.length) {
    seen.add('substituted')
    if (marks.some(([id]) => id === 'expression.comma')) seen.add('comma')
    if (marks.some(([id]) => id === 'yield_expression.delegate')) seen.add('delegate')
    if (children.some(s => s.literal.templateFlags & ts.TokenFlags.ContainsInvalidEscape)) seen.add('invalidEnd')
  }
}
for (const ext of ['ts', 'tsx']) {
  for (const [context, flags] of functions) {
    for (const rule of driverTemplateRules.keys()) {
      const expected = new Set(['miss', 'multi', 1010, 1160])
      if (rule === 'template_literal_type') {
        if (context !== 'ordinary') continue
        for (const label of ['reference', 'substituted', 1110, 1488]) expected.add(label)
      } else {
        const tagged = rule === 'tagged_template'
        for (const label of ['literal', 'substituted', 'group', 'later.group',
          1109, tagged ? 'invalidStart' : 1488]) expected.add(label)
        if (flags & YieldContext) {
          for (const label of ['comma', 'delegate', 'later.exhausted', 1005]) expected.add(label)
          if (tagged) expected.add('invalidEnd')
        }
      }
      const key = [ext, context, rule].join('/')
      assert.deepEqual(driverTemplateCoverage.get(key), expected, key)
    }
  }
}

function predicateMarks(file, node, rule) {
  const marks = typeMarks(file, sourceView(file), node, undefined, true)
  const start = marks.findIndex(([id]) => id.startsWith(rule + '.'))
  assert.ok(start >= 0, file.text)
  return marks.slice(start)
}

function probePredicate(file, { name, text, pos, rule, target }) {
  const view = sourceView(file)
  const scan = scannerOracle(file, view)
  const privateName = target === 'private'
  const stop = view.offset(privateName ? text.indexOf(';') : text.indexOf(' /*π*/ >>='))
  const fixed = parse(name, privateName ? text.replace('#x', '_x') : text.slice(0, view.utf16(stop)) + ' T;')
  assert.deepEqual(fixed.parseDiagnostics, [], text)
  const node = fixed.statements[0].type.type
  const tree = projectFull(fixed, layouts, node)
  const fields = Object.fromEntries(tree.fields)
  const marks = predicateMarks(fixed, node, rule).filter(([, start]) => start < stop)
  if (privateName) {
    fields.parameterName.kind = 'PrivateIdentifier'
    fields.parameterName.fields = [['escapedText', ['#x', '#x']]]
    assert.equal(marks[1][0], 'identifier_reference.name', text)
    marks[1][0] = 'private_name.hash'
  } else {
    assert.equal(scan(stop, 'typeDelimiter').split('\t')[0], 'greater', text)
    tree.span[1] = stop
    fields.type.span = [stop, stop]
    const id = Object.fromEntries(fields.type.fields).typeName
    id.span = [stop, stop]
    id.fields = [['escapedText', ['', '']]]
    for (const mark of marks) if (mark[2] > stop) mark[2] = stop
  }
  const trace = []
  for (let cursor = pos; cursor < stop;) {
    const token = scan(cursor, 'normal')
    const next = Number(token.split('\t')[2])
    assert.ok(next > cursor && next <= stop, text)
    trace.push(['normal', token])
    cursor = next
  }
  return { tree, trace, marks }
}

function importFragment(file, row) {
  const { rule, pos, full, text } = row
  const view = sourceView(file)
  const root = file.statements[0].type
  assert.ok(ts.isImportTypeNode(root), text)
  let node = root
  if (rule === 'attribute_entry') node = root.attributes.elements[0]
  if (rule === 'import_attributes' || rule === 'import_type_attributes') node = root.attributes
  const options = rule === 'import_type_attributes'
  const stop = options ? view.offset(root.getChildren(file).find(n => n.kind === k.CloseParenToken).pos)
    : view.offset(node.end)
  const tree = projectFull(file, layouts, node)
  assert.deepEqual(full.tree, options ? [tree, stop] : tree, text)
  const all = typeMarks(file, view, root, undefined, false, row.context === 'typeProbe')
  const first = all.findIndex(([id, start]) => id.startsWith(rule + '.') && start === pos)
  assert.ok(first >= 0, text)
  assert.deepEqual(full.marks, all.slice(first).filter(([, start, end]) => start >= pos && end <= stop), text)
  if (!options && rule !== 'import_attributes') {
    compareTrace(file, full.trace, node)
    assert.deepEqual(full.trace.map(([goal]) => goal), typeGoals(file, node), text)
    return
  }
  const scan = scannerOracle(file, view)
  let cursor = view.offset(root.pos)
  const trace = []
  for (const goal of typeGoals(file, root)) {
    const token = scan(cursor, goal)
    const end = Number(token.split('\t')[2])
    assert.ok(end > cursor, text)
    if (cursor >= pos && end <= stop) trace.push([goal, token])
    cursor = end
  }
  assert.equal(cursor, view.offset(root.end), text)
  assert.deepEqual(full.trace, trace, text)
}

for (const row of driverImportTypes) {
  const { name, text, context, rule, pos, code, target, shallow, full } = row
  const file = parse(name, text)
  const early = target === 'earlyMiss' || target === 'early'
  assert.deepEqual(shallow, early ? full : { tree: { error: 'exhausted' }, trace: [], marks: [] }, text)
  rustRule(file, rule + '_shallow', pos, shallow.tree, shallow.trace, context)
  compareDriverResult(file, row, rule, context)
  if (code) {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.marks, full.trace], [[], []], text)
  } else if (target === 'miss' || target === 'earlyMiss') {
    assert.deepEqual(file.parseDiagnostics, [], text)
    assert.deepEqual(full, { tree: null, trace: [], marks: [] }, text)
  } else if (target === 'missing') {
    const fixed = parse(name, text + '}});')
    assert.deepEqual(fixed.parseDiagnostics, [], text)
    const view = sourceView(file)
    const scan = scannerOracle(file, view)
    const stop = view.offset(text.length)
    const tree = projectFull(fixed, layouts, fixed.statements[0].type.attributes)
    tree.span[1] = stop
    const trace = []
    let cursor = pos
    while (cursor < stop) {
      const token = scan(cursor, 'normal')
      const end = Number(token.split('\t')[2])
      assert.ok(end > cursor && end <= stop, text)
      trace.push(['normal', token])
      cursor = end
    }
    const attrs = view.offset(text.indexOf('{') + 1)
    const marks = [['import_type_attributes.options', pos, stop], ['import_attributes.with_colon', attrs, stop]]
    assert.deepEqual(full, { tree: [tree, stop], marks, trace }, text)
  } else if (target === 'block') {
    assert.deepEqual(file.parseDiagnostics, [], text)
    const entry = file.statements[0].type.attributes.elements[0]
    assert.deepEqual(full.tree, projectFull(file, layouts, entry), text)
    compareTrace(file, full.trace, entry)
    assert.ok(full.marks.some(([id]) => id === 'concise_body.block'), text)
  } else {
    assert.deepEqual(file.parseDiagnostics, [], text)
    importFragment(file, row)
  }
}

for (const row of driverTypePredicates) {
  const { name, text, input, rule, pos, context, full, shallow, target } = row
  const file = parse(name, text)
  const immediate = target === 'look' || (target === 'escape' && rule === 'asserts_predicate')
  const exhausted = { tree: { error: 'exhausted' }, trace: [], marks: [] }
  assert.deepEqual(shallow, immediate ? full : exhausted, text)
  rustRule(file, rule + '_shallow', pos, shallow.tree, shallow.trace, context)
  compareDriverResult(file, row, rule, context)
  if (target === 'miss' || target === 'look') {
    assert.deepEqual(full, { tree: null, trace: [], marks: [] }, text)
  } else if (target === 'lex') {
    const offset = sourceView(file).offset(text.length)
    assert.deepEqual(full, { tree: { error: scannerDiagnostics[1010], offset }, trace: [], marks: [] }, text)
    assert.ok(file.parseDiagnostics.some(d => d.code === 1010), text)
  } else if (['escape', 'reject', 'reserved'].includes(target)) {
    const start = target === 'escape' ? (input.startsWith('this') ? 5 : 0) : 'asserts '.length
    const index = text.indexOf(input) + start
    const offset = sourceView(file).offset(index)
    assert.deepEqual(full, { tree: { error: 'syntaxError', offset }, trace: [], marks: [] }, text)
    const code = { escape: 1260, reject: 18016, reserved: 1359 }[target]
    checkFirstError(file, code, offset, full.tree.error)
  } else if (target === 'private' || target === 'hole') {
    assert.equal(context, 'typeProbe', text)
    assert.deepEqual(full, probePredicate(file, row), text)
  } else {
    assert.deepEqual(file.parseDiagnostics, [], text)
    const node = file.statements[0].type.type
    templateValue(file, row, node, predicateMarks(file, node, rule), typeGoals(file, node))
  }
}

function signatureReply(file, { context, pos, rule, full }) {
  const view = sourceView(file)
  const scan = scannerOracle(file, view)
  const empty = tree => ({ tree, trace: [], marks: [] })
  function read(p, goal = 'normal') {
    const row = scan(p, goal)
    const [kind, start, end] = row.split('\t')
    return { kind, row, end: Number(end), error: kind === 'error' && { error: start, offset: Number(end) } }
  }
  if (rule === 'type_or_predicate') return full
  const first = read(pos)
  if (first.error) return empty(first.error)
  if (rule === 'signature_return' && first.kind === 'arrow') return full
  const self = rule === 'this_parameter'
  if (self && first.kind !== 'kwThis') return empty(null)
  const colon = self ? read(first.end) : first
  if (colon.error) return empty(colon.error)
  if (colon.kind !== 'colon') {
    if (!self) return empty(null)
    const node = file.statements[0].parameters[0]
    return { tree: projectFull(file, layouts, node), trace: [['normal', first.row]],
      marks: [['this_parameter.this', pos, first.end]] }
  }
  if (rule === 'signature_return' || rule === 'return_annotation' || context !== 'typeProbe') return full
  const boundary = read(colon.end, 'typeDelimiter')
  if (boundary.error) return empty(boundary.error)
  if (!['greater', 'comma', 'rightParen', 'rightBracket', 'colon', 'equal', 'arrow'].includes(boundary.kind)) {
    return full
  }
  const end = colon.end
  const fixed = parse(file.fileName, file.text.slice(0, view.utf16(end)) + ' T);')
  const parameter = projectFull(fixed, layouts, fixed.statements[0].parameters[0])
  const type = parameter.fields.find(([key]) => key === 'type')[1]
  const identifier = type.fields.find(([key]) => key === 'typeName')[1]
  identifier.span = [end, end]
  identifier.fields = [['escapedText', ['', '']]]
  type.span = [end, end]
  parameter.span[1] = end
  const marks = [['annotation.colon', self ? first.end : pos, end]]
  const trace = [['normal', colon.row]]
  if (self) {
    marks.unshift(['this_parameter.this', pos, end])
    trace.unshift(['normal', first.row])
  }
  return { tree: self ? parameter : type, trace, marks }
}

const signatureCoverage = new Map()
for (const row of driverSignatures) {
  const { name, text, input, pos, rule, context, full, driver, shallow } = row
  const file = parse(name, text)
  const expected = signatureReply(file, row)
  assert.deepEqual(driver, expected, text)
  const scan = scannerOracle(file, sourceView(file))
  const [first, , end] = scan(pos, 'normal').split('\t')
  const readsType = first === 'colon' || (rule === 'signature_return' && first === 'arrow')
  const boundary = context === 'typeProbe' && first === 'colon' &&
    ['greater', 'comma', 'rightParen', 'rightBracket', 'colon', 'equal', 'arrow', 'error']
      .includes(scan(Number(end), 'typeDelimiter').split('\t')[0])
  const exhausted = rule === 'type_or_predicate' || (rule === 'this_parameter' && first === 'kwThis') ||
    (readsType && !boundary)
  assert.deepEqual(shallow, exhausted ? { tree: { error: 'exhausted' }, trace: [], marks: [] } : expected, text)
  rustRule(file, rule, pos, driver.tree, driver.trace, context)
  rustRule(file, rule + '_shallow', pos, shallow.tree, shallow.trace, context)
  const key = [name.split('.').at(-1), rule].join('/')
  if (!signatureCoverage.has(key)) signatureCoverage.set(key, new Set())
  const { tree } = driver
  signatureCoverage.get(key).add(tree?.kind ?? tree?.error ?? 'miss')
  assert.deepEqual(full, driver, text)
  if (input.endsWith('/*')) {
    const view = sourceView(file)
    const offset = view.offset(text.length)
    const error = scannerDiagnostics[1010]
    assert.deepEqual(full, { tree: { error, offset }, trace: [], marks: [] }, text)
    if (rule === 'return_annotation' && input === ': /*') {
      const colon = view.offset(text.indexOf(':'))
      assert.deepEqual(file.parseDiagnostics.map(d => [d.code, ...view.diagnostic(d)]),
        [[1005, colon, colon + 1], [1010, offset, offset]], text)
    } else checkFirstError(file, 1010, offset, error)
    continue
  }
  if (input.endsWith(': );')) {
    checkFirstError(file, 1110, sourceView(file).offset(text.indexOf(')')), 'syntaxError')
    continue
  }
  if (!input.endsWith(';') || (context === 'asyncGenerator' && /^(await|yield) is/.test(input))) continue
  assert.deepEqual(file.parseDiagnostics, [], text)
  if (tree === null) continue
  const outer = file.statements[0]
  const owner = context === 'asyncGenerator' ? outer.body.statements[0] : outer
  let node = owner.type
  if (rule === 'this_parameter') node = owner.parameters[0]
  if (rule === 'annotation') node = owner.parameters[0].type
  if (rule === 'return_annotation') node = owner.declarationList.declarations[0].initializer.type
  if (ts.isTypeAliasDeclaration(owner)) node = owner.type.type
  assert.deepEqual(full.tree, projectFull(file, layouts, node), text)
  const delimited = rule !== 'this_parameter' && rule !== 'type_or_predicate'
  compareTrace(file, full.trace.slice(Number(delimited)), node)
  if (delimited) assert.deepEqual(full.trace[0], ['normal', scannerOracle(file, sourceView(file))(pos, 'normal')], text)
}
for (const ext of ['ts', 'tsx']) {
  for (const rule of ['this_parameter', 'annotation', 'return_annotation', 'signature_return', 'type_or_predicate']) {
    const key = [ext, rule].join('/')
    const seen = signatureCoverage.get(key)
    const expected = [scannerDiagnostics[1010], rule === 'this_parameter' ? 'Parameter' : 'TypeReference']
    if (rule !== 'type_or_predicate') expected.push('miss')
    if (rule === 'this_parameter' || rule === 'annotation') expected.push('syntaxError')
    else expected.push('TypePredicate')
    for (const label of expected) assert.ok(seen?.has(label), key + ' ' + label)
  }
}

const driverChoiceCoverage = new Map()
for (const { name, text, context, pos, rule, tree, trace, marks } of driverChoices) {
  const file = parse(name, text)
  const key = [name.split('.').at(-1), context, rule].join('/')
  if (!driverChoiceCoverage.has(key)) driverChoiceCoverage.set(key, new Set())
  const seen = driverChoiceCoverage.get(key)
  rustRule(file, rule, pos, tree, trace, context)
  if (text.endsWith('/*')) {
    checkFirstError(file, 1010, tree.offset, tree.error)
    assert.deepEqual([trace, marks], [[], []], text)
    seen.add(1010)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  const [fn] = file.statements
  assert.ok(ts.isFunctionDeclaration(fn) && fn.body, text)
  const [stmt] = fn.body.statements
  const binding = rule === 'binding_name'
  const node = binding && ts.isVariableStatement(stmt) ? stmt.declarationList.declarations[0].name : stmt
  const view = sourceView(file)
  assert.equal(pos, view.offset(node.pos), text)
  seen.add(node.kind)
  if (binding ? ts.isIdentifier(node) : ts.isEmptyStatement(node)) {
    assert.equal(node.flags & (YieldContext | AwaitContext), functions.get(context), text)
    assert.deepEqual(tree, projectFull(file, layouts, node), text)
    const labels = binding ? ['binding_name.identifier', 'binding_identifier.name']
      : ['statement.empty', 'empty_statement.semicolon']
    assert.deepEqual(marks, labels.map(id => [id, pos, view.offset(node.end)]), text)
    compareTrace(file, trace, node)
    assert.deepEqual(trace.map(([goal]) => goal), ['normal'], text)
  } else {
    const expected = binding && ts.isExpressionStatement(node) ? null : { error: 'exhausted' }
    assert.deepEqual([tree, trace, marks], [expected, [], []], text)
  }
}
for (const ext of ['ts', 'tsx']) {
  for (const context of functions.keys()) {
    const key = [ext, context].join('/')
    assert.deepEqual(driverChoiceCoverage.get(key + '/binding_name'), new Set([1010, k.Identifier,
      k.ArrayBindingPattern, k.ObjectBindingPattern, k.ExpressionStatement]), key)
    assert.deepEqual(driverChoiceCoverage.get(key + '/statement'), new Set([1010, k.EmptyStatement,
      k.Block, k.VariableStatement, k.TypeAliasDeclaration, k.IfStatement, k.LabeledStatement,
      k.BreakStatement, k.ContinueStatement, k.ReturnStatement, k.ThrowStatement, k.WithStatement,
      k.DebuggerStatement, k.WhileStatement, k.SwitchStatement, k.TryStatement, k.ExpressionStatement]), key)
  }
}

const keyLabels = new Map([
  [k.Identifier, ['property_name.name', 'property_identifier.name']],
  [k.PrivateIdentifier, ['property_name.private', 'private_name.hash']],
  [k.NumericLiteral, ['property_name.number']], [k.BigIntLiteral, ['property_name.bigint']],
  [k.StringLiteral, ['property_name.string']],
])
const keyMiss = { tree: null, trace: [], marks: [] }
const keyCoverage = new Map()
for (const { name, text, pos, full, property, computed } of driverKeys) {
  const file = parse(name, text)
  const ext = name.slice(name.indexOf('.') + 1)
  if (!keyCoverage.has(ext)) keyCoverage.set(ext, new Set())
  const seen = keyCoverage.get(ext)
  rustRule(file, 'property_name', pos, property.tree, property.trace)
  rustRule(file, 'computed_name', pos, computed.tree, computed.trace)
  const { tree, trace, marks } = full
  if (text.endsWith('/*')) {
    checkFirstError(file, 1010, tree.offset, tree.error)
    assert.deepEqual([trace, marks], [[], []], text)
    const opened = text.endsWith('[ /*')
    assert.deepEqual(property, full, text)
    assert.deepEqual(computed, property, text)
    seen.add(opened ? 'computed.lexical' : 'lexical')
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  const [member] = file.statements[0].members
  const view = sourceView(file)
  assert.equal(pos, view.offset(member.pos), text)
  if (member.kind === k.SemicolonClassElement) {
    for (const result of [full, property, computed]) assert.deepEqual(result, keyMiss, text)
    seen.add('miss')
    continue
  }
  assert.ok(ts.isPropertyDeclaration(member), text)
  const node = member.name
  const range = [pos, view.offset(node.end)]
  assert.equal(pos, view.offset(node.pos), text)
  if (ts.isComputedPropertyName(node)) {
    assert.deepEqual(tree, projectFull(file, layouts, node), text)
    compareTrace(file, trace, node)
    assert.deepEqual(marks, [['property_name.computed', ...range], ['computed_name.brackets', ...range],
      ...parameterExpression(view, node.expression, 'expression')], text)
    const indirect = driverExpressionFailure(file, node.expression, 62)
    const direct = driverExpressionFailure(file, node.expression, 63)
    assert.deepEqual(property, indirect ? { tree: indirect, trace: [], marks: [] } : full, text)
    assert.deepEqual(computed, direct ? { tree: direct, trace: [], marks: [] }
      : { tree, trace, marks: marks.slice(1) }, text)
    seen.add('computed.' + driverStatus(direct, marks))
  } else {
    compareLeaf(file, node, tree, trace)
    assert.deepEqual(marks, keyLabels.get(node.kind).map(id => [id, ...range]), text)
    assert.deepEqual(property, full, text)
    assert.deepEqual(computed, keyMiss, text)
  }
  seen.add(node.kind)
}
for (const ext of ['ts', 'tsx', 'd.ts']) {
  assert.deepEqual(keyCoverage.get(ext), new Set([...keyLabels.keys(), k.ComputedPropertyName,
    'miss', 'lexical', 'computed.lexical', 'computed.hit', 'computed.group']), ext)
}

const driverElementCoverage = new Map()
for (const { name, text, context, pos, tree, trace, marks } of driverElements) {
  const file = parse(name, text)
  const key = [name.split('.').at(-1), context].join('/')
  if (!driverElementCoverage.has(key)) driverElementCoverage.set(key, new Set())
  const seen = driverElementCoverage.get(key)
  rustRule(file, 'binding_element', pos, tree, trace, context)
  if (text.endsWith('/*')) {
    checkFirstError(file, 1010, tree.offset, tree.error)
    assert.deepEqual([trace, marks], [[], []], text)
    seen.add(1010)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  const view = sourceView(file)
  const [fn] = file.statements
  const [decl] = fn.body.statements[0].declarationList.declarations
  assert.ok(ts.isArrayBindingPattern(decl.name), text)
  const [node] = decl.name.elements
  assert.equal(pos, view.offset(node.pos), text)
  assert.equal(node.flags & (YieldContext | AwaitContext), functions.get(context), text)
  assert.ok(trace.every(([goal]) => goal === 'normal'), text)
  if (ts.isOmittedExpression(node)) {
    const comma = ts.getTokenAtPosition(file, ts.skipTrivia(text, node.pos))
    assert.deepEqual([node.end, comma.kind, comma.pos], [node.pos, k.CommaToken, node.pos], text)
    const stop = view.offset(comma.end)
    assert.deepEqual(tree, [projectFull(file, layouts, node), stop], text)
    assert.deepEqual(marks, [['binding_element.elision', pos, stop]], text)
    compareTrace(file, trace, comma)
    seen.add('elision')
    continue
  }
  assert.ok(ts.isBindingElement(node) && !node.propertyName, text)
  const prefix = node.dotDotDotToken ? 'rest.' : ''
  const expected = bindingMarks(file, view, node, ts.isObjectBindingPattern(node.name))
  if (node.initializer) {
    const [value, childMarks] = driverYield(file, node.initializer, 'assignment_expression', 62)
    if (!value.kind) {
      assert.deepEqual([tree, trace, marks], [value, [], []], text)
      seen.add(prefix + value.error)
      continue
    }
    expected.push(...childMarks)
    if (childMarks.some(([id]) => id === 'class_declaration.class')) seen.add(prefix + 'class_declaration.class')
    const label = ts.isYieldExpression(node.initializer) ? yieldLabel(node.initializer)
      : ts.isArrowFunction(node.initializer) ? 'arrow'
        : ts.isParenthesizedExpression(node.initializer) ? 'group' : 'initializer'
    seen.add(prefix + label)
  } else seen.add(prefix + (ts.isIdentifier(node.name) ? 'name' : projectKind(node.name.kind)))
  assert.deepEqual(tree, projectFull(file, layouts, node), text)
  assert.deepEqual(marks, expected, text)
  compareTrace(file, trace, node)
}
for (const ext of ['ts', 'tsx']) {
  for (const [context, flags] of functions) {
    const key = [ext, context].join('/')
    const expected = new Set([1010, 'elision', 'class_declaration.class'])
    for (const prefix of ['', 'rest.']) {
      for (const label of ['name', 'ArrayBindingPattern', 'ObjectBindingPattern', 'initializer',
        'arrow', 'group']) {
        expected.add(prefix + label)
      }
    }
    if (flags & YieldContext) {
      for (const label of ['bare', 'rest.bare', 'value', 'delegate', 'exhausted']) expected.add(label)
    }
    assert.deepEqual(driverElementCoverage.get(key), expected, key)
  }
}

function arrayEntry(file, view, node, rule) {
  const start = view.offset(node.pos)
  if (ts.isOmittedExpression(node)) {
    const comma = ts.getTokenAtPosition(file, ts.skipTrivia(file.text, node.pos))
    assert.deepEqual([comma.kind, comma.pos, node.end], [k.CommaToken, node.pos, node.pos], file.text)
    const stop = view.offset(comma.end)
    return { tree: [projectFull(file, layouts, node), stop], leaf: comma,
      marks: [['array_element.elision', start, stop]], label: 'elision' }
  }
  const spread = ts.isSpreadElement(node)
  const value = spread ? node.expression : node
  const label = spread ? 'spread' : 'assignment'
  const ids = rule === 'spread_element' ? [] : [rule + '.' + label]
  if (spread) ids.push('spread_element.dots')
  const marks = ids.map(id => [id, start, view.offset(node.end)])
  marks.push(...parameterExpression(view, value, true))
  const failure = driverAssignmentFailure(file, value)
  return { tree: projectFull(file, layouts, node), leaf: node, marks, failure,
    label: label + '.' + driverStatus(failure, marks) }
}

const driverEntryCoverage = new Map()
for (const row of driverEntries) {
  const { name, text, context, pos, rule, code, full } = row
  const key = [name.split('.').at(-1), context, rule].join('/')
  if (!driverEntryCoverage.has(key)) driverEntryCoverage.set(key, new Set())
  const seen = driverEntryCoverage.get(key)
  if (code) {
    const file = parse(name, text)
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    compareDriverResult(file, row, rule, context, null)
    seen.add(code)
    continue
  }
  const { file, node: owner } = returnOperand(name, text, context)
  const view = sourceView(file)
  const [node] = ts.isCallExpression(owner) ? owner.arguments : owner.elements
  assert.equal(pos, view.offset(node.pos), text)
  if ((rule === 'spread_element' && !ts.isSpreadElement(node)) ||
      (rule === 'argument' && ts.isOmittedExpression(node))) {
    assert.deepEqual(full, { tree: null, trace: [], marks: [] }, text)
    compareDriverResult(file, row, rule, context, null)
    seen.add('miss')
    continue
  }
  const entry = arrayEntry(file, view, node, rule)
  assert.deepEqual([full.tree, full.marks], [entry.tree, entry.marks], text)
  compareTrace(file, full.trace, entry.leaf)
  assert.ok(full.trace.every(([goal]) => goal === 'normal'), text)
  compareDriverResult(file, row, rule, context, entry.failure)
  seen.add(entry.label)
}

const driverLiteralCoverage = new Map()
for (const row of driverLiterals) {
  const { name, text, context, pos, code, full, items } = row
  const key = [name.split('.').at(-1), context].join('/')
  if (!driverLiteralCoverage.has(key)) driverLiteralCoverage.set(key, new Set())
  const seen = driverLiteralCoverage.get(key)
  if (code) {
    const file = parse(name, text)
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    compareDriverResult(file, row, 'array_literal', context)
    if (items) {
      assert.deepEqual(items.full, full, text)
      compareDriverResult(file, items, 'array_elements', context)
    }
    seen.add(code)
    continue
  }
  const { file, node } = returnOperand(name, text, context)
  const view = sourceView(file)
  assert.equal(pos, view.offset(node.pos), text)
  if (!ts.isArrayLiteralExpression(node)) {
    assert.equal(items, null, text)
    assert.deepEqual(full, { tree: null, trace: [], marks: [] }, text)
    compareDriverResult(file, row, 'array_literal', context)
    seen.add('miss')
    continue
  }
  const tree = projectFull(file, layouts, node)
  assert.deepEqual(full.tree, tree, text)
  compareTrace(file, full.trace, node)
  assert.ok(full.trace.every(([goal]) => goal === 'normal'), text)
  const list = node.elements
  assert.equal(items.pos, view.offset(list.pos), text)
  const entries = Array.from(list, n => arrayEntry(file, view, n, 'array_element'))
  const marks = [['array_elements.list', items.pos, view.offset(list.end)], ...entries.flatMap(e => e.marks)]
  assert.deepEqual(full.marks, [['array_literal.brackets', pos, view.offset(node.end)], ...marks], text)
  assert.deepEqual(items.full, { tree: tree.fields[0][1], trace: full.trace.slice(1, -1), marks }, text)
  const first = entries.find(e => e.failure)
  const failure = first?.failure
  compareDriverResult(file, items, 'array_elements', context, failure)
  compareDriverResult(file, row, 'array_literal', context, failure)
  seen.add(first ? failure.pending ?? failure.error : 'closing')
  if (!failure && list.some(ts.isParenthesizedExpression)) seen.add('group')
  if (!list.length) seen.add('empty')
  if (list.hasTrailingComma) seen.add('trailing')
  if (node.multiLine) seen.add('multiLine')
  if (list.some(ts.isOmittedExpression)) seen.add('elision')
  if (list.some(ts.isSpreadElement)) seen.add('spread')
}
for (const ext of ['ts', 'tsx']) {
  for (const [context, flags] of functions) {
    const key = [ext, context].join('/')
    for (const rule of ['array_element', 'argument', 'spread_element']) {
      const expected = new Set([1010, 1109, rule === 'array_element' ? 'elision' : 'miss'])
      for (const label of rule === 'spread_element' ? ['spread'] : ['spread', 'assignment']) {
        expected.add(label + '.group')
        expected.add(label + '.hit')
        if (flags & YieldContext) expected.add(label + '.exhausted')
      }
      assert.deepEqual(driverEntryCoverage.get(key + '/' + rule), expected, key + '/' + rule)
    }
    const expected = new Set([1010, 1109, 'miss', 'closing', 'group', 'empty',
      'trailing', 'multiLine', 'elision', 'spread'])
    if (flags & YieldContext) {
      expected.add(1005)
      expected.add('exhausted')
    }
    assert.deepEqual(driverLiteralCoverage.get(key), expected, key)
  }
}

function propertyFailure(file, node) {
  if (!node) return
  const value = ts.isSpreadAssignment(node) ? node.expression :
    ts.isPropertyAssignment(node) ? node.initializer : node.objectAssignmentInitializer
  if (value) return driverAssignmentFailure(file, value)
}

function commaFailure(file, list, call) {
  const view = sourceView(file)
  for (const n of list) {
    const failure = call ? arrayEntry(file, view, n, 'argument').failure : propertyFailure(file, n)
    if (failure) return failure
  }
}

const classElementCoverage = new Map()
for (const row of driverClassElements) {
  const { name, text, pos, full, shallow, children, outcome, code } = row
  const file = parse(name, text)
  const ext = name.slice(name.indexOf('.') + 1)
  const context = ext === 'd.ts' ? 'ambient' : 'ordinary'
  if (!classElementCoverage.has(ext)) classElementCoverage.set(ext, new Set())
  const seen = classElementCoverage.get(ext)
  compareDriverResult(file, row, 'class_element', context)
  assert.deepEqual(shallow, { tree: { error: 'exhausted' }, trace: [], marks: [] }, text)
  rustRule(file, 'class_element_shallow', pos, shallow.tree, shallow.trace, context)
  if (outcome === 'error') {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    seen.add(code)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  if (outcome === 'miss') {
    assert.deepEqual(full, { tree: null, trace: [], marks: [] }, text)
    seen.add('miss')
    continue
  }
  const [node] = file.statements[0].members
  const view = sourceView(file)
  assert.equal(pos, view.offset(node.pos), text)
  assert.deepEqual(full.tree, projectFull(file, layouts, node), text)
  const marks = typeMarks(file, view, node, undefined, 'classElement')
  assert.deepEqual(full.marks, marks, text)
  compareTrace(file, full.trace, node)
  assert.deepEqual(full.trace.map(([goal]) => goal), typeGoals(file, node), text)
  for (const [label] of marks) seen.add(label)
  for (const part of children) {
    compareDriverResult(file, part, part.rule, context)
    if (node.modifiers || marks[1]?.[0].split('.')[0] !== part.rule) continue
    assert.deepEqual(part.full, { ...full, marks: marks.slice(1) }, text)
  }
}
for (const ext of ['ts', 'tsx', 'd.ts']) {
  const seen = classElementCoverage.get(ext)
  for (const label of ['empty', 'modifiers', 'constructor', 'getter', 'setter', 'static_block',
    'index', 'method', 'accessor', 'property']) {
    assert.ok(seen.has('class_element.' + label), ext + ' ' + label)
  }
  for (const label of ['miss', 1434, 1436, 1441, 'constructor_declaration.quoted',
    'constructor_declaration.keyword', 'auto_accessor.accessor', 'definite_assignment.bang']) {
    assert.ok(seen.has(label), ext + ' ' + label)
  }
}

const commaCoverage = new Map()
for (const row of driverCommas) {
  const { name, text, context, pos, code, call, items, property, full } = row
  const rule = call ? 'arguments' : 'object_literal'
  const key = [name.split('.').at(-1), context, rule].join('/')
  if (!commaCoverage.has(key)) commaCoverage.set(key, new Set())
  const seen = commaCoverage.get(key)
  const file = parse(name, text)
  if (property) {
    const expected = code === 1010 ? full : { tree: { error: 'exhausted' }, trace: [], marks: [] }
    assert.deepEqual(property.shallow, expected, text)
    rustRule(file, 'property_shallow', property.pos, expected.tree, expected.trace, context)
  }
  if (code) {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    compareDriverResult(file, row, rule, context)
    for (const [part, label] of [[items, 'property_list'], [property, 'property']]) {
      if (!part) continue
      assert.deepEqual(part.full, full, text)
      compareDriverResult(file, part, label, context)
    }
    seen.add(code)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  const node = file.statements[0].body.statements[0].expression
  if (!(call ? ts.isCallExpression(node) : ts.isObjectLiteralExpression(node))) {
    assert.deepEqual(full, { tree: null, trace: [], marks: [] }, text)
    compareDriverResult(file, row, rule, context)
    seen.add('miss')
    continue
  }
  const view = sourceView(file)
  const list = call ? node.arguments : node.properties
  const expected = typeMarks(file, view, node, undefined, 'assignment')
  const outer = call ? 'arguments.parentheses' : 'object_literal.braces'
  const first = expected.findIndex(([id]) => id === outer)
  assert.ok(first >= 0, text)
  const marks = expected.slice(first)
  assert.deepEqual(full.marks, marks, text)
  const failure = commaFailure(file, list, call)
  compareDriverResult(file, row, rule, context, failure)
  if (call) {
    compareDelimited(file, view, node, pos, { args: full.tree, stop: view.offset(node.end), trace: full.trace })
  } else {
    assert.deepEqual([pos, items.pos, property.pos], [node.pos, list.pos, list.pos].map(view.offset), text)
    const tree = projectFull(file, layouts, node)
    assert.deepEqual(full.tree, tree, text)
    compareTrace(file, full.trace, node)
    assert.deepEqual(full.trace.map(([goal]) => goal), typeGoals(file, node), text)
    assert.deepEqual(items.full, { tree: tree.fields[0][1], trace: full.trace.slice(1, -1), marks: marks.slice(1) }, text)
    compareDriverResult(file, items, 'property_list', context, failure)
    const [entry] = list
    if (entry) {
      const stop = view.offset(entry.end)
      assert.deepEqual(property.full.tree, projectFull(file, layouts, entry), text)
      assert.deepEqual(property.full.marks, marks.slice(2).filter(([, , end]) => end <= stop), text)
      compareTrace(file, property.full.trace, entry)
      assert.deepEqual(property.full.trace.map(([goal]) => goal), typeGoals(file, entry), text)
      seen.add(property.full.marks[0][0])
    } else assert.deepEqual(property.full, { tree: null, trace: [], marks: [] }, text)
    compareDriverResult(file, property, 'property', context, propertyFailure(file, entry))
    for (const member of row.members) {
      const active = property.full.marks[1]?.[0].split('.')[0] === member.rule
      const direct = active ? { ...property.full, marks: property.full.marks.slice(1) }
        : { tree: null, trace: [], marks: [] }
      assert.deepEqual(member.full, direct, text)
      compareDriverResult(file, member, member.rule, context)
      if (active) seen.add(member.full.marks[0][0])
    }
    if (node.multiLine) seen.add('multiLine')
  }
  seen.add(driverStatus(failure, full.marks))
  if (!list.length) seen.add('empty')
  if (list.hasTrailingComma) seen.add('trailing')
}
for (const ext of ['ts', 'tsx']) {
  for (const [context, flags] of functions) {
    for (const rule of ['arguments', 'object_literal']) {
      const expected = new Set([1010, 1109, 'miss', 'empty', 'trailing', 'hit', 'group'])
      if (rule === 'object_literal') {
        for (const label of [1136, 'multiLine', 'property.spread', 'property.assignment',
          'get_accessor.getter', 'set_accessor.setter', 'method_declaration.ordinary',
          'method_declaration.async', 'method_declaration.generator', 'method_declaration.async_generator',
          'property.shorthand', 'property.default', 'property.getter', 'property.setter', 'property.method']) {
          expected.add(label)
        }
      }
      if (flags & YieldContext) {
        for (const label of [1005, 'exhausted']) expected.add(label)
      }
      const key = [ext, context, rule].join('/')
      assert.deepEqual(commaCoverage.get(key), expected, key)
    }
  }
}

const accessCoverage = new Map()
const emptyAccess = { tree: null, trace: [], marks: [] }
for (const row of driverAccess) {
  const { name, text, context, pos, code, input, full, driver, noIn, shallow } = row
  const key = [name.split('.').at(-1), context].join('/')
  if (!accessCoverage.has(key)) accessCoverage.set(key, new Set())
  const seen = accessCoverage.get(key)
  const file = parse(name, text)
  const expected = input.startsWith('[') ? { tree: { error: 'exhausted' }, trace: [], marks: [] } : full
  assert.deepEqual(shallow, expected, text)
  rustRule(file, 'element_access_shallow', pos, shallow.tree, shallow.trace, context)
  assert.deepEqual(noIn, driver, text)
  rustRule(file, 'element_access', pos, noIn.tree, noIn.trace, context + 'NoIn')
  if (code) {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    compareDriverResult(file, row, 'element_access', context)
    seen.add(code)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  const node = file.statements[0].body.statements[0].expression
  if (ts.isPropertyAccessExpression(node)) {
    assert.deepEqual(full, emptyAccess, text)
    compareDriverResult(file, row, 'element_access', context)
    seen.add('miss')
    continue
  }
  assert.ok(ts.isElementAccessExpression(node), text)
  const view = sourceView(file)
  const [, open, value, close] = node.getChildren(file)
  const stop = view.offset(node.end)
  assert.deepEqual([open.kind, close.kind, view.offset(open.pos)], [k.OpenBracketToken, k.CloseBracketToken, pos], text)
  assert.equal(value, node.argumentExpression, text)
  assert.deepEqual(full.tree, [projectFull(file, layouts, value), stop], text)
  assert.deepEqual(full.marks, [['element_access.brackets', pos, stop],
    ...parameterExpression(view, value, 'expression')], text)
  compareTrace(file, full.trace.slice(0, 1), open)
  compareTrace(file, full.trace.slice(1, -1), value)
  compareTrace(file, full.trace.slice(-1), close)
  assert.deepEqual(full.trace.map(([goal]) => goal), ['normal', ...typeGoals(file, value), 'normal'], text)
  const failure = driverExpressionFailure(file, value, 63)
  compareDriverResult(file, row, 'element_access', context, failure)
  seen.add(driverStatus(failure, full.marks))
  if (!failure && ts.isBinaryExpression(value) && value.operatorToken.kind === k.CommaToken) seen.add('comma')
}

function angleStart(scan, pos, probe) {
  const first = scan(pos, 'typeDelimiter')
  let [kind, start, stop] = first.split('\t')
  const holes = []
  if (kind === 'less' && probe) {
    for (;;) {
      const cursor = Number(stop)
      const token = scan(cursor, 'normal')
      const parts = token.split('\t')
      if (parts[0] === 'error') return { first, holes, error: { error: parts[1], offset: Number(parts[2]) } }
      if (parts[0] !== 'comma') break
      holes.push({ cursor, token })
      stop = parts[2]
    }
  }
  if (kind === 'error') return { first, holes, error: { error: start, offset: Number(stop) } }
  return { first, holes, pending: kind === 'less' }
}

const angleCoverage = new Map()
for (const row of driverAngles) {
  const { name, text, context, rule, input, pos, full, shallow } = row
  const key = [name.split('.').at(-1), context, rule].join('/')
  if (!angleCoverage.has(key)) angleCoverage.set(key, new Set())
  const seen = angleCoverage.get(key)
  const file = parse(name, text)
  const view = sourceView(file)
  const scan = scannerOracle(file, view)
  const expr = rule === 'type_arguments_in_expression'
  const probe = context === 'typeProbe'
  const exhausted = { tree: { error: 'exhausted' }, trace: [], marks: [] }
  if (rule === 'type_argument') {
    const early = ['>', ',', '/*'].includes(input)
    assert.deepEqual(shallow, early ? full : exhausted, text)
    rustRule(file, rule + '_shallow', pos, shallow.tree, shallow.trace, context)
    compareDriverResult(file, row, rule, context)
    if (input === '>') assert.deepEqual(full, emptyAccess, text)
    else if (early) {
      const code = input === ',' ? 1110 : 1010
      checkFirstError(file, code, full.tree.offset, full.tree.error)
      assert.deepEqual([full.trace, full.marks], [[], []], text)
    } else {
      assert.deepEqual(file.parseDiagnostics, [], text)
      const node = file.statements[0].type.typeArguments[0]
      const marks = [['type_argument.type', pos, view.offset(node.end)],
        ...typeMarks(file, view, node, undefined, false, probe)]
      templateValue(file, row, node, marks, typeGoals(file, node))
    }
    seen.add(input)
    continue
  }
  const { first, holes, error, pending } = angleStart(scan, pos, probe)
  const early = { tree: expr ? null : error ?? null, trace: [], marks: [] }
  assert.deepEqual(shallow, pending ? exhausted : early, text)
  rustRule(file, rule + '_shallow', pos, shallow.tree, shallow.trace, context)
  compareDriverResult(file, row, rule, context)
  if (input === '<number ;') {
    const semicolon = view.offset(text.indexOf(';'))
    checkFirstError(file, 1005, semicolon, 'syntaxError')
    if (probe) {
      const fixed = parse(name, text.replace(' ;', '>;'))
      const arg = fixed.statements[0].type.typeArguments[0]
      const start = Number(first.split('\t')[1])
      const end = view.offset(arg.end)
      assert.equal(file.statements[0].type.typeArguments[0].end, arg.end, text)
      const items = { span: [start + 1, end], values: [projectFull(fixed, layouts, arg)], trailingComma: false }
      const marks = [[rule + '.list', pos, end], ['type_argument.type', start + 1, end],
        ...typeMarks(fixed, sourceView(fixed), arg, undefined, false, true)]
      const trace = [['typeDelimiter', first], ['normal', scan(start + 1, 'normal')]]
      assert.deepEqual(full, { tree: { span: [start, end], items }, trace, marks }, text)
    } else assert.deepEqual(full, { tree: { error: 'syntaxError', offset: semicolon }, trace: [], marks: [] }, text)
    seen.add('missingClose')
    continue
  }
  if (input.endsWith('/*')) {
    const comma = text.indexOf(',')
    const failure = comma !== -1 && !probe ? { error: 'syntaxError', offset: view.offset(comma) }
      : { error: scannerDiagnostics[1010], offset: view.offset(text.length) }
    assert.deepEqual(full, { tree: expr ? null : failure, trace: [], marks: [] }, text)
    seen.add(input === '/*' ? 'opening' : pending ? 'delayed' : holes.length ? 'holeError' : 'firstError')
    continue
  }
  if (input.startsWith('<,')) {
    const offset = view.offset(text.indexOf(','))
    checkFirstError(file, 1110, offset, 'syntaxError')
    if (!probe) {
      const tree = expr ? null : { error: 'syntaxError', offset }
      assert.deepEqual(full, { tree, trace: [], marks: [] }, text)
    } else {
      const start = Number(first.split('\t')[1])
      const end = view.offset(text.indexOf('>'))
      const goal = expr ? 'normal' : 'typeDelimiter'
      const marks = [[rule + '.list', pos, end + 1]]
      if (expr) marks.push([rule + '.call', end + 1, end + 1])
      const sample = parse(name, 'type A = F<T>;')
      const values = holes.map(({ cursor }) => {
        const type = projectFull(sample, layouts, sample.statements[0].type.typeArguments[0])
        type.span = [cursor, cursor]
        const id = Object.fromEntries(type.fields).typeName
        id.span = [cursor, cursor]
        id.fields = [['escapedText', ['', '']]]
        return type
      })
      const tree = { span: [start, end + 1], items: { span: [start + 1, end], values, trailingComma: true } }
      const trace = [['typeDelimiter', first], ...holes.map(({ token }) => ['normal', token]), [goal, scan(end, goal)]]
      assert.deepEqual(full, { tree, trace, marks }, text)
    }
    seen.add('holes')
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  const root = expr ? file.statements[0].expression : file.statements[0].type
  const owner = expr && ts.isBinaryExpression(root) ? root.left : root
  if (!owner.typeArguments) {
    assert.deepEqual(full, emptyAccess, text)
    seen.add(pending ? 'veto' : 'miss')
    continue
  }
  const stop = view.offset(typeEnd(file, owner))
  const close = compareDelimited(file, view, owner, pos, { args: full.tree, stop, trace: full.trace })
  const expected = [[rule + '.list', pos, stop]]
  for (const arg of owner.typeArguments) {
    expected.push(['type_argument.type', view.offset(arg.pos), view.offset(arg.end)],
      ...typeMarks(file, view, arg, undefined, false, probe))
  }
  if (expr) {
    const follow = typeFollow(file, close, false)
    expected.push([rule + '.' + follow, stop, stop])
    seen.add(follow)
  }
  assert.deepEqual(full.marks, expected, text)
  seen.add(input.startsWith('<<') ? 'split' : 'list')
}
for (const ext of ['ts', 'tsx']) {
  for (const [context, flags] of functions) {
    const key = [ext, context].join('/')
    const expected = new Set([1010, 1011, 1109, 'miss', 'hit', 'comma', 'group'])
    if (flags & YieldContext) {
      for (const label of [1005, 'exhausted']) expected.add(label)
    }
    assert.deepEqual(accessCoverage.get(key), expected, key)
  }
  for (const context of ['ordinary', 'typeProbe']) {
    const itemKey = [ext, context, 'type_argument'].join('/')
    assert.deepEqual(angleCoverage.get(itemKey),
      new Set(['number', '(-1)', '-2', 'string | number', 'T', '>', ',', '/*']), itemKey)
    for (const rule of ['type_arguments', 'type_arguments_in_expression']) {
      const key = [ext, context, rule].join('/')
      const expected = new Set(['miss', 'list', 'split', 'holes', 'opening'])
      if (context === 'typeProbe') {
        expected.add('firstError')
        expected.add('holeError')
      } else expected.add('delayed')
      if (rule === 'type_arguments_in_expression') {
        for (const label of ['veto', 'delayed', ...followLabels]) expected.add(label)
      } else expected.add('missingClose')
      assert.deepEqual(angleCoverage.get(key), expected, key)
    }
  }
}

function memberFailure(file, node, depth = 64) {
  const { base, parts } = memberPath(node)
  const issue = primaryFailure(file, base, primaryBranch(base))
  if (issue) return issue
  for (const n of parts) {
    let failure
    if (ts.isCallExpression(n)) failure = commaFailure(file, n.arguments, true)
    if (ts.isElementAccessExpression(n)) failure = driverExpressionFailure(file, n.argumentExpression, depth - 2)
    if (ts.isTaggedTemplateExpression(n)) {
      for (const span of n.template.templateSpans ?? []) {
        failure = driverExpressionFailure(file, span.expression, depth - 3)
        if (failure) return failure
      }
    }
    if (failure) return failure
  }
}

const driverDecoratorCoverage = new Map()
for (const row of driverDecorators) {
  const { name, text, context, rule, input, pos, code, full, shallow } = row
  const key = [name.split('.').at(-1), context, rule].join('/')
  if (!driverDecoratorCoverage.has(key)) driverDecoratorCoverage.set(key, new Set())
  const seen = driverDecoratorCoverage.get(key)
  const file = parse(name, text)
  const view = sourceView(file)
  const expr = rule === 'decorator_expression'
  const list = rule === 'decorator_list'
  const early = rule === 'decorator' && !input.startsWith('@')
  const exhausted = { tree: { error: 'exhausted' }, trace: [], marks: [] }
  assert.deepEqual(shallow, early ? full : exhausted, text)
  rustRule(file, rule + '_shallow', pos, shallow.tree, shallow.trace, context)
  let failure
  if (code) {
    if (expr && code === 1109) {
      const [kind, start] = scannerOracle(file, view)(pos, 'normal').split('\t')
      checkFirstError(file, code, kind === 'eof' ? pos : Number(start), 'syntaxError')
      assert.deepEqual(full, emptyAccess, text)
      seen.add('miss')
    } else {
      checkFirstError(file, code, full.tree.offset, full.tree.error)
      assert.deepEqual([full.trace, full.marks], [[], []], text)
    }
    seen.add(code)
  } else if (!input) {
    assert.deepEqual(file.parseDiagnostics, [], text)
    assert.deepEqual(full, emptyAccess, text)
    seen.add('miss')
  } else {
    assert.deepEqual(file.parseDiagnostics, [], text)
    const outer = file.statements[0]
    const owner = outer.body?.statements[0] ?? outer.parameters[0]
    const nodes = owner.modifiers
    assert.ok(nodes.length && nodes.every(ts.isDecorator), text)
    const root = list ? owner.getChildren(file)[0] : expr ? nodes[0].expression : nodes[0]
    assert.equal(view.offset(root.pos), pos, text)
    const span = [view.offset(nodes.pos), view.offset(nodes.end)]
    const tree = list ? { span, values: nodes.map(n => projectFull(file, layouts, n)), trailingComma: false }
      : projectFull(file, layouts, root)
    assert.deepEqual(full.tree, tree, text)
    compareTrace(file, full.trace, root)
    compareExpressionShape(file, root, full.trace, full.marks)
    const marks = list ? [['decorator_list.decorators', ...span]] : []
    if (nodes.length > 1) seen.add('stacked')
    if (ts.isParameter(owner)) {
      assert.ok(ts.isArrayBindingPattern(owner.name), text)
      assert.equal(owner.name.pos, nodes.end, text)
      seen.add('binding')
    }
    for (const [i, node] of nodes.entries()) {
      const operand = node.expression
      const end = view.offset(node.end)
      if (!expr) marks.push(['decorator.at', view.offset(node.pos), end])
      marks.push(['decorator_expression.operand', view.offset(operand.pos), end])
      assert.ok(operand.flags & ts.NodeFlags.DecoratorContext, text)
      const issue = memberFailure(file, operand)
      if (issue) {
        failure ??= issue
        if (i) seen.add('later.' + issue.pending)
        continue
      }
      if (operand.typeArguments?.length) seen.add(i ? 'later.typed' : 'typed')
      marks.push(...parameterExpression(view, operand, 'lhs'))
      if (operand.questionDotToken) {
        seen.add('optional_suffix')
        if (i) seen.add('later.optional_suffix')
      }
      if (ts.isParenthesizedExpression(operand)) {
        assert.equal(operand.expression.flags & ts.NodeFlags.DecoratorContext, 0, text)
        seen.add('group')
      }
      if (ts.isCallExpression(operand) && operand.arguments.some(ts.isElementAccessExpression)) {
        assert.equal(operand.arguments[0].flags & ts.NodeFlags.DecoratorContext, 0, text)
        seen.add('argument')
      }
      if (ts.isCallExpression(operand) && operand.arguments.some(ts.isParenthesizedExpression)) seen.add('groupedArgument')
    }
    const selected = rows => failure ? rows.filter(([id]) => id.startsWith('decorator')) : rows
    assert.deepEqual(selected(full.marks), selected(marks), text)
    seen.add(failure?.pending ?? 'hit')
  }
  compareDriverResult(file, row, rule, context, failure)
}
for (const ext of ['ts', 'tsx']) {
  for (const context of functions.keys()) {
    for (const rule of ['decorator', 'decorator_expression', 'decorator_list']) {
      const expected = new Set([1010, 1109, 'miss', 'hit', 'group', 'argument',
        'groupedArgument', 'optional_suffix', 'typed'])
      if (context === 'ordinary') expected.add('binding')
      if (rule === 'decorator_list') {
        for (const label of ['stacked', 'later.optional_suffix', 'later.typed']) expected.add(label)
      }
      const key = [ext, context, rule].join('/')
      assert.deepEqual(driverDecoratorCoverage.get(key), expected, key)
    }
  }
}

function speculativeParameter(file, { pos, input }) {
  const clean = parse(file.fileName, 'function f(x);')
  const flags = projectFlags(clean.statements[0].parameters[0], sourceView(clean))
  const scan = scannerOracle(file, sourceView(file))
  const trace = []
  const marks = []
  let end = pos
  function read(kind) {
    const row = scan(end, 'normal')
    const [token, start, stop] = row.split('\t')
    assert.equal(token, kind, file.text)
    trace.push(['normal', row])
    end = Number(stop)
    return [Number(start), end]
  }
  const node = (kind, span, fields = []) => ({ kind, span, flags, fields })
  const identifier = (span = [end, end], text = '') =>
    node(text.startsWith('#') ? 'PrivateIdentifier' : 'Identifier', span, [['escapedText', [text, text]]])
  let modifiers = null, dots = null, name, question = null, type = null, init = null
  if (input === 'public this') {
    const keyword = node('PublicKeyword', read('kwPublic'))
    modifiers = { span: [pos, end], values: [keyword], trailingComma: false }
    for (const id of ['parameter.modifiers', 'modifier_list.keywords', 'modifier.public']) marks.push([id, pos, end])
    const from = end
    name = identifier(read('kwThis'), 'this')
    marks.push(['parameter.this', from, end], ['this_parameter.this', from, end])
  } else {
    dots = node('DotDotDotToken', read('ellipsis'))
    const afterDots = end
    name = input.endsWith('#p') ? identifier(read('privateIdentifier'), '#p') : identifier()
    marks.push(['parameter.binding', pos, end], ['rest_parameter.dots', pos, afterDots])
    if (end > afterDots) marks.push(['private_name.hash', afterDots, end])
    if (input.includes('?')) {
      question = node('QuestionToken', read('question'))
      marks.push(['parameter.optional', afterDots, end])
      const afterQuestion = end
      read('colon')
      type = node('TypeReference', [end, end], [['typeName', identifier()], ['typeArguments', null]])
      marks.push(['parameter.annotation', afterQuestion, end], ['annotation.colon', afterQuestion, end])
      const afterColon = end
      read('equal')
      init = identifier()
      marks.push(['parameter.default', afterColon, end], ['initializer.equal', afterColon, end])
    }
  }
  assert.ok(scan(end, 'normal').startsWith('rightParen\t'), file.text)
  const tree = node('Parameter', [Number(trace[0][1].split('\t')[1]), end],
    [['modifiers', modifiers], ['dotDotDotToken', dots], ['name', name], ['questionToken', question],
      ['type', type], ['initializer', init]])
  return { tree, trace, marks }
}

const driverParameterCoverage = new Map()
for (const row of driverParameters) {
  const { name, text, context, input, pos, code, full, shallow } = row
  const ext = name.split('.').at(-1)
  if (!driverParameterCoverage.has(ext)) driverParameterCoverage.set(ext, new Set())
  const seen = driverParameterCoverage.get(ext)
  const file = parse(name, text)
  const view = sourceView(file)
  assert.deepEqual(shallow, { tree: { error: 'exhausted' }, trace: [], marks: [] }, text)
  rustRule(file, 'parameter_shallow', pos, shallow.tree, shallow.trace, context)
  compareDriverResult(file, row, 'parameter', context)
  if (context === 'typeProbe') {
    assert.deepEqual(full, speculativeParameter(file, row), text)
    seen.add('probe ' + input)
  } else if (code) {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    seen.add(code)
  } else if (!input) {
    assert.deepEqual(file.parseDiagnostics, [], text)
    assert.deepEqual(full, emptyAccess, text)
    seen.add('miss')
  } else {
    assert.deepEqual(file.parseDiagnostics, [], text)
    const nested = context.endsWith('OuterAwait')
    const [owner] = nested ? file.statements[0].body.statements : file.statements
    assert.equal(owner.parameters.length, 1, text)
    const [p] = owner.parameters
    assert.equal(view.offset(p.pos), pos, text)
    assert.deepEqual(full.tree, projectFull(file, layouts, p), text)
    compareTrace(file, full.trace, p)
    const flags = functions.get(context.replace(/OuterAwait$/, ''))
    const expected = parameterMarks(file, view, p, flags, false, id => seen.add(id), true)
    assert.deepEqual(full.marks, expected, text)
    seen.add(context)
  }
}
for (const ext of ['ts', 'tsx']) {
  const seen = driverParameterCoverage.get(ext)
  for (const label of [...functions.keys(), ...Array.from(functions.keys(), s => s + 'OuterAwait'),
    ...parameterIds, 'await', 'yield', 'staticName', 'secondKeywords', 'miss', 'annotation.colon',
    'optional_suffix', 'arrow_function.parenthesized', 'class_declaration.class', 'probe ...', 'probe ...#p',
    'probe ... /*π*/ ? : =',
    'probe public this', 1003, 1010, 1109, 1110, 1260, 1359, 1433, 18009]) {
    assert.ok(seen?.has(label), ext + ' parameter ' + label)
  }
}

const stalledParameters = new Set(['kwVoid', 'kwNull', 'kwTypeof', 'kwNew', 'kwTrue', 'kwFalse',
  'kwImport', 'bar', 'ampersand', 'stringLiteral', 'numericLiteral', 'bigIntLiteral', 'star',
  'bang', 'noSubstitutionTemplateLiteral', 'templateHead', 'less'])
const partialParameterLists = new Map([
  ['(if)', '('], ['(void, x)', '(void'], ['(x, /*π*/ ]', '(x,'],
])

function speculativeParameterList(file, { pos, input }, seen) {
  const view = sourceView(file)
  const scan = scannerOracle(file, view)
  const trace = []
  let cursor = pos
  function read() {
    const row = scan(cursor, 'normal')
    const [kind, start, stop] = row.split('\t')
    const token = { kind, from: cursor, start: Number(start), stop: Number(stop) }
    assert.ok(kind !== 'error' && token.stop > cursor, file.text)
    trace.push(['normal', row])
    cursor = token.stop
    return token
  }
  const open = read()
  assert.equal(open.kind, 'leftParen', file.text)
  const stop = open.start + Buffer.byteLength(partialParameterLists.get(input) ?? input)
  const body = []
  while (cursor < stop) body.push(read())
  assert.equal(cursor, stop, file.text)
  const closed = body.at(-1)?.kind === 'rightParen'
  const end = closed ? body.pop().from : stop
  if (!closed) seen.add('missingClose')
  const marks = [['parameter_list.parameters', pos, stop]]
  const values = []
  if (input.startsWith('(...') || input === '(public this)') {
    const child = speculativeParameter(file, { input: input.slice(1, -1), pos: open.stop })
    assert.deepEqual(child.trace, trace.slice(1, -1), file.text)
    values.push(child.tree)
    marks.push(...child.marks)
    seen.add('probeChild')
  } else {
    for (const [i, token] of body.entries()) {
      const { kind, from, start, stop } = token
      if (stalledParameters.has(kind) || ['kwConst', 'kwDefault', 'kwExport', 'kwIn'].includes(kind)) {
        seen.add(kind)
      } else if (kind === 'colon' || kind === 'equal') {
        marks.push([kind === 'colon' ? 'annotation.colon' : 'initializer.equal', from, stop])
        seen.add('missing.' + kind)
      } else if (kind === 'kwReadonly') {
        marks.push(['modifier_list.keywords', from, stop], ['modifier.readonly', from, stop])
        seen.add('missing.keyword')
      } else if (kind === 'identifier' && body[i - 1]?.kind === 'at') {
        const at = body[i - 1].from
        marks.push(['decorator_list.decorators', at, stop], ['decorator.at', at, stop])
        for (const id of ['decorator_expression.operand', 'left_hand_side.primary',
          'primary_expression.name', 'identifier_reference.name']) marks.push([id, from, stop])
        seen.add('missing.decorator')
      } else if (kind === 'identifier') {
        const raw = file.text.slice(view.utf16(start), view.utf16(stop))
        const plain = parse(file.fileName, 'function f(' + raw + ');')
        const p = projectFull(plain, layouts, plain.statements[0].parameters[0])
        p.span = [start, stop]
        Object.fromEntries(p.fields).name.span = p.span
        values.push(p)
        for (const id of ['parameter.binding', 'binding_name.identifier', 'binding_identifier.name']) {
          marks.push([id, from, stop])
        }
      } else assert.ok(['at', 'question', 'comma'].includes(kind), file.text)
    }
  }
  const items = { span: [open.stop, end], values, trailingComma: body.at(-1)?.kind === 'comma' }
  return { tree: { span: [open.start, stop], items }, trace, marks }
}

const variableCoverage = new Map()
for (const row of driverVariables) {
  const { name, text, context, rule, pos, outcome, full, shallow } = row
  const file = parse(name, text)
  const view = sourceView(file)
  const ext = name.split('.').at(-1)
  if (!variableCoverage.has(ext)) variableCoverage.set(ext, new Set())
  const seen = variableCoverage.get(ext)
  const exhausted = { tree: { error: 'exhausted' }, trace: [], marks: [] }
  const short = outcome === 'missing' || (outcome === 'miss' && rule !== 'variable_declaration')
  assert.deepEqual(shallow, short ? full : exhausted, text)
  rustRule(file, rule + '_shallow', pos, shallow.tree, shallow.trace, context)
  compareDriverResult(file, row, rule, context)
  if (outcome === 'miss') {
    assert.deepEqual(full, emptyAccess, text)
    seen.add(rule + '.miss')
    continue
  }
  if (outcome === 'syntax' || outcome === 'lexical') {
    checkFirstError(file, outcome === 'syntax' ? 1109 : 1010, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    seen.add(outcome)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  const [outer] = file.statements
  const list = context === 'ordinaryNoIn' ? outer.initializer : outer.declarationList
  assert.ok(ts.isVariableDeclarationList(list), text)
  const node = rule === 'variable_statement' ? outer :
    rule === 'variable_declaration' ? list.declarations[0] : list
  const labels = typeMarks(file, view, node, undefined, 'variable')
  const marks = rule === 'using_declaration' || rule === 'await_using_declaration' ?
    labels.slice(1) : labels
  const flags = projectFlags(list, view)
  assert.equal(flags.missingDeclarations, outcome === 'missing', text)
  if (context === 'ordinaryNoIn') {
    assert.equal(rule, 'declaration_list', text)
    assert.equal(full.tree.flags.disallowIn, true, text)
    assert.equal(flags.disallowIn, false, text)
    const tree = { ...full.tree, flags: { ...full.tree.flags, disallowIn: flags.disallowIn } }
    templateValue(file, { ...row, full: { ...full, tree } }, node, marks, typeGoals(file, node))
  } else {
    templateValue(file, row, node, marks, typeGoals(file, node))
  }
  seen.add(outcome)
  seen.add(marks[0][0])
}
for (const ext of ['ts', 'tsx']) {
  for (const id of ['variable_declaration.binding', 'using_declaration.using',
    'await_using_declaration.await_using', 'variable_statement.miss', 'syntax', 'lexical', 'missing',
    ...['var', 'let', 'const', 'using', 'await_using'].flatMap(label =>
      ['variable_statement.' + label, 'declaration_list.' + label])]) {
    assert.ok(variableCoverage.get(ext)?.has(id), 'Missing ' + ext + ' variable case ' + id)
  }
}

const driverTypeParameterCoverage = new Map()
for (const row of driverTypeParameters) {
  const { name, text, context, rule, input, pos, code, target, full, shallow } = row
  const key = name.split('.').at(-1) + '/' + rule
  if (!driverTypeParameterCoverage.has(key)) driverTypeParameterCoverage.set(key, new Set())
  const seen = driverTypeParameterCoverage.get(key)
  const file = parse(name, text)
  const view = sourceView(file)
  const single = rule === 'type_parameter'
  const exhausted = { tree: { error: 'exhausted' }, trace: [], marks: [] }
  assert.deepEqual(shallow, input === '/*' || (!single && !input) ? full : exhausted, text)
  rustRule(file, rule + '_shallow', pos, shallow.tree, shallow.trace, context)
  compareDriverResult(file, row, rule, context, target && { pending: target })
  if (!single) {
    const { driver, head, headShallow } = row
    const selected = driverGenericHead(file, view.utf16(pos), functions.get(context) ?? 0)
    if (input === '<T>' || input === '<const T>') assert.equal(selected, file.scriptKind === ts.ScriptKind.TS, text)
    const tagged = driver.tree?.span ? { ...driver, marks: [
      ['generic_arrow_head.parameters', pos, driver.tree.span[1]], ...driver.marks,
    ] } : driver
    assert.deepEqual(head, selected ? tagged : emptyAccess, text)
    assert.deepEqual(headShallow, selected ? exhausted : emptyAccess, text)
    rustRule(file, 'generic_arrow_head', pos, head.tree, head.trace, context)
    rustRule(file, 'generic_arrow_head_shallow', pos, headShallow.tree, headShallow.trace, context)
    seen.add('generic.' + (!selected ? 'declined' : target || (code ? 'error' : 'accepted')))
  }
  if (code) {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    seen.add(code)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  if (!input) {
    assert.deepEqual(full, emptyAccess, text)
    seen.add('miss')
    continue
  }
  const [outer] = file.statements
  const alias = context === 'asyncGenerator' ? outer.body.statements[0] : outer
  assert.ok(ts.isTypeAliasDeclaration(alias), text)
  const close = alias.getChildren(file).find(n => n.kind === k.GreaterThanToken)
  const marks = typeParameterMarks(file, view, alias, alias.name.end, close.end, label => seen.add(label))
  if (single) {
    assert.equal(alias.typeParameters.length, 1, text)
    const [p] = alias.typeParameters
    templateValue(file, row, p, marks.slice(1), typeGoals(file, p))
  } else {
    assert.equal(pos, view.offset(alias.name.end), text)
    compareDelimited(file, view, alias, pos, { args: full.tree, stop: view.offset(close.end), trace: full.trace })
    assert.deepEqual(full.marks, marks, text)
    if (alias.typeParameters.length > 1) seen.add('multiple')
  }
  seen.add(context)
  if (target) seen.add(target)
  for (const p of alias.typeParameters) {
    for (const m of p.modifiers ?? []) seen.add(ts.tokenToString(m.kind))
  }
}
for (const ext of ['ts', 'tsx']) {
  for (const rule of ['type_parameter', 'type_parameters']) {
    const key = ext + '/' + rule
    const seen = driverTypeParameterCoverage.get(key)
    const special = rule === 'type_parameter'
      ? ['staticName', 'escapedName', 'modifiedExpression', 'expressionRegex', 1003, 1109, 17006, 18016]
      : ['empty', 'trailing', 'multiple', 'nested', 'generic.declined', 'generic.accepted',
        'generic.error', 1005, 1110, 1139, 1359]
    for (const label of ['ordinary', 'asyncGenerator', 'typeProbe', 'miss', 'plain', 'const', 'in', 'out',
      'activeModifiers', 'expression', 'expressionAwait', 'constrained', 'default', 1010, 1260,
      ...special]) assert.ok(seen?.has(label), key + ' ' + label)
  }
}

function recoveredCallable(file, row, seen) {
  const { name, text, input, pos, target } = row
  const view = sourceView(file)
  const end = text.lastIndexOf(' /*π*/ ')
  const prefix = text.slice(0, end)
  assert.ok(prefix.endsWith(input), text)
  const stop = view.offset(end)
  const arrow = input.endsWith('=>')
  const head = (arrow ? prefix.slice(0, -2) : prefix).trimEnd()
  const implicit = !head.endsWith(')')
  const fixed = parse(name, head + (implicit ? '()' : '') + ' => T;')
  assert.deepEqual(fixed.parseDiagnostics, [], text)
  const node = fixed.statements[0].type
  const tree = projectFull(fixed, layouts, node)
  tree.span[1] = stop
  const { type, parameters } = Object.fromEntries(tree.fields)
  if (implicit) {
    const anchor = view.offset(head.length)
    parameters.span = [anchor, anchor]
    seen.add('implicit')
  }
  const identifier = Object.fromEntries(type.fields).typeName
  identifier.span = [stop, stop]
  identifier.fields = [['escapedText', ['', '']]]
  type.span = [stop, stop]
  const all = typeMarks(fixed, sourceView(fixed), node, undefined, false, true).slice(1)
  const cut = all.findIndex(([id]) => id === (implicit ? 'parameter_list.parameters' : 'type_or_predicate.type'))
  assert.ok(cut > 0, text)
  const marks = all.slice(0, cut)
  marks[0][2] = stop
  const scan = scannerOracle(file, view)
  const virtual = 1 + Number(!arrow) + 2 * Number(implicit)
  const goals = typeGoals(fixed, node).slice(0, -virtual)
  let cursor = pos
  const trace = goals.map(goal => {
    const token = scan(cursor, goal)
    cursor = Number(token.split('\t')[2])
    return [goal, token]
  })
  assert.equal(cursor, stop, text)
  assert.equal(scan(stop, 'typeDelimiter').split('\t')[0], target === 'split' ? 'greater' : 'comma', text)
  if (!arrow) seen.add('absentArrow')
  return { tree, marks, trace }
}

for (const row of driverDocPrefixes) {
  const { name, text, context, rule, pos, full, shallow, target } = row
  const file = parse(name, text)
  assert.deepEqual(file.parseDiagnostics, [], text)
  assert.deepEqual(shallow, target ? full : { tree: { error: 'exhausted' }, trace: [], marks: [] }, text)
  rustRule(file, rule + '_shallow', pos, shallow.tree, shallow.trace, context)
  compareDriverResult(file, row, rule, context)
  if (target === 'miss') {
    assert.deepEqual(full, emptyAccess, text)
    continue
  }
  const type = file.statements[0].type
  const node = target === 'unknown' ? type.types[0] : type
  const marks = typeMarks(file, sourceView(file), node)
  const start = marks.findIndex(([id]) => id.startsWith(rule + '.'))
  assert.ok(start >= 0, text)
  templateValue(file, row, node, marks.slice(start), typeGoals(file, node))
}

for (const row of driverPostfixTypes) {
  const { name, text, context, input, pos, shallow, target } = row
  const file = parse(name, text)
  assert.deepEqual(shallow, { tree: { error: 'exhausted' }, trace: [], marks: [] }, text)
  rustRule(file, 'postfix_type_shallow', pos, shallow.tree, shallow.trace, context)
  compareDriverResult(file, row, 'postfix_type', context)
  const reference = target === 'stop' ? parse(name, text.replace(input, 'number')) : file
  assert.deepEqual(reference.parseDiagnostics, [], text)
  const node = reference.statements[0].type
  const marks = typeMarks(reference, sourceView(reference), node)
  const start = marks.findIndex(([id]) => id === 'postfix_type.primary')
  assert.ok(start >= 0, text)
  templateValue(reference, row, node, marks.slice(start), typeGoals(reference, node))
}

const jsdocCoverage = new Map()
for (const row of driverJSDoc) {
  const { name, text, rule, pos, shallow, target, full, code } = row
  const file = parse(name, text)
  const ext = name.split('.').at(-1)
  if (!jsdocCoverage.has(ext)) jsdocCoverage.set(ext, new Set())
  const seen = jsdocCoverage.get(ext)
  const first = ['miss', 'bare', 'escape', 'named'].includes(target)
  const exhausted = { tree: { error: 'exhausted' }, trace: [], marks: [] }
  assert.deepEqual(shallow, first ? full : exhausted, text)
  rustRule(file, rule + '_shallow', pos, shallow.tree, shallow.trace)
  compareDriverResult(file, row, rule, 'ordinary')
  if (code) {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  if (target === 'miss') {
    assert.deepEqual(full, emptyAccess, text)
    continue
  }
  const view = sourceView(file)
  const type = file.statements[0].type
  if (target === 'stars') {
    const checked = jsdocTrace(file, type, full.trace)
    assert.ok(checked.skipped > 0, text)
    const normalized = checked.file
    const node = normalized.statements[0].type
    const marks = typeMarks(normalized, sourceView(normalized), node)
    const at = marks.findIndex(([id]) => id.startsWith(rule + '.'))
    assert.ok(at >= 0, text)
    templateValue(normalized, { ...row, full: { ...full, trace: checked.trace } },
      node, marks.slice(at), typeGoals(normalized, node))
    continue
  }
  const marks = typeMarks(file, view, type)
  const at = marks.findIndex(([id]) => id.startsWith(rule + '.'))
  assert.ok(at >= 0, text)
  for (const [id] of full.marks) seen.add(id)
  if (rule === 'jsdoc_parameters') {
    const [keyword, open, , close] = type.getChildren(file)
    const items = Object.fromEntries(projectFull(file, layouts, type).fields).parameters
    assert.deepEqual(full.tree, { span: [view.offset(open.getStart(file)), view.offset(close.end)], items }, text)
    assert.equal(view.offset(keyword.end), pos, text)
    assert.deepEqual(full.marks, marks.slice(at), text)
    const trace = [['normal', scannerOracle(file, view)(view.offset(keyword.pos), 'normal')], ...full.trace]
    compareTrace(file, trace, type)
    assert.deepEqual(trace.map(([goal]) => goal), typeGoals(file, type), text)
  } else {
    const node = rule === 'jsdoc_parameter_type' ? type.parameters[0].type
      : rule === 'jsdoc_parameter' ? type.parameters[0] : type
    templateValue(file, row, node, marks.slice(at), typeGoals(file, node))
  }
}
for (const ext of ['ts', 'tsx']) {
  const seen = jsdocCoverage.get(ext)
  for (const label of ['jsdoc_function_type.reference', 'jsdoc_function_type.signature', 'jsdoc_parameters.list',
    'jsdoc_parameter.this', 'jsdoc_parameter.new', 'jsdoc_parameter.unnamed', 'jsdoc_parameter_type.variadic',
    'jsdoc_parameter_type.type', 'jsdoc_parameter_type.namepath',
    'jsdoc_parameter_type.optional', 'signature_return.colon']) assert.ok(seen?.has(label), ext + ' ' + label)
}

const driverInferCoverage = new Map()
for (const row of driverInfers) {
  const { name, text, context, pos, target, full, shallow } = row
  const ext = name.split('.').at(-1)
  if (!driverInferCoverage.has(ext)) driverInferCoverage.set(ext, new Set())
  const seen = driverInferCoverage.get(ext)
  const file = parse(name, text)
  const view = sourceView(file)
  const exhausted = { tree: { error: 'exhausted' }, trace: [], marks: [] }
  assert.deepEqual(shallow, ['miss', 'lexical'].includes(target) ? full : exhausted, text)
  rustRule(file, 'infer_type_shallow', pos, shallow.tree, shallow.trace, context)
  compareDriverResult(file, row, 'infer_type', context)
  seen.add(context)
  seen.add(target)
  if (target === 'miss') {
    assert.deepEqual(file.parseDiagnostics, [], text)
    assert.deepEqual(full, emptyAccess, text)
  } else if (target === 'lexical') {
    checkFirstError(file, 1010, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
  } else if (target === 'missing') {
    assert.equal(context, 'typeProbe', text)
    const stop = view.offset(text.indexOf('infer') + 5)
    const fixed = parse(name, text.slice(0, text.indexOf('infer') + 5) + ' T;')
    assert.deepEqual(fixed.parseDiagnostics, [], text)
    const tree = projectFull(fixed, layouts, fixed.statements[0].type)
    const param = Object.fromEntries(tree.fields).typeParameter
    const child = Object.fromEntries(param.fields).name
    tree.span[1] = stop
    param.span = [stop, stop]
    child.span = [stop, stop]
    child.fields = [['escapedText', ['', '']]]
    const marks = [['infer_type.parameter', pos, stop]]
    const trace = [['normal', scannerOracle(file, view)(pos, 'normal')]]
    assert.deepEqual(full, { tree, marks, trace }, text)
  } else {
    assert.deepEqual(file.parseDiagnostics, [], text)
    const type = file.statements[0].type
    const node = target === 'rollback' ? type.checkType : type
    assert.ok(ts.isInferTypeNode(node), text)
    assert.equal(!!node.typeParameter.constraint, target === 'constraint', text)
    const all = typeMarks(file, view, node, undefined, false, context === 'typeProbe')
    const first = all.findIndex(([id]) => id === 'infer_type.parameter')
    assert.ok(first > 0, text)
    templateValue(file, row, node, all.slice(first), typeGoals(file, node))
    for (const [id] of full.marks) seen.add(id)
  }
}
for (const ext of ['ts', 'tsx']) {
  const seen = driverInferCoverage.get(ext)
  for (const label of ['ordinary', 'typeProbe', 'miss', 'lexical', 'rollback', 'missing',
    'infer_type.parameter', 'infer_type.constraint']) assert.ok(seen?.has(label), ext + ' ' + label)
}

function recoveredTypeOperator(file, row) {
  const { name, text, input, pos } = row
  const view = sourceView(file)
  const scan = scannerOracle(file, view)
  const token = scan(pos, 'normal')
  const stop = Number(token.split('\t')[2])
  const label = input.split(' ')[0]
  const boundary = scan(stop, 'typeDelimiter').split('\t')[0]
  assert.ok(['greater', 'bar', 'ampersand', 'comma'].includes(boundary), text)
  const fixed = parse(name, text.slice(0, view.utf16(stop)) + ' T;')
  assert.deepEqual(fixed.parseDiagnostics, [], text)
  const tree = projectFull(fixed, layouts, fixed.statements[0].type)
  tree.span[1] = stop
  const { type } = Object.fromEntries(tree.fields)
  type.span = [stop, stop]
  const id = Object.fromEntries(type.fields).typeName
  id.span = [stop, stop]
  id.fields = [['escapedText', ['', '']]]
  return { tree, trace: [['normal', token]], marks: [['type_operator.' + label, pos, stop]] }
}

for (const row of driverTypeAliases) {
  const { name, text, body, pos, code, probe, full, shallow } = row
  const file = parse(name, text)
  const rule = body ? 'type_alias_body' : 'type_alias_declaration'
  const context = probe ? (file.isDeclarationFile ? 'ambientProbe' : 'typeProbe') : undefined
  compareDriverResult(file, row, rule, context)
  rustRule(file, rule + '_shallow', pos, shallow.tree, shallow.trace, context)
  const immediate = body ? text.endsWith(' intrinsic;') || code === 1260 : text.startsWith('t\\u')
  assert.deepEqual(shallow, immediate ? full : { tree: { error: 'exhausted' }, trace: [], marks: [] }, text)
  if (code) {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    continue
  }
  const view = sourceView(file)
  if (probe) {
    const start = view.offset(text.indexOf('=') + 1)
    const end = view.offset(text.indexOf(';'))
    const hole = body ? full.tree[0] : Object.fromEntries(full.tree.fields).type
    assert.deepEqual(hole.span, [start, start], text)
    assert.equal(hole.kind, 'TypeReference', text)
    assert.equal(body ? full.tree[1] : full.tree.span[1], body ? end : end + 1, text)
    assert.ok(full.marks.some(([id, p, q]) => id === 'type_alias_body.type' && p === start && q === end), text)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  const declaration = file.statements[0]
  const node = body ? declaration.type : declaration
  const all = typeMarks(file, view, declaration)
  const first = all.findIndex(([id]) => id.startsWith(rule + '.'))
  assert.ok(first >= 0, text)
  const last = body ? all.findIndex(([id]) => id.startsWith('terminator.')) : all.length
  templateValue(file, row, node, all.slice(first, last), typeGoals(file, node))
}

for (const row of driverTypeOperators) {
  const { name, text, context, input, pos, code, full, shallow, target } = row
  const file = parse(name, text)
  const hole = target === 'recover'
  const immediate = hole || input === '/*' || code === 1260
  const exhausted = { tree: { error: 'exhausted' }, trace: [], marks: [] }
  assert.deepEqual(shallow, immediate ? full : exhausted, text)
  rustRule(file, 'type_operator_shallow', pos, shallow.tree, shallow.trace, context)
  compareDriverResult(file, row, 'type_operator', context, target && !hole && { pending: target })
  if (code) {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
  } else if (hole) {
    assert.deepEqual(full, recoveredTypeOperator(file, row), text)
  } else {
    assert.deepEqual(file.parseDiagnostics, [], text)
    const node = file.statements[0].type
    const marks = typeMarks(file, sourceView(file), node)
    const start = marks.findIndex(([id]) => id.startsWith('type_operator.'))
    assert.ok(start >= 0, text)
    templateValue(file, row, node, marks.slice(start), typeGoals(file, node))
  }
}

function conditionalHoles(file, row) {
  const { text, name, rule, pos } = row
  const end = text.indexOf('extends') + 'extends'.length
  const stop = sourceView(file).offset(end)
  const fixed = parse(name, text.slice(0, end) + ' T ? U : V;')
  assert.deepEqual(fixed.parseDiagnostics, [], text)
  const node = fixed.statements[0].type
  const tree = projectFull(fixed, layouts, node)
  tree.span[1] = stop
  const slots = Object.fromEntries(tree.fields)
  for (const field of ['extendsType', 'trueType', 'falseType']) {
    const hole = slots[field]
    hole.span = [stop, stop]
    hole.flags = tree.flags
    const id = Object.fromEntries(hole.fields).typeName
    id.flags = tree.flags
    id.span = [stop, stop]
    id.fields = [['escapedText', ['', '']]]
  }
  const all = typeMarks(fixed, sourceView(fixed), node)
  const cut = all.findIndex(([id]) => id === 'conditional_type.extends')
  assert.ok(cut > 0, text)
  const marks = all.slice(rule === 'type' ? 0 : 1, cut + 1)
  marks.at(-1)[2] = stop
  if (rule === 'type') marks[0][2] = stop
  const scan = scannerOracle(file, sourceView(file))
  const trace = [pos, slots.checkType.span[1]].map(p => ['normal', scan(p, 'normal')])
  assert.equal(scan(stop, 'normal').split('\t')[0], 'comma', text)
  return { tree, trace, marks }
}

const typeEntryCoverage = new Map()
for (const row of driverTypeEntries) {
  const { name, text, context, rule, input, pos, code, target, full, shallow, seven, eight } = row
  const key = name.split('.').at(-1) + '/' + rule
  if (!typeEntryCoverage.has(key)) typeEntryCoverage.set(key, new Set())
  const seen = typeEntryCoverage.get(key)
  const file = parse(name, text)
  const view = sourceView(file)
  const exhausted = { tree: { error: 'exhausted' }, trace: [], marks: [] }
  assert.deepEqual(shallow, exhausted, text)
  rustRule(file, rule + '_shallow', pos, shallow.tree, shallow.trace, context)
  if (rule === 'type' && input === 'number') {
    assert.deepEqual(seven, exhausted, text)
    assert.deepEqual(eight, full, text)
    rustRule(file, 'type_seven', pos, seven.tree, seven.trace, context)
    rustRule(file, 'type_eight', pos, eight.tree, eight.trace, context)
    seen.add('exactDepth')
  }
  const dotted = input === 'number.member'
  compareDriverResult(file, row, rule, context)
  seen.add(context)
  seen.add(code || target)
  if (code) {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
  } else if (target === 'holes') {
    assert.deepEqual(full, conditionalHoles(file, row), text)
  } else if (target === 'escape') {
    const span = view.span(file.statements[0].type)
    assert.deepEqual(file.parseDiagnostics.map(d => [d.code, view.diagnostic(d)]), [[1260, span]], text)
    const fixed = parse(name, text.replace(input, 'number'))
    const node = fixed.statements[0].type
    const tree = { ...projectFull(fixed, layouts, node), span }
    const marks = typeMarks(fixed, sourceView(fixed), node).slice(rule === 'type' ? 0 : 1)
      .map(([id]) => [id, pos, span[1]])
    assert.deepEqual(full, { tree, marks, trace: [['normal', scannerOracle(file, view)(pos, 'normal')]] }, text)
  } else {
    assert.deepEqual(file.parseDiagnostics, [], text)
    let node = file.statements[0].type
    if (context === 'asyncGenerator') {
      node = file.statements[0].body.statements[0].declarationList.declarations[0].type
      assert.equal(full.tree.flags.yieldContext || full.tree.flags.awaitContext, false, text)
    }
    if (context === 'ordinaryBound') {
      node = node.extendsType
      assert.equal(full.tree.flags.disallowConditionalTypes, true, text)
    }
    const marks = typeMarks(file, view, node, id => seen.add(id), false, context === 'typeProbe')
    if (rule === 'conditional_type') assert.equal(marks.shift()[0], 'type.conditional', text)
    templateValue(file, row, node, marks, typeGoals(file, node))
    if (dotted) seen.add('dotted')
  }
}
for (const ext of ['ts', 'tsx']) {
  for (const rule of ['type', 'conditional_type']) {
    const key = ext + '/' + rule
    const seen = typeEntryCoverage.get(key)
    const extra = rule === 'type' ? ['type.function', 'type.constructor', 'asyncGenerator', 'exactDepth'] : []
    for (const label of ['conditional_type.union', 'conditional_type.extends', 'conditionalArms', 'conditionalBreak',
      'inferBound', 'inferCheck', 'infer_type.constraint', 'postfix_type.array', 'postfix_type.indexed',
      'ordinaryBound', 'holes', 'escape', 'dotted', 1005, 1010, 1260, ...extra, ...typeKeywords]) {
      assert.ok(seen?.has(label), key + ' ' + label)
    }
  }
}

const driverCallableCoverage = new Map()
for (const [rows, rule] of [
  [callSignatures, 'call_signature'], [indexSignatures, 'index_signature'],
  [namedSignatures, 'named_signature'], [accessorSignatures, 'accessor_signature'],
]) {
  for (const row of rows) {
    const { name, text, tree, trace, marks, code, error, start, pos, shallow, fullParams: params, driverParams } = row
    const file = parse(name, text)
    const full = code ? { tree: { error, offset: start }, trace: [], marks: [] } : { tree, trace, marks }
    compareDriverResult(file, { ...row, full }, rule)
    if (rule === 'named_signature') {
      assert.deepEqual(shallow, { tree: { error: 'exhausted' }, trace: [], marks: [] }, text)
      rustRule(file, 'named_signature_shallow', pos, shallow.tree, shallow.trace)
    }
    if (rule !== 'index_signature') continue
    compareDriverResult(file, { pos, full: params, driver: driverParams }, 'index_parameters')
    if (!code) {
      const [, from, stop] = marks.find(([label]) => label === 'index_parameters.brackets')
      assert.equal(from, pos, text)
      assert.deepEqual(params.tree, { span: [tree.span[0], stop], items: Object.fromEntries(tree.fields).parameters }, text)
      assert.deepEqual(params.trace, trace.slice(0, params.trace.length), text)
      assert.deepEqual(params.marks, marks.slice(1, 1 + params.marks.length), text)
    }
  }
}

for (const row of driverAccessorEdges) {
  const { name, text, pos, full, route, shallow } = row
  const file = parse(name, text)
  const context = route === 'probe' ? 'typeProbe' : 'ordinary'
  if (route === 'block') {
    assert.deepEqual(file.parseDiagnostics, [], text)
    const n = file.statements[0].type.members[0]
    assert.ok(ts.isAccessor(n) && n.body, text)
    assert.deepEqual(full.tree, projectFull(file, layouts, n), text)
    assert.deepEqual(full.marks, typeMarks(file, sourceView(file), n), text)
    compareTrace(file, full.trace, n)
  } else if (route === 'probe') {
    const ty = Object.fromEntries(full.tree.fields).type
    const start = sourceView(file).offset(text.indexOf(' .y'))
    assert.equal(ty.kind, 'TypeReference', text)
    assert.deepEqual(ty.span, [start, start], text)
    assert.equal(full.tree.span[1], start + 4, text)
  } else {
    assert.deepEqual(full, { tree: null, marks: [], trace: [] }, text)
  }
  compareDriverResult(file, row, 'accessor_signature', context)
  const exhausted = { tree: { error: 'exhausted' }, trace: [], marks: [] }
  assert.deepEqual(shallow, route === 'miss' ? full : exhausted, text)
  rustRule(file, 'accessor_signature_shallow', pos, shallow.tree, shallow.trace, context)
}

for (const row of driverCallables) {
  const { name, text, context, rule, input, pos, code, target, full, shallow } = row
  const key = name.split('.').at(-1) + '/' + rule
  if (!driverCallableCoverage.has(key)) driverCallableCoverage.set(key, new Set())
  const seen = driverCallableCoverage.get(key)
  const file = parse(name, text)
  const view = sourceView(file)
  const constructor = rule === 'constructor_type'
  const immediate = constructor && (input === '/*' || code === 1260 || ['miss', 'decline'].includes(target))
  const exhausted = { tree: { error: 'exhausted' }, trace: [], marks: [] }
  assert.deepEqual(shallow, immediate ? full : exhausted, text)
  rustRule(file, rule + '_shallow', pos, shallow.tree, shallow.trace, context)
  compareDriverResult(file, row, rule, context)
  seen.add(context)
  seen.add(code || target)
  if (code) {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
  } else if (target === 'hit') {
    assert.deepEqual(file.parseDiagnostics, [], text)
    const node = file.statements[0].type
    assert.ok(constructor ? ts.isConstructorTypeNode(node) : ts.isFunctionTypeNode(node), text)
    const marks = typeMarks(file, view, node, undefined, false, context === 'typeProbe').slice(1)
    templateValue(file, row, node, marks, typeGoals(file, node))
    seen.add(marks[0][0])
  } else if (target === 'recover' || target === 'split') {
    assert.equal(context, 'typeProbe', text)
    assert.deepEqual(full, recoveredCallable(file, row, seen), text)
  } else {
    assert.deepEqual(full, emptyAccess, text)
    if (target === 'miss') assert.deepEqual(file.parseDiagnostics, [], text)
    if (target === 'missingName') {
      assert.equal(context, 'typeProbe', text)
      assert.ok(file.parseDiagnostics.length, text)
      const fixed = parse(name, text.replace(/=(?=[\]}])/u, '=v'))
      assert.deepEqual(fixed.parseDiagnostics, [], text)
      assert.ok(ts.isFunctionTypeNode(fixed.statements[0].type), text)
      seen.add(input.startsWith('({') ? 'object' : 'array')
    }
    if (input.endsWith('/*')) {
      const at = view.offset(text.length - 2)
      const issue = scannerOracle(file, view)(at, 'normal')
      assert.equal(issue, ['error', scannerDiagnostics[1010], view.offset(text.length)].join('\t'), text)
    }
  }
}
for (const ext of ['ts', 'tsx']) {
  for (const rule of ['function_type', 'constructor_type']) {
    const key = ext + '/' + rule
    const seen = driverCallableCoverage.get(key)
    const special = rule === 'function_type'
      ? ['function_type.parenthesized', 'function_type.generic', 'missingName', 'array', 'object', 1109]
      : ['constructor_type.new', 'constructor_type.abstract', 1260]
    for (const label of ['ordinary', 'typeProbe', 'hit', 'miss', 'decline', 1005, 1010,
      'recover', 'split', 'implicit', 'absentArrow', ...special]) assert.ok(seen?.has(label), key + ' ' + label)
  }
}

function tupleElementMarks(file, rule, probe) {
  const marks = typeMarks(file, sourceView(file), file.statements[0].type, undefined, false, probe)
  const start = marks.findIndex(([id]) => id.startsWith(rule + '.'))
  assert.ok(start >= 0, file.text)
  return marks.slice(start)
}

function tupleOperandHole(file, { name, text, rule, pos }) {
  const fixed = parse(name, text.replace('];', 'T];'))
  assert.deepEqual(fixed.parseDiagnostics, [], text)
  const node = fixed.statements[0].type.elements[0]
  const stop = sourceView(file).offset(text.indexOf(']'))
  const tree = projectFull(fixed, layouts, node)
  tree.span[1] = stop
  const hole = Object.fromEntries(tree.fields).type
  hole.span = [stop, stop]
  const id = Object.fromEntries(hole.fields).typeName
  id.span = [stop, stop]
  id.fields = [['escapedText', ['', '']]]
  const marks = tupleElementMarks(fixed, rule, true).filter(([, start]) => start < stop)
  for (const mark of marks) mark[2] = Math.min(mark[2], stop)
  const scan = scannerOracle(file, sourceView(file))
  const trace = []
  for (let cursor = pos; cursor < stop;) {
    const token = scan(cursor, 'normal')
    const end = Number(token.split('\t')[2])
    assert.ok(end > cursor && end <= stop, text)
    trace.push(['normal', token])
    cursor = end
  }
  assert.equal(scan(stop, 'normal').split('\t')[0], 'rightBracket', text)
  return { tree, trace, marks }
}

for (const row of driverTupleElements) {
  const { name, text, context, rule, input, pos, code, target, shallow, full } = row
  const file = parse(name, text)
  const leaf = rule === 'rest_type' && (input === '/*' || target === 'miss' || target === 'hole') ||
    rule === 'named_tuple_member' && input === '/*'
  assert.deepEqual(shallow, leaf ? full : { tree: { error: 'exhausted' }, trace: [], marks: [] }, text)
  rustRule(file, rule + '_shallow', pos, shallow.tree, shallow.trace, context)
  compareDriverResult(file, row, rule, context)
  if (code) {
    const end = sourceView(file).offset(text.length)
    const at = sourceView(file).offset(text.length - 2)
    assert.equal(scannerOracle(file, sourceView(file))(at, 'normal'),
      ['error', scannerDiagnostics[code], end].join('\t'), text)
    assert.deepEqual(full, { tree: { error: scannerDiagnostics[code], offset: end }, trace: [], marks: [] }, text)
  } else if (target === 'hole') {
    assert.equal(context, 'typeProbe', text)
    assert.deepEqual(full, tupleOperandHole(file, row), text)
  } else if (target === 'miss') {
    assert.deepEqual(full, emptyAccess, text)
  } else {
    assert.deepEqual(file.parseDiagnostics, [], text)
    const node = file.statements[0].type.elements[0]
    templateValue(file, row, node, tupleElementMarks(file, rule, context === 'typeProbe'), typeGoals(file, node))
  }
}

function primaryTypeMarks(file, node, rule) {
  const marks = typeMarks(file, sourceView(file), node)
  const first = marks.findIndex(([id]) => id.startsWith('primary_type.'))
  assert.ok(first >= 0, file.text)
  const direct = marks.slice(rule === 'primary_type' ? first : first + 1)
  assert.ok(direct[0][0].startsWith(rule + '.'), file.text)
  return direct
}

function probeTupleHoles(file, row, seen) {
  const { name, text, input, pos, rule } = row
  const view = sourceView(file)
  const scan = scannerOracle(file, view)
  const missing = new Set()
  const trace = []
  let source = text
  let cursor = pos
  while (true) {
    const token = scan(cursor, 'normal')
    const [kind, , end] = token.split('\t')
    if (kind === 'comma') {
      const gap = view.utf16(cursor)
      assert.equal(source[gap], ' ', text)
      source = source.slice(0, gap) + 'T' + source.slice(gap + 1)
      missing.add(cursor)
    } else if (!['leftBracket', 'rightBracket', 'identifier', 'kwNumber'].includes(kind)) break
    assert.ok(Number(end) > cursor, text)
    trace.push(['normal', token])
    cursor = Number(end)
    if (kind === 'rightBracket') break
  }
  assert.ok(text.slice(0, view.utf16(cursor)).endsWith(input), text)
  if (!input.endsWith(']')) {
    assert.equal(scan(cursor, 'typeDelimiter').split('\t')[0], 'greater', text)
    source = source.slice(0, view.utf16(cursor)) + '];'
    seen.add('missingClose')
  }
  const fixed = parse(name, source)
  assert.deepEqual(fixed.parseDiagnostics, [], text)
  const node = fixed.statements[0].type
  const tree = projectFull(fixed, layouts, node)
  const { elements } = Object.fromEntries(tree.fields)
  tree.span[1] = cursor
  let i = 0
  for (const gap of missing) {
    const ref = elements.values[i++]
    assert.equal(ref.span[0], gap, text)
    ref.span = [gap, gap]
    const id = Object.fromEntries(ref.fields).typeName
    id.span = [gap, gap]
    id.fields = [['escapedText', ['', '']]]
  }
  if (missing.size > 1) seen.add('holes')
  if (elements.values.length > missing.size) seen.add('afterHole')
  const marks = primaryTypeMarks(fixed, node, rule).filter(([, start]) => !missing.has(start))
  for (const mark of marks) if (mark[1] === pos) mark[2] = cursor
  return { tree, trace, marks }
}

function namedTypeTrace(file, pos, stop) {
  const scan = scannerOracle(file, sourceView(file))
  const trace = []
  for (let cursor = pos; cursor < stop;) {
    const [kind, , end] = scan(cursor, 'normal').split('\t')
    const goal = ['less', 'greater'].includes(kind) ? 'typeDelimiter' : 'normal'
    assert.ok(Number(end) > cursor && Number(end) <= stop, file.text)
    trace.push([goal, scan(cursor, goal)])
    cursor = Number(end)
  }
  return trace
}

function probeReference(file, { name, pos, text, target }) {
  const view = sourceView(file)
  const stop = view.offset(text.indexOf(';'))
  const dot = target === 'dot'
  const hole = target === 'hole'
  const gap = hole ? view.offset(text.indexOf(' ,')) : stop
  const source = hole ? text.replace(' ,', 'T,') : text.replace(';', dot ? 'T;' : '>;')
  const fixed = parse(name, source)
  assert.deepEqual(fixed.parseDiagnostics, [], text)
  const node = fixed.statements[0].type
  const tree = projectFull(fixed, layouts, node)
  const marks = primaryTypeMarks(fixed, node, 'type_reference').filter(([, start]) => start !== gap)
  const { typeName, typeArguments } = Object.fromEntries(tree.fields)
  tree.span[1] = stop
  for (const mark of marks) if (mark[2] > stop) mark[2] = stop
  if (dot || hole) {
    const parent = hole ? typeArguments.values[0] : typeName
    const id = Object.fromEntries(parent.fields)[hole ? 'typeName' : 'right']
    if (dot) parent.span[1] = gap
    else parent.span = [gap, gap]
    id.span = [gap, gap]
    id.fields = [['escapedText', ['', '']]]
  }
  return { tree, marks, trace: namedTypeTrace(file, pos, stop) }
}

const classDefinitionCoverage = new Map()
for (const row of driverClassDefinitions) {
  const { name, text, pos, rule, context, full, shallow, outcome, code } = row
  const file = parse(name, text)
  const ext = name.slice(name.indexOf('.') + 1)
  if (!classDefinitionCoverage.has(ext)) classDefinitionCoverage.set(ext, new Set())
  const seen = classDefinitionCoverage.get(ext)
  compareDriverResult(file, row, rule, context)
  const exhausted = { tree: { error: 'exhausted' }, trace: [], marks: [] }
  assert.deepEqual(shallow, outcome === 'miss' ? emptyAccess : exhausted, text)
  rustRule(file, rule + '_shallow', pos, shallow.tree, shallow.trace, context)
  if (outcome === 'miss' || outcome === 'rollback') {
    assert.deepEqual(full, emptyAccess, text)
    seen.add(rule + '.' + outcome)
    continue
  }
  if (code) {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    seen.add(code)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  const [stmt] = file.statements
  const expr = rule === 'class_expression'
  const node = expr ? stmt.declarationList.declarations[0].initializer : stmt
  assert.ok(expr ? ts.isClassExpression(node) : ts.isClassDeclaration(node), text)
  const view = sourceView(file)
  const expected = typeMarks(file, view, node, undefined, 'classDefinition')
  const marks = expected.filter(([, start]) => start >= pos)
  assert.deepEqual(full.marks, marks, text)
  for (const [label] of marks) seen.add(label)
  const tree = projectFull(file, layouts, node)
  const read = scannerOracle(file, view)
  const prefix = []
  if (rule === 'class_body') {
    const [kw, id, open] = node.getChildren(file)
    assert.equal(view.offset(open.pos), pos, text)
    for (const part of [kw, id]) prefix.push(['normal', read(view.offset(part.pos), 'normal')])
    assert.deepEqual(full.tree, {
      span: [view.offset(open.getStart(file)), view.offset(node.end)],
      items: Object.fromEntries(tree.fields).members,
    }, text)
  } else {
    if (!expr && node.modifiers) {
      const [, keyword] = node.getChildren(file)
      assert.equal(view.offset(keyword.pos), pos, text)
      tree.span[0] = view.offset(keyword.getStart(file))
      assert.equal(tree.fields[0][0], 'modifiers')
      tree.fields[0][1] = null
      for (const part of node.modifiers) prefix.push(['normal', read(view.offset(part.pos), 'normal')])
    } else assert.equal(view.offset(node.pos), pos, text)
    assert.deepEqual(full.tree, tree, text)
  }
  compareTrace(file, prefix.concat(full.trace), node)
  assert.deepEqual(full.trace.map(([goal]) => goal), typeGoals(file, node).slice(prefix.length), text)
}
for (const ext of ['ts', 'tsx', 'd.ts']) {
  const seen = classDefinitionCoverage.get(ext)
  for (const label of ['class_declaration.class', 'class_declaration.miss', 'class_expression.class',
    'class_expression.miss', 'class_expression.rollback', 'class_body.braces', 'class_body.miss',
    'heritage_clause.extends', 'heritage_clause.implements', 'binding_identifier.name',
    'decorator.at', 'class_element.static_block', 1005, 1434]) {
    assert.ok(seen.has(label), ext + ' ' + label)
  }
}

const declarationEntries = new Map()
for (const row of driverDeclarations) {
  const { name, text, rule, context, full, shallow, outcome } = row
  const file = parse(name, text)
  const ext = name.slice(name.indexOf('.') + 1)
  if (!declarationEntries.has(ext)) declarationEntries.set(ext, new Set())
  const seen = declarationEntries.get(ext)
  compareDriverResult(file, row, rule, context)
  const exhausted = { tree: { error: 'exhausted' }, trace: [], marks: [] }
  const guardedMiss = rule === 'declaration' && outcome === 'miss'
  assert.deepEqual(shallow, guardedMiss ? emptyAccess : exhausted, text)
  rustRule(file, rule + '_shallow', 0, shallow.tree, shallow.trace, context)
  if (outcome === 'miss') {
    assert.deepEqual(full, emptyAccess, text)
    seen.add(rule + '.miss')
    continue
  }
  if (outcome === 'error') {
    checkFirstError(file, 1005, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    seen.add(rule + '.error')
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  const [node] = file.statements
  const marks = typeMarks(file, sourceView(file), node, undefined, 'declaration')
  if (rule === 'exported_declaration') marks.shift()
  assert.ok(marks[0][0].startsWith(rule + '.'), text)
  templateValue(file, row, node, marks, typeGoals(file, node))
  for (const [label] of marks) seen.add(label)
}
for (const ext of ['ts', 'tsx', 'd.ts']) {
  const seen = declarationEntries.get(ext)
  for (const label of ['declaration.statement', 'declaration.miss', 'declaration.error',
    'exported_declaration.named', 'exported_declaration.default', 'exported_declaration.miss',
    'exported_declaration.error', 'modifier.declare', 'modifier.async', 'decorator.at',
    'import_declaration.side_effect', 'export_declaration.star', 'export_default.expression',
    'namespace_export_declaration.namespace', 'export_assignment.equals', 'class_declaration.class',
    'function_declaration.async_generator', 'module_declaration.named', 'module_declaration.ambient']) {
    assert.ok(seen.has(label), ext + ' ' + label)
  }
}

for (const row of driverInterfaces) {
  const { name, text, rule, pos, full, pending, code, shallow } = row
  const file = parse(name, text)
  const missed = pending === 'miss'
  const failure = pending && !missed ? { pending } : undefined
  compareDriverResult(file, row, rule, undefined, failure)
  const exhausted = { tree: { error: 'exhausted' }, trace: [], marks: [] }
  assert.deepEqual(shallow, missed ? emptyAccess : exhausted, text)
  rustRule(file, rule + '_shallow', pos, shallow.tree, shallow.trace)
  if (code) {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  if (missed) {
    assert.deepEqual(full, emptyAccess, text)
    continue
  }
  const view = sourceView(file)
  const n = file.statements[0]
  const first = n.heritageClauses?.[0]
  const part = rule === 'interface_declaration' ? n : rule === 'heritage_clause' ? first : first.types[0]
  assert.equal(pos, view.offset(part.pos), text)
  assert.deepEqual(full.tree, projectFull(file, layouts, part), text)
  const marks = typeMarks(file, view, n).slice(1)
  const stop = view.offset(part.end)
  assert.deepEqual(full.marks, marks.filter(([, a, b]) => pos <= a && b <= stop), text)
  compareTrace(file, full.trace, part)
  assert.deepEqual(full.trace.map(([goal]) => goal), typeGoals(file, part), text)
}

for (const row of driverTypeReferences) {
  const { name, text, context, code, pos, target, shallow, full } = row
  const file = parse(name, text)
  assert.deepEqual(shallow, { tree: { error: 'exhausted' }, trace: [], marks: [] }, text)
  rustRule(file, 'type_reference_shallow', pos, shallow.tree, shallow.trace, context)
  compareDriverResult(file, row, 'type_reference', context)
  if (code) {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.marks, full.trace], [[], []], text)
  } else if (target === 'miss') {
    assert.deepEqual(full, emptyAccess, text)
  } else if (['dot', 'hole', 'close'].includes(target)) {
    assert.equal(context, 'typeProbe', text)
    assert.deepEqual(full, probeReference(file, row), text)
  } else {
    const clean = target === 'line' ? parse(name, text.replace('\n<number>', '')) : file
    assert.deepEqual(clean.parseDiagnostics, [], text)
    const node = clean.statements[0].type
    assert.ok(ts.isTypeReferenceNode(node), text)
    templateValue(clean, row, node, primaryTypeMarks(clean, node, 'type_reference'), typeGoals(clean, node))
  }
}

function probeMissingQuery(file, { name, pos, text, input }) {
  const view = sourceView(file)
  const stop = view.offset(text.indexOf(';'))
  const gap = view.offset(text.indexOf('typeof') + 'typeof'.length)
  const fixed = parse(name, input === 'typeof' ? text.replace(';', ' f;') : text.replace('  .', ' f.'))
  const node = fixed.statements[0].type
  const tree = projectFull(fixed, layouts, node)
  const marks = primaryTypeMarks(fixed, node, 'type_query').filter(([key, start]) =>
    !key.startsWith('entity_name.') && !key.startsWith('identifier_or_keyword.') &&
    !(key === 'property_identifier.name' && start === gap))
  for (const mark of marks) {
    if (mark[0] === 'qualified_name.dot') mark[1] = gap
    if (mark[2] > stop) mark[2] = stop
  }
  const dummy = parse(name, 'type X = T;')
  const hole = projectFull(dummy, layouts, dummy.statements[0].type)
  hole.span = [gap, gap]
  const id = Object.fromEntries(hole.fields).typeName
  id.span = [gap, gap]
  id.fields = [['escapedText', ['', '']]]
  tree.fields.find(([key]) => key === 'exprName')[1] = hole
  tree.span[1] = stop
  return { tree, marks, trace: namedTypeTrace(file, pos, stop) }
}

for (const row of driverNamespaces) {
  const { name, text, code, full, children } = row
  const file = parse(name, text)
  const compare = (entry, rule) => {
    compareDriverResult(file, entry, rule)
    assert.deepEqual(entry.shallow, { tree: { error: 'exhausted' }, trace: [], marks: [] }, text)
    rustRule(file, rule + '_shallow', entry.pos, entry.shallow.tree, entry.shallow.trace)
  }
  compare(row, 'module_declaration')
  if (code) {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  const decl = file.statements[0]
  assert.ok(ts.isModuleDeclaration(decl), text)
  const marks = typeMarks(file, sourceView(file), decl).slice(1)
  templateValue(file, row, decl, marks, typeGoals(file, decl))
  let body = decl.body
  while (body && ts.isModuleDeclaration(body)) body = body.body
  assert.equal(children.length, body ? 2 : 1, text)
  for (const child of children) {
    compare(child, child.rule)
    const block = child.rule === 'module_block'
    const target = block ? body : decl
    const index = block ? marks.findIndex(([key]) => key === 'module_block.braces') : 1
    assert.ok(index > 0 && marks[index][0].startsWith(child.rule + '.'), text)
    templateValue(file, child, target, marks.slice(index), typeGoals(file, target))
  }
}

for (const row of driverEnums) {
  const { name, text, pos, code, probe, full, shallow, members } = row
  const file = parse(name, text)
  const inner = probe ? (file.isDeclarationFile ? 'ambientProbe' : 'typeProbe') : undefined
  const context = pos ? 'asyncGenerator' : inner
  const exhausted = { tree: { error: 'exhausted' }, trace: [], marks: [] }
  compareDriverResult(file, row, 'enum_declaration', context)
  assert.deepEqual(shallow, code === 1260 || code === 1003 ? full : exhausted, text)
  rustRule(file, 'enum_declaration_shallow', pos, shallow.tree, shallow.trace, context)
  for (const entry of members) {
    compareDriverResult(file, entry, 'enum_member', inner)
    assert.deepEqual(entry.shallow, exhausted, text)
    rustRule(file, 'enum_member_shallow', entry.pos, entry.shallow.tree, entry.shallow.trace, inner)
  }
  if (code) {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    if (code === 1109) assert.deepEqual(members[0].full.tree, full.tree, text)
    continue
  }
  const view = sourceView(file)
  const list = Object.fromEntries(full.tree.fields).members
  assert.deepEqual(list.values, members.map(m => m.full.tree), text)
  if (probe) {
    const first = members[0].full.tree
    const init = Object.fromEntries(first.fields).initializer
    assert.equal(init.span[1], view.offset(text.indexOf(' .Y')), text)
    assert.equal(first.span[1], view.offset(text.indexOf(',')), text)
    assert.equal(list.values.length, 2, text)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  const outer = file.statements[0]
  const declaration = pos ? outer.body.statements[0] : outer
  assert.ok(ts.isEnumDeclaration(declaration), text)
  const marks = typeMarks(file, view, declaration).slice(1)
  templateValue(file, row, declaration, marks, typeGoals(file, declaration))
  const starts = marks.flatMap(([label], i) => label === 'enum_member.named' ? [i] : [])
  assert.equal(starts.length, members.length, text)
  for (const [i, child] of declaration.members.entries()) {
    templateValue(file, members[i], child, marks.slice(starts[i], starts[i + 1]), typeGoals(file, child))
  }
}

const parsedStatements = new Set()
for (const row of driverStatements) {
  const { name, text, pos, rule, full, shallow, outcome, code } = row
  const file = parse(name, text)
  compareDriverResult(file, row, rule)
  const short = outcome === 'miss' || outcome === 'early'
  const exhausted = { tree: { error: 'exhausted' }, trace: [], marks: [] }
  assert.deepEqual(shallow, short ? full : exhausted, text)
  rustRule(file, rule + '_shallow', pos, shallow.tree, shallow.trace)
  if (outcome === 'miss' || outcome === 'childMiss') {
    assert.deepEqual(full, { tree: null, trace: [], marks: [] }, text)
    continue
  }
  if (code) {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  const [node] = file.statements
  const marks = typeMarks(file, sourceView(file), node, undefined, 'statement').slice(1)
  assert.ok(marks[0][0].startsWith(rule + '.'), text)
  templateValue(file, row, node, marks, typeGoals(file, node))
  for (const [label] of marks) parsedStatements.add(label)
}
for (const id of ['return_statement.return', 'throw_statement.expression', 'throw_statement.line_break',
  'labelled_statement.label', 'label_identifier.name', 'with_statement.body',
  'if_statement.then', 'if_statement.else', 'expression_statement.value', 'empty_statement.semicolon']) {
  assert.ok(parsedStatements.has(id), 'Missing statement case ' + id)
}

const loopCoverage = new Map()
for (const row of driverLoops) {
  const { name, text, pos, rule, full, shallow, outcome, code } = row
  const file = parse(name, text)
  const ext = name.slice(name.indexOf('.') + 1)
  if (!loopCoverage.has(ext)) loopCoverage.set(ext, new Set())
  const seen = loopCoverage.get(ext)
  compareDriverResult(file, row, rule)
  const exhausted = { tree: { error: 'exhausted' }, trace: [], marks: [] }
  const short = outcome === 'miss' || outcome === 'early'
  assert.deepEqual(shallow, short ? full : exhausted, text)
  rustRule(file, rule + '_shallow', pos, shallow.tree, shallow.trace)
  if (outcome === 'miss' || outcome === 'empty') {
    assert.deepEqual(full, { tree: null, trace: [], marks: [] }, text)
    seen.add(rule + '.miss')
    continue
  }
  if (code) {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    seen.add(outcome)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  const [loop] = file.statements
  const labels = typeMarks(file, sourceView(file), loop, undefined, 'statement')
  const init = rule === 'for_binding' || rule === 'for_init'
  const node = init ? loop.initializer : loop
  const start = labels.findIndex(([id]) => id.startsWith(rule + '.'))
  assert.ok(start >= 0, text)
  const end = init ? labels.findIndex(([id], index) =>
    index > start && id.startsWith('for_statement.')) : labels.length
  assert.ok(start < end, text)
  const marks = labels.slice(start, end)
  templateValue(file, row, node, marks, typeGoals(file, node))
  for (const [label] of marks) seen.add(label)
  if (ts.isForOfStatement(loop) && loop.awaitModifier) seen.add('await')
}
for (const ext of ['ts', 'tsx', 'd.ts']) {
  for (const id of ['iteration_statement.while', 'iteration_statement.do', 'iteration_statement.for',
    'while_statement.loop', 'do_statement.loop', 'do_while_terminator.ordinary',
    'do_while_terminator.same_line', 'for_statement.head', 'for_statement.classic',
    'for_statement.in', 'for_statement.of', 'for_separator.explicit', 'for_init.binding',
    'for_init.expression', 'for_init.miss', 'for_binding.declaration', 'for_binding.miss',
    'iteration_statement.miss', 'early', 'late', 'await']) {
    assert.ok(loopCoverage.get(ext)?.has(id), 'Missing ' + ext + ' loop case ' + id)
  }
}

const controlCoverage = new Set()
for (const row of driverControls) {
  const { name, text, input, pos, rule, full, shallow } = row
  const file = parse(name, text)
  compareDriverResult(file, row, rule)
  const miss = input === 'x;'
  const early = miss || input === 'switch /*' || input === 'catch /*'
  assert.deepEqual(shallow, early ? full : { tree: { error: 'exhausted' }, trace: [], marks: [] }, text)
  rustRule(file, rule + '_shallow', pos, shallow.tree, shallow.trace)
  const code = input.endsWith('/*') ? 1010 : input === 'try {} ;' ? 1472 : input === 'switch (x) ;' ? 1005 : 0
  if (code) {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  if (miss) {
    assert.deepEqual(full, { tree: null, trace: [], marks: [] }, text)
    continue
  }
  const [outer] = file.statements
  const view = sourceView(file)
  const all = typeMarks(file, view, outer, undefined, 'statement')
  const index = all.findIndex(([label]) => label.startsWith(rule + '.'))
  assert.ok(index >= 0, text)
  const marks = all.slice(index)
  if (rule === 'finally_clause') {
    const token = outer.getChildren(file).at(-2)
    const node = outer.finallyBlock
    assert.equal(view.offset(token.pos), pos, text)
    assert.deepEqual(full.tree, projectFull(file, layouts, node), text)
    assert.deepEqual(full.marks, marks, text)
    compareTrace(file, full.trace.slice(0, 1), token)
    compareTrace(file, full.trace.slice(1), node)
    assert.deepEqual(full.trace.map(([goal]) => goal), ['normal', ...typeGoals(file, node)], text)
  } else {
    const node = rule === 'case_block' ? outer.caseBlock : rule === 'catch_clause' ? outer.catchClause :
      rule === 'case_clause' || rule === 'default_clause' ? outer.caseBlock.clauses[0] : outer
    templateValue(file, row, node, marks, typeGoals(file, node))
  }
  for (const [label] of marks) controlCoverage.add(label)
}
for (const id of ['case_clause.case', 'default_clause.default', 'case_block.braces', 'switch_statement.switch',
  'catch_clause.binding', 'catch_clause.bare', 'finally_clause.finally', 'try_statement.try',
  'class_declaration.class']) {
  assert.ok(controlCoverage.has(id), 'Missing control case ' + id)
}

const blockCoverage = new Set()
for (const row of driverBlocks) {
  const { name, text, input, pos, rule, full, shallow } = row
  const file = parse(name, text)
  const target = rule === 'statement' ? 'statement_deep' : rule
  const lexical = input.endsWith('/*')
  const miss = input === 'x;'
  compareDriverResult(file, row, target)
  const short = miss || input === '{/*'
  assert.deepEqual(shallow, short ? full : { tree: { error: 'exhausted' }, trace: [], marks: [] }, text)
  rustRule(file, target + '_shallow', pos, shallow.tree, shallow.trace)
  if (lexical) {
    checkFirstError(file, 1010, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  if (miss) {
    assert.deepEqual(full, emptyAccess, text)
    continue
  }
  const raw = rule === 'file'
  const outer = raw && pos === 0 ? file : file.statements[0]
  const view = sourceView(file)
  const list = raw || rule === 'statement_list'
  const item = rule === 'statement_list_item'
  const node = list ? outer.getChildren(file)[outer === file ? 0 : 1] : item ? outer.statements[0] : outer
  const expected = typeMarks(file, view, outer, undefined, raw ? 'file' : 'statement')
  const marks = expected.slice(raw || rule === 'statement' ? 0 : item ? 3 : list ? 2 : 1)
  if (list) {
    const tree = Object.fromEntries(projectFull(file, layouts, outer).fields).statements
    assert.deepEqual(full.tree, tree, text)
    assert.deepEqual(full.marks, marks, text)
    compareTrace(file, full.trace, node)
    assert.deepEqual(full.trace.map(([goal]) => goal), typeGoals(file, node), text)
  } else templateValue(file, row, node, marks, typeGoals(file, node))
  for (const [label] of marks) blockCoverage.add(label)
}
for (const id of ['file.elements', 'block.braces', 'statement_list.items', 'statement_list_item.statement',
  'statement.block', 'statement.expression', 'statement.variable', 'statement.declaration',
  'declaration.statement', 'class_declaration.class', 'interface_declaration.interface',
  'type_alias_declaration.alias', 'enum_declaration.enum']) {
  assert.ok(blockCoverage.has(id), 'Missing block case ' + id)
}

const directModuleCoverage = new Map()
const shallowModule = { tree: { error: 'exhausted' }, trace: [], marks: [] }
for (const row of driverModules) {
  const { name, text, rule, pos, outcome, early, code, shallow, full } = row
  const file = parse(name, text)
  const view = sourceView(file)
  const ext = name.slice(name.indexOf('.') + 1)
  if (!directModuleCoverage.has(ext)) directModuleCoverage.set(ext, new Set())
  const seen = directModuleCoverage.get(ext)
  compareDriverResult(file, row, rule)
  assert.deepEqual(shallow, early ? full : shallowModule, text)
  rustRule(file, rule + '_shallow', pos, shallow.tree, shallow.trace)
  if (outcome === 'miss') {
    assert.deepEqual(full, { tree: null, trace: [], marks: [] }, text)
    seen.add(rule + '.miss')
    continue
  }
  if (outcome === 'error') {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    seen.add(code)
    continue
  }
  const [stmt] = file.statements
  if (outcome === 'dot') {
    const node = stmt.moduleReference
    const end = view.offset(node.end)
    const stop = end + 1
    assert.equal(text[view.utf16(end)], '.', text)
    checkFirstError(file, code, stop, 'syntaxError')
    const fixed = parse(name, text.slice(0, node.end) + ';')
    const expected = projectFull(fixed, layouts, fixed.statements[0].moduleReference)
    assert.deepEqual(full.tree, [expected, stop], text)
    const read = scannerOracle(file, view)
    assert.deepEqual(full.trace, [pos, end].map(p => ['normal', read(p, 'normal')]), text)
    assert.deepEqual(full.marks, [
      ['module_reference.name', pos, end], ['identifier_reference.name', pos, end],
      ['module_reference.type_dot', end, stop],
    ], text)
    seen.add('module_reference.type_dot')
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  let node = stmt
  if (rule === 'assert_clause' || rule === 'module_attributes') node = stmt.attributes
  if (rule === 'module_specifier') node = stmt.moduleSpecifier
  if (rule === 'external_module_reference' || rule === 'module_reference') node = stmt.moduleReference
  assert.ok(node, text)
  const marks = typeMarks(file, view, stmt, undefined, 'statement')
  const start = marks.findIndex(([id, p]) => id.startsWith(rule + '.') && p === pos)
  assert.ok(start >= 0, rule + ' ' + text)
  const boundary = node === stmt ? -1
    : marks.findIndex(([, p], i) => i > start && p >= view.offset(node.end))
  const expected = marks.slice(start, boundary < 0 ? undefined : boundary)
  templateValue(file, row, node, expected, typeGoals(file, node))
  for (const [id] of expected) seen.add(id)
}
for (const ext of ['ts', 'tsx', 'd.ts']) {
  const seen = directModuleCoverage.get(ext)
  for (const id of [
    'assert_clause.assert', 'module_attributes.with', 'module_attributes.assert',
    'module_specifier.string', 'module_specifier.expression', 'external_module_reference.require',
    'module_reference.name', 'module_reference.dot', 'module_reference.type_dot', 'module_reference.external',
    'import_equals_declaration.type', 'import_equals_declaration.ordinary',
    'import_declaration.clause', 'import_declaration.side_effect', 'import_declaration.deferred_side_effect',
    'export_default.expression', 'export_assignment.equals', 'export_declaration.named',
    'export_declaration.namespace', 'export_declaration.star', 'import_clause.defer',
    'import_clause.ordinary', 'import_clause.type', 'import_equals_declaration.miss',
    'export_default.miss', 'module_attributes.miss', 'class_declaration.class',
    1003, 1005, 1109, 1260, 1359,
  ]) assert.ok(seen.has(id), ext + ' ' + id)
}

for (const row of driverTypeQueries) {
  const { name, text, context, code, pos, target, shallow, full } = row
  const file = parse(name, text)
  const early = target === 'miss' || target === 'early'
  assert.deepEqual(shallow, early ? full : { tree: { error: 'exhausted' }, trace: [], marks: [] }, text)
  rustRule(file, 'type_query_shallow', pos, shallow.tree, shallow.trace, context)
  compareDriverResult(file, row, 'type_query', context)
  if (code) {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.marks, full.trace], [[], []], text)
  } else if (target === 'miss') {
    assert.deepEqual(full, emptyAccess, text)
    assert.deepEqual(file.parseDiagnostics, [], text)
  } else if (target === 'hole') {
    assert.equal(context, 'typeProbe', text)
    assert.deepEqual(full, probeMissingQuery(file, row), text)
  } else {
    const clean = ['line', 'shift'].includes(target)
      ? parse(name, text.replace('\n<number>', '').replace(' << T', '')) : file
    const node = clean.statements[0].type
    assert.ok(ts.isTypeQueryNode(node), text)
    templateValue(clean, row, node, primaryTypeMarks(clean, node, 'type_query'), typeGoals(clean, node))
  }
}

for (const row of driverMappedParts) {
  const { name, text, context, rule, input, pos, code, shallow, full } = row
  const file = parse(name, text)
  const view = sourceView(file)
  assert.deepEqual(shallow, input ? { tree: { error: 'exhausted' }, trace: [], marks: [] } : emptyAccess, text)
  rustRule(file, rule + '_shallow', pos, shallow.tree, shallow.trace, context)
  compareDriverResult(file, row, rule, context)
  if (code) {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  if (!input) {
    assert.deepEqual(full, emptyAccess, text)
    continue
  }
  const mapped = file.statements[0].type
  const part = rule === 'remap' ? mapped.nameType : mapped.typeParameter
  const all = typeMarks(file, view, mapped, undefined, false, context === 'typeProbe')
  const first = all.findIndex(([id]) => id.startsWith(rule + '.'))
  assert.ok(first >= 0, text)
  const end = all.findIndex(([, start], i) => i > first && start >= view.offset(part.end))
  const marks = all.slice(first, end < 0 ? undefined : end)
  assert.equal(marks[0][1], pos, text)
  if (rule === 'remap') {
    const token = scannerOracle(file, view)(pos, 'normal')
    assert.deepEqual(full.trace[0], ['normal', token], text)
    assert.equal(Number(token.split('\t')[2]), view.offset(part.pos), text)
    templateValue(file, { pos: view.offset(part.pos), full: { ...full, trace: full.trace.slice(1) } },
      part, marks, typeGoals(file, part))
  } else templateValue(file, row, part, marks, typeGoals(file, part))
}

const typeMemberCoverage = new Map()
for (const row of driverTypeMembers) {
  const { name, text, rule, input, context, code, pos, full, shallow } = row
  const file = parse(name, text)
  const view = sourceView(file)
  const list = rule === 'type_member_list'
  const empty = list && (!input || input === '/*')
  const arrowKey = input.includes('=>')
  const key = name.slice(name.indexOf('.')) + '/' + rule
  if (!typeMemberCoverage.has(key)) typeMemberCoverage.set(key, new Set())
  const seen = typeMemberCoverage.get(key)
  compareDriverResult(file, row, rule, context)
  assert.deepEqual(shallow, empty ? full : { tree: { error: 'exhausted' }, trace: [], marks: [] }, text)
  rustRule(file, rule + '_shallow', pos, shallow.tree, shallow.trace, context)
  if (code) {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    seen.add(code)
    continue
  }
  if (input === '/*') {
    assert.equal(scannerOracle(file, view)(pos, 'normal'),
      ['error', scannerDiagnostics[1010], view.offset(text.length)].join('\t'), text)
    assert.deepEqual(full, { tree: { span: [pos, pos], values: [], trailingComma: false },
      trace: [], marks: [['type_member_list.list', pos, pos]] }, text)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  if (!list && !input) {
    assert.deepEqual(full, emptyAccess, text)
    continue
  }
  const literal = file.statements[0].type
  const node = list ? literal.getChildren(file)[1] : literal.members[0]
  assert.equal(pos, view.offset(node.pos), text)
  const projected = list ? Object.fromEntries(projectFull(file, layouts, literal).fields).members
    : projectFull(file, layouts, node)
  assert.deepEqual(full.tree, projected, text)
  compareTrace(file, full.trace, node)
  assert.deepEqual(full.trace.map(([goal]) => goal), typeGoals(file, node), text)
  if (arrowKey) {
    assert.ok(full.marks.some(([id]) => id.startsWith('block.')), text)
    continue
  }
  const marks = typeMarks(file, view, literal, undefined, false, context.endsWith('Probe'))
  const index = marks.findIndex(([id]) => id === 'type_member_list.list')
  assert.ok(index >= 0, text)
  assert.deepEqual(full.marks, marks.slice(index + (list ? 0 : 1)), text)
  for (const [id] of full.marks) seen.add(id)
}
for (const [key, seen] of typeMemberCoverage) {
  for (const id of ['type_member.modifiers', 'type_member.named', 'type_member.index',
    'type_member.accessor', 'type_member.signature', 1005, 1110]) assert.ok(seen.has(id), key + ' ' + id)
}

const primaryTypeCoverage = new Map()
for (const row of driverPrimaryTypes) {
  const { name, text, context, rule, input, pos, code, target, full, shallow } = row
  const key = name.split('.').at(-1) + '/' + rule
  if (!primaryTypeCoverage.has(key)) primaryTypeCoverage.set(key, new Set())
  const seen = primaryTypeCoverage.get(key)
  const file = parse(name, text)
  const view = sourceView(file)
  const miss = target === 'miss' || target === 'look'
  const child = rule === 'primary_type' || (rule === 'parenthesized_type' ? input.startsWith('(')
      : rule === 'tuple_type' ? !miss && (!!target || input.includes(',,') ||
        full.marks.some(([id]) => id.startsWith('tuple_element.')))
      : rule === 'mapped_type' ? !miss : input.startsWith('{'))
  const exhausted = { tree: { error: 'exhausted' }, trace: [], marks: [] }
  assert.deepEqual(shallow, child ? exhausted : full, text)
  rustRule(file, rule + '_shallow', pos, shallow.tree, shallow.trace, context)
  compareDriverResult(file, row, rule, context, target && !miss && { pending: target })
  seen.add(context)
  if (target) seen.add(target)
  if (code) {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    seen.add(code)
  } else if (miss) {
    assert.deepEqual(full, emptyAccess, text)
    if (target === 'look') {
      const at = view.offset(text.length - 2)
      const issue = scannerOracle(file, view)(at, 'normal')
      assert.equal(issue, ['error', scannerDiagnostics[1010], view.offset(text.length)].join('\t'), text)
    } else assert.deepEqual(file.parseDiagnostics, [], text)
  } else if (context === 'typeProbe' && input.startsWith('[ ,')) {
    assert.deepEqual(full, probeTupleHoles(file, row, seen), text)
  } else if (context === 'typeProbe' && input.includes('\\')) {
    const node = file.statements[0].type
    const span = view.span(node)
    assert.deepEqual(file.parseDiagnostics.map(d => [d.code, view.diagnostic(d)]), [[1260, span]], text)
    const fixed = parse(name, text.replace(input, 'number'))
    const tree = { ...projectFull(fixed, layouts, fixed.statements[0].type), span }
    const marks = ['primary_type.keyword', 'keyword_type.number'].map(id => [id, pos, span[1]])
    assert.deepEqual(full, { tree, marks, trace: [['normal', scannerOracle(file, view)(pos, 'normal')]] }, text)
    seen.add('escaped')
  } else {
    assert.deepEqual(file.parseDiagnostics, [], text)
    const node = file.statements[0].type
    const marks = primaryTypeMarks(file, node, rule)
    templateValue(file, row, node, marks, typeGoals(file, node))
    for (const [id] of marks) seen.add(id)
  }
}
for (const ext of ['ts', 'tsx']) {
  const tuple = ['tuple_element.named', 'tuple_element.unnamed', 'optional_type.question',
    'rest_type.dots', 'tuple_type.brackets', 'holes', 'missingClose', 'afterHole', 1110]
  for (const [rule, labels] of [
    ['parenthesized_type', ['miss', 'parenthesized_type.group', 'type_reference.entity', 1005]],
    ['tuple_type', ['miss', ...tuple]],
    ['mapped_type', ['miss', 'look', 'mapped_type.braces', 'mapped_type_parameter.in', 'remap.as', 'type_member_list.list', 1005, 1110]],
    ['type_literal', ['miss', 'type_literal.braces', 'type_member_list.list', 'type_member.named', 'type_member.index', 1110]],
    ['primary_type', [...tuple, 'primary_type.query', 'type_query.name', 'type_query.arguments',
      'type_reference.entity', 'type_reference.arguments', 'primary_type.import', 'primary_type.jsdoc_function',
      'import_type.plain', 'import_type.typeof', 'jsdoc_all_type.star',
      'primary_type.bang', 'primary_type.question', 'primary_type.all', 'type_predicate.this', 'asserts_predicate.name',
      'mapped_type_parameter.in', 'remap.as',
      'type_member_list.list', 'escaped', 1260, ...typeKeywords.map(label => 'keyword_type.' + label),
      ...[...typeLiterals.values(), 'negative_number', 'negative_bigint'].map(label => 'literal_type.' + label),
      ...['group', 'tuple', 'mapped', 'object', 'template', 'this_predicate', 'reference'].map(label => 'primary_type.' + label)]],
  ]) {
    const key = ext + '/' + rule
    const seen = primaryTypeCoverage.get(key)
    for (const label of ['ordinary', 'typeProbe', 1010, ...labels]) assert.ok(seen?.has(label), key + ' ' + label)
  }
}

function recoveredSeries(file, row, seen) {
  const { text, name, input, pos, rule, target } = row
  const view = sourceView(file)
  const scan = scannerOracle(file, view)
  const union = rule === 'union_type'
  const op = union ? '|' : '&'
  const count = target === 'split' ? 2 : 1
  const fixed = parse(name, 'type F = ' + (op + ' T ').repeat(count) + ';')
  assert.deepEqual(fixed.parseDiagnostics, [], text)
  const tree = projectFull(fixed, layouts, fixed.statements[0].type)
  const { types } = Object.fromEntries(tree.fields)
  const trace = []
  const marks = []
  let cursor = pos
  for (let i = 0; i < count; i++) {
    const token = scan(cursor, 'normal')
    trace.push(['normal', token])
    const [kind, start, end] = token.split('\t')
    assert.equal(kind, union ? 'bar' : 'ampersand', text)
    if (!i) tree.span[0] = Number(start)
    const from = cursor
    cursor = Number(end)
    if (target === 'call') {
      const source = text.replace('=', ' ').replace(op, '=')
      const child = recoveredCallable(parse(name, source),
        { name, text: source, input: input.slice(2), pos: cursor, target: 'recover' }, seen)
      types.values[i] = child.tree
      cursor = child.tree.span[1]
      trace.push(...child.trace)
      marks.push([rule + '.leading', from, cursor], ...child.marks)
      seen.add(child.tree.kind)
    } else {
      const ref = types.values[i]
      ref.span = [cursor, cursor]
      const id = Object.fromEntries(ref.fields).typeName
      id.span = [cursor, cursor]
      id.fields = [['escapedText', ['', '']]]
      marks.push([rule + (i ? '.more' : '.leading'), from, cursor])
    }
  }
  assert.ok(text.slice(0, view.utf16(cursor)).endsWith(input), text)
  const boundary = target === 'split' ? 'greater' : target === 'bar' ? 'bar' : 'comma'
  assert.equal(scan(cursor, 'typeDelimiter').split('\t')[0], boundary, text)
  tree.span[1] = cursor
  types.span = [pos, cursor]
  return { tree, marks, trace }
}

const driverSeriesCoverage = new Map()
for (const row of driverPrimaryRecovery) {
  const { name, text, pos, full, shallow, input } = row
  const file = parse(name, text)
  const view = sourceView(file)
  const scan = scannerOracle(file, view)
  const stop = view.offset(text.indexOf(';'))
  const dummy = parse(name, 'type X = T;')
  const hole = projectFull(dummy, layouts, dummy.statements[0].type)
  hole.span = [pos, pos]
  const id = Object.fromEntries(hole.fields).typeName
  id.span = [pos, pos]
  id.fields = [['escapedText', ['', '']]]
  const trace = []
  for (let cursor = pos; cursor < stop;) {
    const [kind, , end] = scan(cursor, 'normal').split('\t')
    const goal = ['less', 'greater'].includes(kind) ? 'typeDelimiter' : 'normal'
    assert.ok(Number(end) > cursor && Number(end) <= stop, text)
    trace.push([goal, scan(cursor, goal)])
    cursor = Number(end)
  }
  const marks = [['primary_type.reference', pos, stop]]
  if (input !== '.') {
    const angles = input.startsWith('<') || input.startsWith('.<')
    const source = angles ? text.replace(/[. ]</, 'T<') : text.replace('.', ' ')
    const fixed = parse(name, source)
    assert.deepEqual(fixed.parseDiagnostics, [], text)
    const all = typeMarks(fixed, sourceView(fixed), fixed.statements[0].type)
    const first = all.findIndex(([id]) => id === (angles ? 'type_arguments.list' : 'type_reference.entity'))
    assert.ok(first > 0, text)
    const next = angles && input.startsWith('<') ? pos : view.offset(text.indexOf('.') + 1)
    const old = all[first][1]
    for (const [label, start, end] of all.slice(first)) marks.push([label, start === old ? next : start, end])
  }
  assert.deepEqual(full, { tree: [hole, stop], trace, marks }, text)
  assert.deepEqual(shallow, { tree: { error: 'exhausted' }, trace: [], marks: [] }, text)
  rustRule(file, 'primary_type_shallow', pos, shallow.tree, shallow.trace, 'typeProbe')
  compareDriverResult(file, row, 'primary_type', 'typeProbe')
}

for (const row of driverCursorWrappers) {
  const { name, text, pos, rule, full } = row
  const file = parse(name, text)
  const view = sourceView(file)
  const scan = scannerOracle(file, view)
  const hole = view.offset(text.indexOf(' /*🍐*/'))
  const after = view.offset(text.indexOf('Y') + 1)
  const end = view.offset(text.indexOf(';'))
  const closed = ['parenthesized_type', 'tuple_type', 'mapped_type_parameter'].includes(rule)
  const [node, stop] = closed ? [full.tree, full.tree.span[1]] : full.tree
  assert.equal(stop, end, text)
  assert.equal(node.span[1], closed ? end : hole, text)
  assert.ok(full.marks.some(([label, start, finish]) =>
    label === 'primary_type.reference' && start === hole && finish === after), text)
  let cursor = pos
  for (const [goal, token] of full.trace) {
    assert.equal(token, scan(cursor, goal), text)
    cursor = Number(token.split('\t')[2])
  }
  assert.equal(cursor, end, text)
  compareDriverResult(file, row, rule, 'typeProbe')
}

for (const row of driverTypeSeries) {
  const { name, text, context, rule, input, pos, code, target, full, shallow } = row
  const key = name.split('.').at(-1) + '/' + rule
  if (!driverSeriesCoverage.has(key)) driverSeriesCoverage.set(key, new Set())
  const seen = driverSeriesCoverage.get(key)
  const file = parse(name, text)
  const exhausted = { tree: { error: 'exhausted' }, trace: [], marks: [] }
  assert.deepEqual(shallow, input === '/*' ? full : exhausted, text)
  rustRule(file, rule + '_shallow', pos, shallow.tree, shallow.trace, context)
  const recover = ['hole', 'split', 'bar', 'call'].includes(target)
  compareDriverResult(file, row, rule, context, target && !recover && { pending: target })
  seen.add(context)
  if (target) seen.add(target)
  if (code) {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    seen.add(code)
  } else if (recover) {
    assert.equal(context, 'typeProbe', text)
    assert.deepEqual(full, recoveredSeries(file, row, seen), text)
  } else {
    assert.deepEqual(file.parseDiagnostics, [], text)
    const node = file.statements[0].type
    const all = typeMarks(file, sourceView(file), node)
    const start = all.findIndex(([id]) => id.startsWith(rule + '.'))
    assert.ok(start >= 0, text)
    const marks = all.slice(start)
    templateValue(file, row, node, marks, typeGoals(file, node))
    for (const [id] of marks) seen.add(id)
    if (ts.isUnionTypeNode(node) && node.types.some(ts.isIntersectionTypeNode)) seen.add('mixed')
  }
}
for (const ext of ['ts', 'tsx']) {
  for (const rule of ['intersection_type', 'union_type']) {
    const key = ext + '/' + rule
    const seen = driverSeriesCoverage.get(key)
    const special = rule === 'union_type' ? ['mixed', 1385, 1386] : ['bar', 1387, 1388]
    for (const label of ['ordinary', 'typeProbe', 'type_reference.entity', 'tuple_type.brackets', 1010,
      'hole', 'split', 'FunctionType', 'ConstructorType', rule + '.first', rule + '.leading', rule + '.more',
      ...special]) assert.ok(seen?.has(label), key + ' ' + label)
  }
}

const driverListCoverage = new Map()
for (const row of driverParameterLists) {
  const { name, text, context, input, pos, code, full, shallow } = row
  const ext = name.split('.').at(-1)
  if (!driverListCoverage.has(ext)) driverListCoverage.set(ext, new Set())
  const seen = driverListCoverage.get(ext)
  const file = parse(name, text)
  const view = sourceView(file)
  const exhausted = { tree: { error: 'exhausted' }, trace: [], marks: [] }
  assert.deepEqual(shallow, input.startsWith('(') ? exhausted : full, text)
  rustRule(file, 'parameter_list_shallow', pos, shallow.tree, shallow.trace, context)
  compareDriverResult(file, row, 'parameter_list', context)
  const { head, headShallow, driver } = row
  const headed = driver.tree?.span ? { ...driver, marks: [
    ['parenthesized_head.parameters', pos, driver.tree.span[1]], ...driver.marks,
  ] } : driver
  assert.deepEqual(head, headed, text)
  assert.deepEqual(headShallow, exhausted, text)
  rustRule(file, 'parenthesized_head', pos, head.tree, head.trace, context)
  rustRule(file, 'parenthesized_head_shallow', pos, headShallow.tree, headShallow.trace, context)
  if (code) {
    if (context === 'typeProbe') {
      const error = scannerDiagnostics[code]
      const offset = view.offset(text.length)
      const scan = scannerOracle(file, view)
      assert.equal(scan(view.offset(text.indexOf('?') + 1), 'normal'), ['error', error, offset].join('\t'), text)
      assert.deepEqual(full.tree, { error, offset }, text)
    } else checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    seen.add(code)
  } else if (context === 'typeProbe') {
    assert.deepEqual(full, speculativeParameterList(file, row, seen), text)
  } else if (!input.startsWith('(')) {
    assert.deepEqual(file.parseDiagnostics, [], text)
    assert.deepEqual(full, emptyAccess, text)
    seen.add('miss')
  } else {
    assert.deepEqual(file.parseDiagnostics, [], text)
    const [owner] = context.endsWith('OuterAwait') ? file.statements[0].body.statements : file.statements
    const stop = view.offset(owner.getChildren(file).find(n => n.kind === k.CloseParenToken).end)
    const close = compareDelimited(file, view, owner, pos, { args: full.tree, stop, trace: full.trace })
    const expected = [['parameter_list.parameters', pos, view.offset(close.end)]]
    const flags = functions.get(context.replace(/OuterAwait$/, ''))
    for (const p of owner.parameters) {
      expected.push(...parameterMarks(file, view, p, flags, false, id => seen.add(id), true))
    }
    assert.deepEqual(full.marks, expected, text)
    seen.add(context)
    if (!owner.parameters.length) seen.add('empty')
    if (owner.parameters.hasTrailingComma) seen.add('trailing')
  }
}
for (const ext of ['ts', 'tsx']) {
  const seen = driverListCoverage.get(ext)
  for (const label of [...functions.keys(), 'ordinaryOuterAwait', 'miss', 'empty', 'trailing',
    'secondKeywords', 'parameter.this', 'binding_name.array', 'binding_name.object', 'rest_parameter.dots',
    'annotation.colon', 'optional_suffix', 'class_declaration.class', 'probeChild', 'missingClose',
    'missing.colon', 'missing.equal',
    'missing.decorator', 'missing.keyword', 'kwConst', 'kwDefault', 'kwExport', 'kwIn', ...stalledParameters,
    1003, 1005, 1010, 1109, 1138, 1390, 1433, 18009]) assert.ok(seen?.has(label), ext + ' parameter list ' + label)
}

const driverArrowCoverage = new Map()
for (const row of driverArrows) {
  const { name, text, context, pos, code, full, shallow } = row
  const ext = name.split('.').at(-1)
  if (!driverArrowCoverage.has(ext)) driverArrowCoverage.set(ext, new Set())
  const seen = driverArrowCoverage.get(ext)
  const file = parse(name, text)
  assert.deepEqual(shallow, { tree: { error: 'exhausted' }, trace: [], marks: [] }, text)
  rustRule(file, 'arrow_function_shallow', pos, shallow.tree, shallow.trace, context)
  if (code) {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    seen.add(code)
  } else {
    assert.deepEqual(file.parseDiagnostics, [], text)
    const node = file.statements[0].body.statements[0].expression
    const view = sourceView(file)
    assert.equal(view.offset(node.pos), pos, text)
    assert.equal(node.flags & (YieldContext | AwaitContext), functions.get(context), text)
    if (ts.isArrowFunction(node)) {
      assert.deepEqual(full.tree, projectFull(file, layouts, node), text)
      compareTrace(file, full.trace, node)
      assert.deepEqual(full.trace.map(([goal]) => goal), typeGoals(file, node), text)
      const marks = typeMarks(file, view, node, undefined, 'assignment').slice(1)
      assert.deepEqual(full.marks, marks, text)
      seen.add(context + '.' + marks[0][0])
      if (node.parameters.some(p => p.type)) seen.add('typed')
      if (node.typeParameters?.some(p => p.expression)) seen.add('expressionConstraint')
      if (node.typeParameters?.some(p => p.modifiers?.some(m => m.kind === k.InKeyword))) seen.add('variance')
      if (ts.isArrowFunction(node.body)) seen.add('nested')
      if (node.parameters.hasTrailingComma) seen.add('trailing')
      if (!node.parameters.length) seen.add('empty')
      if (marks.some(([id]) => id === 'class_declaration.class')) {
        seen.add(ts.isBlock(node.body) ? 'class_declaration.class' : 'initializer.class_declaration.class')
      }
    } else {
      assert.deepEqual(full, emptyAccess, text)
      seen.add(ts.isCallExpression(node) ? 'asyncRollback' : 'rollback')
    }
  }
  compareDriverResult(file, row, 'arrow_function', context)
}
for (const ext of ['ts', 'tsx']) {
  const expected = new Set([1005, 1010, 1109, 'rollback', 'asyncRollback', 'empty', 'nested', 'trailing',
    'expressionConstraint', 'variance', 'typed', 'class_declaration.class', 'initializer.class_declaration.class'])
  for (const context of functions.keys()) {
    expected.add(context + '.arrow_function.parenthesized')
    expected.add(context + '.arrow_function.async_parenthesized')
    expected.add(context + '.arrow_function.generic')
    expected.add(context + '.arrow_function.async_generic')
  }
  assert.deepEqual(driverArrowCoverage.get(ext), expected, ext)
}

function optionalStep(file, node) {
  const tree = projectFull(file, layouts, node)
  assert.ok(tree.flags.optionalChain, file.text)
  const fields = Object.fromEntries(tree.fields)
  const stop = tree.span[1]
  if (ts.isCallExpression(node)) return ['call', fields.typeArguments, fields.arguments, stop]
  if (ts.isTaggedTemplateExpression(node)) return ['tagged', fields.typeArguments, fields.template, stop]
  if (ts.isPropertyAccessExpression(node)) return ['property', null, fields.name, stop]
  if (ts.isElementAccessExpression(node)) return ['element', null, fields.argumentExpression, stop]
  assert.ok(ts.isNonNullExpression(node), file.text)
  return ['nonNull', null, null, stop]
}

function optionalParts(file) {
  const node = file.statements[0].body.statements[0].expression
  const { parts } = memberPath(node)
  const first = parts[0]
  assert.ok(first.questionDotToken, file.text)
  const question = projectFull(file, layouts, first.questionDotToken)
  const steps = [optionalStep(file, first)]
  for (let i = 1; i < parts.length && implicitBase(parts[i]) === parts[i - 1]; i++) {
    steps.push(optionalStep(file, parts[i]))
  }
  return { question, steps, stop: steps.at(-1)[3] }
}

function optionalSlice(trace, marks, tree, stop) {
  return {
    tree,
    trace: trace.slice(1).filter(([, token]) => Number(token.split('\t')[2]) <= stop),
    marks: marks.slice(1).filter(([, start]) => start < stop),
  }
}

function compareOptional(file, row, seen) {
  const { name, input, context, code, full, chain, text } = row
  const { suffix } = chain
  const active = input.startsWith('g?.')
  const exhausted = { tree: { error: 'exhausted' }, trace: [], marks: [] }
  assert.equal(!!suffix, active, text)
  if (active && !code) {
    const tree = optionalParts(file)
    const index = full.marks.findIndex(([id]) => id === 'left_hand_side.optional')
    assert.ok(index >= 0, text)
    assert.deepEqual(full.marks[index], ['left_hand_side.optional', chain.pos, tree.stop], text)
    assert.deepEqual(chain.full, optionalSlice(full.trace, full.marks.slice(index), tree, tree.stop), text)
    assert.equal(suffix.pos, tree.question.span[1], text)
    const [first] = tree.steps
    assert.deepEqual(suffix.full, optionalSlice(chain.full.trace, chain.full.marks, first, first[3]), text)
    for (const [id] of chain.full.marks) {
      if (id.startsWith('optional_chain.') || id.startsWith('optional_suffix.')) seen.add(id)
    }
    seen.add(input === 'g?.(x => {})' ? 'chain.block' : 'chain.hit')
  } else {
    assert.deepEqual(chain.full, active || input === 'g /*' ? full : emptyAccess, text)
    if (active && input === 'g?.a!.#x') {
      const fixed = parse(name, text.replace('#x', 'xx'))
      const [first] = optionalParts(fixed).steps
      assert.deepEqual(suffix.full, {
        tree: first,
        trace: [['normal', scannerOracle(file, sourceView(file))(suffix.pos, 'normal')]],
        marks: ['optional_suffix.property', 'property_access.name', 'property_identifier.name']
          .map(id => [id, suffix.pos, first[3]]),
      }, text)
    } else if (active) assert.deepEqual(suffix.full, full, text)
    seen.add(active ? 'chain.rejected' : chain.full.tree ? 'chain.lexical' : 'chain.miss')
  }
  compareDriverResult(file, chain, 'optional_chain', context)
  assert.deepEqual(chain.shallow, active ? exhausted : chain.full, text)
  rustRule(file, 'optional_chain_shallow', chain.pos, chain.shallow.tree, chain.shallow.trace, context)
  if (suffix) {
    compareDriverResult(file, suffix, 'optional_suffix', context)
    assert.deepEqual(suffix.shallow, exhausted, text)
    rustRule(file, 'optional_suffix_shallow', suffix.pos, suffix.shallow.tree, suffix.shallow.trace, context)
  }
}

const memberCoverage = new Map()
for (const row of driverMembers) {
  const { name, text, context, pos, rule, input, code, full, chain } = row
  const key = [name.split('.').at(-1), context, rule].join('/')
  if (!memberCoverage.has(key)) memberCoverage.set(key, new Set())
  const seen = memberCoverage.get(key)
  const file = parse(name, text)
  const member = rule === 'member_expression'
  let failure
  if (code) {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    seen.add(code)
  } else {
    assert.deepEqual(file.parseDiagnostics, [], text)
    const view = sourceView(file)
    let node = file.statements[0].body.statements[0].expression
    while (ts.isBinaryExpression(node)) node = node.left
    if (member && (ts.isCallExpression(node) || node.questionDotToken)) node = node.expression
    assert.equal(view.offset(node.pos), pos, text)
    if (ts.isPrefixUnaryExpression(node)) {
      assert.deepEqual(full, emptyAccess, text)
      seen.add('miss')
    } else {
      assert.deepEqual(full.tree, projectFull(file, layouts, node), text)
      compareTrace(file, full.trace, node)
      compareExpressionShape(file, node, full.trace, full.marks, member)
      const { base } = memberPath(node)
      const label = member ? 'primary' : base.kind === k.SuperKeyword ? 'super' :
        base.kind === k.ImportKeyword ? 'import' : ts.isMetaProperty(base) ? 'import_meta' : 'primary'
      assert.deepEqual(full.marks[0], [rule + '.' + label, pos, view.offset(base.end)], text)
      failure = memberFailure(file, node)
      if (!failure && full.marks.some(([id]) => id === rule + '.instantiation')) seen.add('instantiation')
      if (input === 'g<number>+x') {
        assert.equal(full.trace.length, 1, text)
        assert.equal(full.tree.kind, 'Identifier', text)
        seen.add('rollback')
      }
      seen.add(driverStatus(failure, full.marks))
    }
  }
  compareDriverResult(file, row, rule, context, failure)
  if (chain) compareOptional(file, row, seen)
}
for (const ext of ['ts', 'tsx']) {
  for (const [context, flags] of functions) {
    for (const rule of ['member_expression', 'left_hand_side']) {
      const key = [ext, context, rule].join('/')
      const expected = new Set([1003, 1010, 1011, 1110, 1477, 'miss', 'hit', 'group',
        'instantiation', 'rollback'])
      if (rule === 'left_hand_side') {
        for (const id of [1005, 18030, 'chain.miss', 'chain.hit', 'chain.block', 'chain.rejected',
          'chain.lexical', 'optional_chain.start', 'optional_chain.non_null', 'optional_chain.property',
          'optional_chain.element', 'optional_chain.call', 'optional_chain.tagged', 'optional_suffix.property',
          'optional_suffix.element', 'optional_suffix.call', 'optional_suffix.tagged',
          'optional_suffix.generic_call', 'optional_suffix.generic_tagged']) expected.add(id)
      }
      if (flags & YieldContext) {
        expected.add(1005)
        expected.add('exhausted')
      }
      assert.deepEqual(memberCoverage.get(key), expected, key)
    }
  }
}

const jsxEntries = new Map([['ts', new Set()], ['tsx', new Set()]])
for (const row of driverJsx) {
  const { name, text, context, pos, rule, input, code, full, baseline, shallow } = row
  const file = parse(name, text)
  const dialect = name.split('.').at(-1)
  const exhausted = { tree: { error: 'exhausted' }, trace: [], marks: [] }
  compareDriverResult(file, row, rule, context)
  rustRule(file, rule + '_shallow', pos, shallow.tree, shallow.trace, context)
  if (dialect === 'ts') {
    assert.deepEqual(full, emptyAccess, text)
    assert.deepEqual(shallow, emptyAccess, text)
    jsxEntries.get(dialect).add(rule)
    continue
  }
  if (!baseline) {
    assert.deepEqual(shallow, exhausted, text)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    if (code) checkFirstError(file, code, full.tree.offset, full.tree.error)
    else {
      assert.equal(input, '<C><B></A>')
      assert.deepEqual(full.tree, { error: 'syntaxError', offset: pos + 8 })
      assert.ok(file.parseDiagnostics.some(d => d.code === 17002 &&
        sourceView(file).offset(d.start) === full.tree.offset), text)
    }
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  const root = file.statements[0].declarationList.declarations[0].initializer
  assert.deepEqual(baseline.tree, projectFull(file, layouts, root), text)
  compareTrace(file, baseline.trace, root)
  assert.deepEqual(baseline.trace.map(([goal]) => goal), typeGoals(file, root), text)
  assert.deepEqual(baseline.marks, typeMarks(file, sourceView(file), root, undefined, 'assignment'), text)
  const attrs = root.attributes
  const fields = {
    jsx_element: root,
    jsx_fragment: root,
    jsx_opening_element: root.openingElement,
    jsx_self_closing_element: root,
    jsx_attributes: attrs,
    jsx_attribute: attrs?.properties[0],
    jsx_attribute_value: attrs?.properties[0]?.initializer,
    jsx_spread_attribute: attrs?.properties[0],
    jsx_child: root.children?.[0],
    jsx_expression: root.children?.[0],
    jsx_spread_child: root.children?.[0],
  }
  const end = pos + Buffer.byteLength(input)
  const expected = rule === 'jsx_children'
    ? { span: [pos, end], values: root.children.map(n => projectFull(file, layouts, n)), trailingComma: false }
    : projectFull(file, layouts, fields[rule])
  assert.deepEqual(full.tree, expected, text)
  const trace = baseline.trace.filter(([, token]) => {
    const [, start, stop] = token.split('\t')
    return Number(start) >= pos && Number(stop) <= end
  })
  assert.deepEqual(full.trace, trace, text)
  const self = rule === 'jsx_self_closing_element'
  const startRule = self ? 'jsx_opening_element' : rule
  const index = baseline.marks.findIndex(([id, from]) => id.startsWith(startRule + '.') && from === pos)
  assert.ok(index >= 0, text)
  const marks = baseline.marks.slice(index).filter(([, from, to]) => from >= pos && to <= end)
  if (self) marks.unshift(['jsx_self_closing_element.tag', pos, end])
  assert.deepEqual(full.marks, marks, text)
  const leaf = (rule === 'jsx_child' && ts.isJsxText(fields[rule])) ||
    (rule === 'jsx_attribute_value' && ts.isStringLiteral(fields[rule]))
  assert.deepEqual(shallow, leaf ? full : exhausted, text)
  jsxEntries.get(dialect).add(rule)
}
for (const [dialect, rules] of jsxEntries) {
  assert.deepEqual(rules, new Set(['jsx_element', 'jsx_fragment', 'jsx_opening_element',
    'jsx_self_closing_element', 'jsx_attributes', 'jsx_attribute', 'jsx_attribute_value',
    'jsx_spread_attribute', 'jsx_child', 'jsx_expression', 'jsx_spread_child', 'jsx_children']), dialect)
}

function unaryFailure(file, node) {
  if (ts.isBinaryExpression(node)) {
    const left = unaryFailure(file, node.left)
    if (left) return left
    return unaryFailure(file, node.right)
  }
  if (ts.isAsExpression(node) || ts.isSatisfiesExpression(node) || ts.isTypeAssertionExpression(node)) {
    return unaryFailure(file, node.expression)
  }
  if (jsxRoot(node)) return undefined
  if (ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) return unaryFailure(file, node.operand)
  if (ts.isAwaitExpression(node) || ts.isTypeOfExpression(node) ||
      ts.isVoidExpression(node) || ts.isDeleteExpression(node)) return unaryFailure(file, node.expression)
  return memberFailure(file, node)
}

function unaryShape(file, node, rule, full) {
  const view = sourceView(file)
  assert.deepEqual(full.tree, projectFull(file, layouts, node), file.text)
  compareTrace(file, full.trace, node)
  if (ts.isAsExpression(node) || ts.isSatisfiesExpression(node)) {
    compareExpressionShape(file, node, full.trace, full.marks)
    return
  }
  if (ts.isTypeAssertionExpression(node) || (ts.isBinaryExpression(node) && ts.isTypeAssertionExpression(node.right))) {
    const marks = [...full.marks]
    if (rule === 'type_assertion') {
      assert.deepEqual(marks[0], ['type_assertion.angle', view.offset(node.pos), view.offset(node.end)], file.text)
      marks.unshift(['unary_expression.assertion', view.offset(node.pos), view.offset(node.end)])
    }
    compareExpressionShape(file, node, full.trace, marks)
    return
  }
  const expected = []
  const range = (id, from, to) => expected.push([id, view.offset(from), view.offset(to)])
  const jsx = n => jsxMarks(file, n, range, assert.fail, assert.fail)
  const root = lowerLevels.includes(rule) || upperLevels.includes(rule) ||
    rule === 'exponentiation_expression' ? rule : false
  parameterExpression(view, node, root, jsx, expected)
  if (rule === 'update_expression' || rule === 'await_expression') expected.shift()
  assert.deepEqual(full.marks, expected, file.text)
  assert.deepEqual(full.trace.map(([goal]) => goal), typeGoals(file, node), file.text)
}

const unaryCoverage = new Map()
for (const row of driverUnaries) {
  const { name, text, context, pos, rule, input, code, full, shallow, noIn } = row
  const key = [name.split('.').at(-1), context, rule].join('/')
  if (!unaryCoverage.has(key)) unaryCoverage.set(key, new Set())
  const seen = unaryCoverage.get(key)
  const file = parse(name, text)
  const disabled = rule === 'type_assertion' && file.scriptKind === ts.ScriptKind.TSX
  let failure
  if (disabled) {
    if (code) checkFirstError(file, code, sourceView(file).offset(text.length), scannerDiagnostics[code])
    else assert.deepEqual(file.parseDiagnostics, [], text)
    assert.deepEqual(full, emptyAccess, text)
    seen.add('disabled')
  } else if (code) {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    seen.add(code)
  } else {
    assert.deepEqual(file.parseDiagnostics, [], text)
    const statement = file.statements[0].body.statements[0]
    if (noIn) assert.ok(ts.isForInStatement(statement), text)
    const node = noIn ? statement.initializer : statement.expression
    if (!node || (rule === 'await_expression' && !ts.isAwaitExpression(node)) ||
        (rule === 'type_assertion' && !ts.isTypeAssertionExpression(node))) {
      assert.deepEqual(full, emptyAccess, text)
      seen.add('miss')
    } else {
      assert.equal(sourceView(file).offset(node.pos), pos, text)
      unaryShape(file, node, rule, full)
      failure = unaryFailure(file, node)
      for (const [id] of full.marks) {
        if (id === 'jsx_element.tag' || id === 'jsx_fragment.fragment' ||
            id === 'unary_expression.jsx' || id === 'update_expression.jsx') seen.add(id)
      }
      if (!failure && input.includes('g(')) seen.add('call')
      seen.add(noIn ? 'noIn' : failure?.pending ?? 'hit')
    }
  }
  compareDriverResult(file, row, rule, noIn ? context + 'NoIn' : context, failure)
  if (shallow) {
    const expected = disabled ? emptyAccess : { tree: { error: 'exhausted' }, trace: [], marks: [] }
    assert.deepEqual(shallow, expected, text)
    rustRule(file, rule + '_shallow', pos, shallow.tree, shallow.trace, context)
    seen.add(disabled ? 'shallow.miss' : 'exhausted')
  }
}
for (const ext of ['ts', 'tsx']) {
  for (const [context, flags] of functions) {
    for (const rule of ['update_expression', 'await_expression', 'unary_expression', 'type_assertion',
      'exponentiation_expression', ...lowerLevels, ...upperLevels]) {
      const expected = new Set([1010, 'miss', 'exhausted'])
      if (rule !== 'await_expression' || flags & AwaitContext) expected.add(1109)
      if (rule === 'type_assertion') {
        if (ext === 'tsx') {
          expected.clear()
          expected.add('disabled')
          expected.add('shallow.miss')
        } else expected.add('hit')
      } else {
        expected.add('hit')
        expected.add('call')
      }
      if (rule === 'update_expression' && ext === 'tsx') expected.add(2657)
      if (ext === 'tsx' && ['update_expression', 'unary_expression', 'exponentiation_expression'].includes(rule)) {
        expected.add('jsx_fragment.fragment')
        expected.add('update_expression.jsx')
        if (rule !== 'exponentiation_expression') expected.add('jsx_element.tag')
        if (rule === 'unary_expression') expected.add('unary_expression.jsx')
      }
      if (rule === 'exponentiation_expression') {
        expected.add(17006)
        if (ext === 'ts') expected.add(17007)
      }
      if (rule === 'relational') {
        for (const label of ['noIn', 1110, 1260]) expected.add(label)
      }
      const key = [ext, context, rule].join('/')
      assert.deepEqual(unaryCoverage.get(key), expected, key)
    }
  }
}

const conditionalCoverage = new Map()
for (const row of driverConditionals) {
  const { name, text, context, pos, input, code, full, shallow, noIn } = row
  const key = [name.split('.').at(-1), context].join('/')
  if (!conditionalCoverage.has(key)) conditionalCoverage.set(key, new Set())
  const seen = conditionalCoverage.get(key)
  const file = parse(name, text)
  const scope = noIn ? context + 'NoIn' : context
  assert.deepEqual(shallow, { tree: { error: 'exhausted' }, trace: [], marks: [] }, text)
  rustRule(file, 'conditional_expression_shallow', pos, shallow.tree, shallow.trace, scope)
  let failure
  if (code) {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    if (input === 'x ? yield') seen.add('missingColon')
    seen.add(code)
  } else {
    assert.deepEqual(file.parseDiagnostics, [], text)
    const statement = file.statements[0].body.statements[0]
    if (noIn) assert.ok(ts.isForStatement(statement), text)
    const node = noIn ? statement.initializer : statement.expression
    if (!input) {
      assert.equal(node, undefined, text)
      assert.deepEqual(full, emptyAccess, text)
      seen.add('miss')
    } else {
      const view = sourceView(file)
      assert.equal(view.offset(node.pos), pos, text)
      assert.deepEqual(full.tree, projectFull(file, layouts, node), text)
      compareTrace(file, full.trace, node)
      assert.deepEqual(full.trace.map(([goal]) => goal), typeGoals(file, node), text)
      assert.deepEqual(full.marks, parameterExpression(view, node, true).slice(1), text)
      const ternary = ts.isConditionalExpression(node)
      failure = unaryFailure(file, ternary ? node.condition : node)
      if (failure) seen.add('test.' + failure.pending)
      else if (!ternary) seen.add('binary')
      else {
        if (ts.isCallExpression(node.condition) && node.condition.arguments.some(ts.isParenthesizedExpression)) {
          seen.add('test.group')
        }
        if (noIn) {
          const flag = ts.NodeFlags.DisallowInContext
          assert.equal(node.whenTrue.flags & flag, 0, text)
          assert.equal(node.whenFalse.flags & flag, flag, text)
          seen.add('noIn')
        }
        for (const arm of ['whenTrue', 'whenFalse']) {
          const value = driverAssignmentFailure(file, node[arm], 63)
          if (!value && ts.isParenthesizedExpression(node[arm])) seen.add(arm + '.group')
          if (!value) continue
          failure = value
          seen.add(arm + '.' + (value.pending ?? value.error))
          break
        }
        if (!failure) seen.add(noIn ? 'noIn.hit' : 'ternary')
      }
    }
  }
  compareDriverResult(file, row, 'conditional_expression', scope, failure)
}
for (const ext of ['ts', 'tsx']) {
  for (const [context, flags] of functions) {
    const expected = new Set(['miss', 'binary', 'ternary', 'test.group',
      'whenTrue.group', 'whenFalse.group', 'noIn', 'noIn.hit', 1005, 1010, 1109])
    if (flags & YieldContext) {
      for (const label of ['missingColon', 'whenTrue.exhausted', 'whenFalse.exhausted']) expected.add(label)
    }
    const key = [ext, context].join('/')
    assert.deepEqual(conditionalCoverage.get(key), expected, key)
  }
}

function primaryBranch(node) {
  if (ts.isParenthesizedExpression(node)) return 'group'
  if (ts.isArrayLiteralExpression(node)) return 'array'
  if (ts.isObjectLiteralExpression(node)) return 'object'
  if (ts.isTemplateExpression(node) || ts.isNoSubstitutionTemplateLiteral(node)) return 'template'
  if (ts.isMetaProperty(node)) return 'new_target'
  if (ts.isNewExpression(node)) return 'new'
  if (ts.isClassExpression(node)) return 'class'
  if (ts.isFunctionExpression(node)) return 'function'
  if (node.kind === k.ThisKeyword) return 'this'
  if (node.kind === k.SuperKeyword) return 'super'
  if (ts.isPrivateIdentifier(node)) return 'private'
  if (ts.isIdentifier(node)) return 'name'
  if ([...literalKinds.values()].includes(node.kind)) return 'literal'
  return 'miss'
}

function primaryFailure(file, node, branch) {
  if (branch === 'object') return commaFailure(file, node.properties, false)
  if (branch === 'new') return memberFailure(file, node.expression, 63) ??
    (node.arguments && commaFailure(file, node.arguments, true))
  if (branch === 'group') return driverExpressionFailure(file, node.expression, 63)
  if (branch === 'array') {
    for (const item of node.elements) {
      if (ts.isOmittedExpression(item)) continue
      const value = ts.isSpreadElement(item) ? item.expression : item
      const failure = driverAssignmentFailure(file, value)
      if (failure) return failure
    }
  }
  if (ts.isTemplateExpression(node)) {
    for (const span of node.templateSpans) {
      const failure = driverExpressionFailure(file, span.expression, 61)
      if (failure) return failure
    }
  }
}

function primaryMarks(file, view, node, branch, marks) {
  const pos = view.offset(node.pos)
  const end = view.offset(node.end)
  const outer = ['primary_expression.' + branch, pos, end]
  assert.deepEqual(marks[0], outer, file.text)
  if (branch === 'super') {
    assert.deepEqual(marks, [outer, ['super_keyword.token', pos, end]], file.text)
  } else if (branch === 'new_target') {
    const name = view.offset(node.name.pos)
    assert.equal(node.keywordToken, k.NewKeyword, file.text)
    assert.deepEqual(marks, [outer, ['meta_property.new', pos, end], ['identifier_or_keyword.name', name, end],
      ['property_identifier.name', name, end]], file.text)
  } else if (branch === 'new') {
    const split = view.offset(node.typeArguments ? typeEnd(file, node) : node.expression.end)
    const expected = [['new_expression.constructor', pos, split]]
    if (node.arguments) expected.push(['new_expression.arguments', split, end])
    assert.deepEqual(marks.filter(([id]) => id.startsWith('new_expression.')), expected, file.text)
  } else if (branch === 'object' || branch === 'array') {
    const array = branch === 'array'
    const list = array ? node.elements : node.properties
    const listId = array ? 'array_elements.list' : 'property_list.list'
    assert.deepEqual(marks.slice(1, 3), [[array ? 'array_literal.brackets' : 'object_literal.braces', pos, end],
      [listId, view.offset(list.pos), view.offset(list.end)]], file.text)
  } else if (ts.isNoSubstitutionTemplateLiteral(node)) {
    assert.deepEqual(marks, [outer, ['template_expression.literal', pos, end]], file.text)
  } else if (branch === 'function') {
    assert.deepEqual(marks.slice(1), typeMarks(file, view, node, undefined, 'function'), file.text)
  } else if (branch === 'class') {
    assert.deepEqual(marks.slice(1), typeMarks(file, view, node, undefined, 'classDefinition'), file.text)
  } else {
    assert.deepEqual(marks, parameterExpression(view, node, 'lhs').slice(1), file.text)
  }
}

const directFunctionCoverage = new Map()
for (const row of driverFunctions) {
  const { name, text, pos, rule, context, full, shallow, outcome, code } = row
  const file = parse(name, text)
  const ext = name.slice(name.indexOf('.') + 1)
  if (!directFunctionCoverage.has(ext)) directFunctionCoverage.set(ext, new Set())
  const seen = directFunctionCoverage.get(ext)
  compareDriverResult(file, row, rule, context)
  const exhausted = { tree: { error: 'exhausted' }, trace: [], marks: [] }
  assert.deepEqual(shallow, ['miss', 'early'].includes(outcome) ? full : exhausted, text)
  rustRule(file, rule + '_shallow', pos, shallow.tree, shallow.trace, context)
  if (outcome === 'miss') {
    assert.deepEqual(full, { tree: null, trace: [], marks: [] }, text)
    seen.add(rule + '.miss')
    continue
  }
  if (code) {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    seen.add(code)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  const [stmt] = file.statements
  const expr = rule === 'function_expression'
  const node = expr ? stmt.declarationList.declarations[0].initializer : stmt
  assert.ok(expr ? ts.isFunctionExpression(node) : ts.isFunctionDeclaration(node), text)
  const view = sourceView(file)
  const expected = typeMarks(file, view, node, undefined, 'function')
  assert.deepEqual(full.marks, expected, text)
  for (const [label] of expected) seen.add(label)
  if (expected.some(([id]) => id === 'class_declaration.class')) seen.add(rule + '.classBody')
  const tree = projectFull(file, layouts, node)
  const pre = []
  if (!expr && node.modifiers) {
    const [, keyword] = node.getChildren(file)
    assert.equal(keyword.kind, k.FunctionKeyword, text)
    assert.equal(view.offset(keyword.pos), pos, text)
    tree.span[0] = view.offset(keyword.getStart(file))
    assert.equal(tree.fields[0][0], 'modifiers')
    tree.fields[0][1] = null
    const read = scannerOracle(file, view)
    for (const item of node.modifiers) pre.push(['normal', read(view.offset(item.pos), 'normal')])
  } else assert.equal(view.offset(node.pos), pos, text)
  assert.deepEqual(full.tree, tree, text)
  compareTrace(file, pre.concat(full.trace), node)
  assert.deepEqual(full.trace.map(([goal]) => goal), typeGoals(file, node).slice(pre.length), text)
}
for (const ext of ['ts', 'tsx', 'd.ts']) {
  const seen = directFunctionCoverage.get(ext)
  for (const rule of ['function_expression', 'function_declaration']) {
    for (const label of ['ordinary', 'generator', 'async', 'async_generator', 'miss', 'classBody']) {
      assert.ok(seen.has(rule + '.' + label), ext + ' ' + rule + ' ' + label)
    }
  }
  for (const id of [1003, 1005, 1010, 1260, 2809, 'function_body.block', 'terminator.explicit',
    'automatic_semicolon.line_break', 'parameter_list.parameters', 'signature_return.colon']) {
    assert.ok(seen.has(id), ext + ' function ' + id)
  }
}

const primaryCoverage = new Map()
const primaryMiss = { tree: null, trace: [], marks: [] }
for (const row of driverPrimaries) {
  const { name, text, context, pos, code, input, full, direct, shallow } = row
  const file = parse(name, text)
  const key = [name.split('.').at(-1), context].join('/')
  if (!primaryCoverage.has(key)) primaryCoverage.set(key, new Set())
  const seen = primaryCoverage.get(key)
  let failure
  let branch
  if (code) {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    seen.add(code)
  } else {
    assert.deepEqual(file.parseDiagnostics, [], text)
    const view = sourceView(file)
    const expr = file.statements[0].body.statements[0].expression
    const node = ts.isPropertyAccessExpression(expr) ? expr.expression : ts.isBinaryExpression(expr) ? expr.left : expr
    assert.equal(pos, view.offset(node.pos), text)
    branch = primaryBranch(node)
    if (branch === 'miss') {
      assert.ok(ts.isPrefixUnaryExpression(node) || ts.isAwaitExpression(node) || ts.isYieldExpression(node), text)
      assert.deepEqual(full, primaryMiss, text)
    } else {
      assert.deepEqual(full.tree, projectFull(file, layouts, node), text)
      compareTrace(file, full.trace, node)
      const goals = ts.isNoSubstitutionTemplateLiteral(node) ? ['templateStart'] : typeGoals(file, node)
      if (ts.isNewExpression(node) && node.typeArguments) goals[goals.lastIndexOf('typeDelimiter')] = 'normal'
      assert.deepEqual(full.trace.map(([goal]) => goal), goals, text)
      primaryMarks(file, view, node, branch, full.marks)
      failure = primaryFailure(file, node, branch)
    }
    seen.add(branch + '.' + (failure?.pending ?? failure?.error ?? 'done'))
    if (!failure && full.marks.slice(1).some(([id]) => id === 'primary_expression.group')) {
      seen.add(branch + '.nested')
    }
  }
  compareDriverResult(file, row, 'primary_expression', context, failure)
  if (shallow) {
    const expected = code ? full : { tree: { error: 'exhausted' }, trace: [], marks: [] }
    assert.deepEqual(shallow, expected, text)
    rustRule(file, 'primary_expression_shallow', pos, shallow.tree, shallow.trace, context)
    seen.add(code ? 'shallow.lexical' : 'shallow.exhausted')
  }
  for (const part of direct) {
    assert.equal(part.pos, pos, text)
    const active = part.rule === 'new_expression' ? branch === 'new' : branch === 'object'
    const expected = code && input !== 'new.' ? full : active ? { ...full, marks: full.marks.slice(1) } : primaryMiss
    assert.deepEqual(part.full, expected, text)
    compareDriverResult(file, part, part.rule, context, expected === primaryMiss ? null : failure)
    seen.add(part.rule + (expected === primaryMiss ? '.miss' : failure ? '.pending' : code ? '.error' : '.hit'))
  }
}
for (const ext of ['ts', 'tsx']) {
  for (const [context, flags] of functions) {
    const expected = new Set([1003, 1010, 1109, 1209, 1488, 'miss.done', 'literal.done', 'this.done',
      'private.done', 'name.done', 'super.done', 'template.done', 'new_target.done', 'group.done',
      'array.done', 'group.nested', 'array.nested', 'template.nested',
      'new.done', 'new.nested',
      'new_expression.hit',
      'object.nested', 'object.done', 'object_literal.hit',
      'class.done', 'function.done',
      'shallow.lexical', 'shallow.exhausted'])
    for (const rule of ['new_expression', 'object_literal']) {
      for (const label of ['miss', 'error']) expected.add(rule + '.' + label)
    }
    if (flags & YieldContext) {
      for (const label of [1005, 'group.exhausted']) expected.add(label)
    }
    const key = [ext, context].join('/')
    assert.deepEqual(primaryCoverage.get(key), expected, key)
  }
}

function bindingFailure(file, item, depth) {
  if (ts.isOmittedExpression(item)) return null
  const key = item.propertyName
  if (key && ts.isComputedPropertyName(key)) {
    const failure = driverExpressionFailure(file, key.expression, depth - 3)
    if (failure) return failure
  }
  if (!ts.isIdentifier(item.name)) {
    const failure = patternFailure(file, item.name, depth - 2)
    if (failure) return failure
  }
  return item.initializer ? driverAssignmentFailure(file, item.initializer, depth - 2) : null
}

function patternFailure(file, node, depth) {
  const short = ts.isObjectBindingPattern(node) && node.elements.length &&
    !node.elements.hasTrailingComma && node.elements.every(item => !item.propertyName && !item.initializer)
  if (depth < (short ? 3 : 4)) return { error: 'exhausted' }
  for (const item of node.elements) {
    const failure = bindingFailure(file, item, depth - 1)
    if (failure) return failure
  }
  return null
}

function compareBindingDefaults(file, view, node, marks, seen) {
  for (const item of ts.isBindingElement(node) ? [node] : node.elements) {
    if (ts.isOmittedExpression(item)) continue
    if (!ts.isIdentifier(item.name)) compareBindingDefaults(file, view, item.name, marks, seen)
    const value = item.initializer
    if (!value) continue
    const pos = view.offset(item.name.end)
    const start = marks.findIndex(([id, p]) => id === 'initializer.equal' && p === pos)
    assert.ok(start >= 0, file.text)
    const expected = [['initializer.equal', pos, view.offset(value.end)]]
    expected.push(...parameterExpression(view, value, true))
    assert.deepEqual(marks.slice(start, start + expected.length), expected, file.text)
    if (ts.isYieldExpression(value)) seen.add('yield')
    else if (ts.isArrowFunction(value)) seen.add('arrow')
    else if (ts.isParenthesizedExpression(value)) seen.add('group')
    else if (ts.isBinaryExpression(value) && ts.isAssignmentOperator(value.operatorToken.kind)) seen.add('assignment')
    else seen.add('initializer')
  }
}

function compareBinding(file, node, full, driver, failure, seen) {
  const view = sourceView(file)
  const { tree, trace, marks } = full
  assert.deepEqual(tree, projectFull(file, layouts, node), file.text)
  compareTrace(file, trace, node)
  assert.ok(trace.every(([goal]) => goal === 'normal'), file.text)
  const expected = bindingMarks(file, view, node)
  if (!ts.isBindingElement(node)) expected.shift()
  assert.deepEqual(marks.filter(([id]) => bindingIds.has(id)), expected, file.text)
  if (failure) {
    assert.deepEqual(driver, { tree: failure, trace: [], marks: [] }, file.text)
    seen.add(failure.error ?? failure.pending)
  } else {
    assert.deepEqual(driver, full, file.text)
    seen.add('hit')
    compareBindingDefaults(file, view, node, marks, seen)
  }
}

function compareProperty(file, node, property, seen) {
  const { pos, full, driver } = property
  if (!node) {
    assert.deepEqual(full, { tree: null, trace: [], marks: [] }, file.text)
    assert.deepEqual(driver, full, file.text)
    seen.add('empty')
    return
  }
  const view = sourceView(file)
  assert.equal(pos, view.offset(node.pos), file.text)
  assert.ok(ts.isBindingElement(node), file.text)
  compareBinding(file, node, full, driver, bindingFailure(file, node, 64), seen)
  const key = node.propertyName
  if (key) {
    const range = [view.offset(key.pos), view.offset(key.end)]
    const labels = ts.isComputedPropertyName(key)
      ? ['property_name.computed', 'computed_name.brackets'] : keyLabels.get(key.kind)
    const start = node.dotDotDotToken ? 2 : 1
    assert.deepEqual(full.marks.slice(start, start + labels.length), labels.map(id => [id, ...range]), file.text)
    if (ts.isComputedPropertyName(key)) {
      const offset = start + labels.length
      const marks = parameterExpression(view, key.expression, 'expression')
      assert.deepEqual(full.marks.slice(offset, offset + marks.length), marks, file.text)
      const failure = driverExpressionFailure(file, key.expression, 61)
      seen.add('computed.' + driverStatus(failure, marks))
    }
    seen.add(key.kind)
  }
  seen.add((node.dotDotDotToken ? 'rest.' : '') + (key ? 'renamed' : 'shorthand'))
  if (!ts.isIdentifier(node.name)) seen.add('nested')
}

const driverArrayCoverage = new Map()
for (const { name, text, context, pos, code, full, driver } of driverArrays) {
  const file = parse(name, text)
  const key = [name.split('.').at(-1), context].join('/')
  if (!driverArrayCoverage.has(key)) driverArrayCoverage.set(key, new Set())
  const seen = driverArrayCoverage.get(key)
  rustRule(file, 'array_binding_pattern', pos, driver.tree, driver.trace, context)
  const { tree, trace, marks } = full
  if (code) {
    checkFirstError(file, code, tree.offset, tree.error)
    assert.deepEqual([trace, marks], [[], []], text)
    assert.deepEqual(driver, full, text)
    seen.add(code)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  const view = sourceView(file)
  const [fn] = file.statements
  const [decl] = fn.body.statements[0].declarationList.declarations
  const node = decl.name
  assert.equal(pos, view.offset(node.pos), text)
  if (!ts.isArrayBindingPattern(node)) {
    assert.deepEqual(full, { tree: null, trace: [], marks: [] }, text)
    assert.deepEqual(driver, full, text)
    seen.add('miss')
    continue
  }
  assert.equal(node.flags & (YieldContext | AwaitContext), functions.get(context), text)
  compareBinding(file, node, full, driver, patternFailure(file, node, 64), seen)
  const elements = node.elements
  if (!elements.length) seen.add('empty')
  if (elements.hasTrailingComma) seen.add('trailing')
  if (elements.some(ts.isOmittedExpression)) seen.add('hole')
  if (elements.some(e => e.dotDotDotToken)) seen.add('rest')
  if (elements.some(e => e.name && ts.isArrayBindingPattern(e.name))) seen.add('nested')
}
for (const ext of ['ts', 'tsx']) {
  for (const [context, flags] of functions) {
    const key = [ext, context].join('/')
    const expected = new Set([1003, 1005, 1010, 1109, 'miss', 'empty', 'trailing',
      'hole', 'rest', 'nested', 'hit', 'exhausted', 'initializer', 'assignment', 'arrow', 'group'])
    if (flags & YieldContext) expected.add('yield')
    assert.deepEqual(driverArrayCoverage.get(key), expected, key)
  }
}

const driverObjectCoverage = new Map()
for (const { name, text, context, pos, code, full, driver, property } of driverObjects) {
  const file = parse(name, text)
  const key = [name.split('.').at(-1), context].join('/')
  if (!driverObjectCoverage.has(key)) driverObjectCoverage.set(key, new Set())
  const seen = driverObjectCoverage.get(key)
  rustRule(file, 'object_binding_pattern', pos, driver.tree, driver.trace, context)
  if (property) {
    rustRule(file, 'binding_property', property.pos, property.driver.tree, property.driver.trace, context)
  }
  if (code) {
    checkFirstError(file, code, full.tree.offset, full.tree.error)
    assert.deepEqual([full.trace, full.marks], [[], []], text)
    assert.deepEqual(driver, full, text)
    if (property) {
      assert.deepEqual(property.full, full, text)
      assert.deepEqual(property.driver, full, text)
    }
    seen.add(code)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  const view = sourceView(file)
  const [fn] = file.statements
  const [decl] = fn.body.statements[0].declarationList.declarations
  const node = decl.name
  assert.equal(pos, view.offset(node.pos), text)
  if (!ts.isObjectBindingPattern(node)) {
    assert.equal(property, null, text)
    assert.deepEqual(full, { tree: null, trace: [], marks: [] }, text)
    assert.deepEqual(driver, full, text)
    seen.add('miss')
    continue
  }
  assert.equal(node.flags & (YieldContext | AwaitContext), functions.get(context), text)
  const open = node.getFirstToken(file)
  assert.equal(open.kind, k.OpenBraceToken, text)
  assert.equal(view.offset(open.end), property.pos, text)
  compareBinding(file, node, full, driver, patternFailure(file, node, 64), seen)
  compareProperty(file, node.elements[0], property, seen)
  if (node.elements.hasTrailingComma) seen.add('trailing')
}
for (const ext of ['ts', 'tsx']) {
  for (const [context, flags] of functions) {
    const key = [ext, context].join('/')
    const expected = new Set([1003, 1010, 1109, 'miss', 'empty', 'trailing', 'renamed', 'shorthand',
      'rest.renamed', 'rest.shorthand', 'nested', 'computed.group', 'computed.hit',
      'group', 'exhausted', 'hit', 'initializer', 'assignment', 'arrow',
      k.Identifier, k.NumericLiteral, k.BigIntLiteral, k.StringLiteral, k.ComputedPropertyName])
    if (flags & YieldContext) {
      for (const label of ['yield', 'computed.exhausted']) expected.add(label)
    }
    assert.deepEqual(driverObjectCoverage.get(key), expected, key)
  }
}

const atomKinds = new Map([
  ['primary_expression.name', [k.Identifier]], ['primary_expression.private', [k.PrivateIdentifier]],
  ['primary_expression.literal', [...literalKinds.values()]], ['primary_expression.this', [k.ThisKeyword]],
  ['primary_expression.super', [k.SuperKeyword]],
  ['property_name.name', [k.Identifier]], ['property_name.private', [k.PrivateIdentifier]],
  ['property_name.number', [k.NumericLiteral]], ['property_name.bigint', [k.BigIntLiteral]],
  ['property_name.string', [k.StringLiteral]],
])
const missingAtoms = new Set([...atomKinds.keys(), ...words].flatMap(id => [id + '.ts', id + '.tsx']))
for (const { name, text, rule, label, tree, trace, indicator } of atoms) {
  const file = parse(name, text)
  compareIndicator(file, indicator)
  assert.equal(file.statements.length, 1, text)
  const [stmt] = file.statements
  const id = rule + '.' + label
  let node
  if (rule === 'property_name') {
    const obj = stmt.expression.expression
    assert.ok(ts.isObjectLiteralExpression(obj) && obj.properties.length === 1, text)
    node = obj.properties[0].name
    rustRule(file, rule, sourceView(file).offset(node.pos), tree, trace)
  } else if (label === 'super') {
    assert.ok(ts.isNewExpression(stmt.expression), text)
    node = stmt.expression.expression
  } else {
    assert.ok(ts.isReturnStatement(stmt), text)
    node = stmt.expression
  }
  assert.ok(atomKinds.get(id)?.includes(node?.kind), `${id} in ${text}`)
  compareLeaf(file, node, tree, trace)
  if (!file.isDeclarationFile) {
    const ext = name.slice(name.lastIndexOf('.'))
    missingAtoms.delete(id + ext)
    if (id === 'property_name.name') missingAtoms.delete(sourceView(file).raw(node) + ext)
  }
}
assert.equal(missingAtoms.size, 0, `Missing atom comparisons for ${[...missingAtoms].join(', ')}`)

const coverage = new Map()
for (const { name, text, context, rule, word, pos, tree, trace } of names) {
  const file = parse(name, text)
  const [fn] = file.statements
  assert.ok(ts.isFunctionDeclaration(fn) && fn.body, text)
  assert.equal(fn.body.flags & (YieldContext | AwaitContext), functions.get(context), text)
  const [stmt] = fn.body.statements
  const privateName = rule === 'private_name'
  const select = roles.get(privateName ? 'property_identifier' : rule)
  assert.ok(select, rule)
  const node = stmt && select(stmt)
  const hit = !file.parseDiagnostics.length && node?.kind === (privateName ? k.PrivateIdentifier : k.Identifier)
  if (privateName) assert.ok(hit, text)
  rustRule(file, rule, pos, tree, trace, context)
  if (hit) {
    assert.equal(sourceView(file).offset(node.pos), pos, text)
    assert.equal(sourceView(file).raw(node), word, text)
    compareLeaf(file, node, tree, trace)
  } else {
    assert.equal(tree, null, text)
    assert.deepEqual(trace, [], text)
  }
  if (privateName || words.has(word)) {
    const key = [file.scriptKind, context, rule].join('.')
    if (!coverage.has(key)) coverage.set(key, new Map())
    coverage.get(key).set(word, hit)
  }
}
compareRows(rustRows)
console.log(`Matched ${rustRows.length} full rule calls across Rust, Lean and TypeScript`)
for (const mode of [ts.ScriptKind.TS, ts.ScriptKind.TSX]) {
  for (const [context, flags] of functions) {
    assert.ok(coverage.has([mode, context, 'private_name'].join('.')), `Missing private names in ${context}`)
    const ordinary = 48 - Number(Boolean(flags & AwaitContext)) - Number(Boolean(flags & YieldContext))
    for (const rule of roles.keys()) {
      const key = [mode, context, rule].join('.')
      const results = coverage.get(key)
      assert.equal(results?.size, 84, key)
      const expected = rule === 'property_identifier' ? 84 : rule === 'binding_identifier' ? 48 : ordinary
      assert.equal([...results.values()].filter(Boolean).length, expected, key)
    }
  }
}

assert.ok(contexts.length, 'Missing flag comparisons')
for (const { name, text, flags } of contexts) {
  const file = parse(name, text)
  assert.deepEqual(file.parseDiagnostics, [], text)
  const subjects = []
  function visit(node) {
    if (ts.isIdentifier(node) && node.text === 'subject') subjects.push(node)
    ts.forEachChild(node, visit)
  }
  visit(file)
  assert.equal(subjects.length, 1, text)
  assert.deepEqual(projectFlags(subjects[0], sourceView(file)), flags, text)
}

let mutations = 0
for (const [text, change] of [
  ['import type A from "m"', n => { n.importClause.phaseModifier = undefined }],
  ['import defer * as ns from "m"', n => { n.importClause.phaseModifier = k.ImportKeyword }],
  ['import { X } from "m"', n => { n.importClause.isTypeOnly = true }],
  ['import "m" with {}', n => { n.assertClause = undefined }],
  ['export * from "m" assert {}', n => { n.attributes = { ...n.assertClause } }],
  ['export default expr', n => { n.isExportEquals = false }],
]) {
  const file = parse('clause.ts', text)
  const [node] = file.statements
  projectFull(file, layouts, node)
  change(node)
  assert.throws(() => projectFull(file, layouts, node), assert.AssertionError, text)
  mutations++
}

const delegated = yields.find(s => s.marks[0]?.[0] === 'yield_expression.delegate')
const delegatedRoot = returnOperand(delegated.name, delegated.text, delegated.context)
const [keys, fields] = layouts.get('YieldExpression')
for (const changed of [[keys.toReversed(), fields], [keys, fields.toReversed()]]) {
  const altered = new Map(layouts).set('YieldExpression', changed)
  assert.throws(() => projectFull(delegatedRoot.file, altered, delegatedRoot.node), assert.AssertionError)
  mutations++
}
delegatedRoot.node.asteriskToken.parent = delegatedRoot.node.expression
assert.throws(() => projectFull(delegatedRoot.file, layouts, delegatedRoot.node), assert.AssertionError)
mutations++

for (const text of ['++x', 'x++']) {
  const sample = expressions.find(s => s.text === text)
  assert.ok(sample, text)
  const file = parse(sample.name, text)
  const node = file.statements[0].expression
  node.operator = k.MinusMinusToken
  assert.notDeepEqual(projectFull(file, layouts, node), sample.tree, text)
  mutations++
}

function reject(name, change) {
  const sample = fixtures.get(name)
  assert.ok(sample, name)
  assert.throws(() => compare(sample, change), assert.AssertionError, name)
  mutations++
}

reject('access.ts', n => { n.expression.expression.questionDotToken = undefined })
reject('access.ts', n => { n.expression.expression.end-- })
reject('access.ts', n => { n.expression.expression.flags = 0 })
for (const bit of [
  ts.NodeFlags.DisallowInContext, ts.NodeFlags.YieldContext, ts.NodeFlags.DecoratorContext,
  ts.NodeFlags.AwaitContext, ts.NodeFlags.DisallowConditionalTypesContext, ts.NodeFlags.InWithStatement,
  ts.NodeFlags.Namespace, ts.NodeFlags.NestedNamespace, ts.NodeFlags.GlobalAugmentation,
  ts.NodeFlags.IdentifierHasExtendedUnicodeEscape, ts.NodeFlags.Synthesized,
]) reject('access.ts', n => { n.expression.expression.name.flags ^= bit })
reject('tuple.ts', n => {
  const member = n.type.elements[0]
  const name = member.name
  delete member.name
  member.name = name
})
reject('tuple.ts', n => { n.type.elements[0].name = undefined })
reject('tuple.ts', n => { n.type.elements[0].extra = n.name })
reject('array.ts', n => { n.expression.elements.shift() })
reject('array.ts', n => { n.expression.elements.hasTrailingComma = false })
reject('array.ts', n => { n.expression.elements[0].end++ })
reject('overload.ts', n => { n.modifiers = undefined })
reject('overload.ts', n => { n.name.flags &= ~ts.NodeFlags.Ambient })
reject('overload.ts', n => { n.parameters.pos++ })
const unnamedFile = parse('unnamed.ts', 'function f(x: T) {}')
const unnamedParameter = unnamedFile.statements[0].parameters[0]
unnamedParameter.name = undefined
assert.throws(() => projectFull(unnamedFile, layouts, unnamedParameter), /Missing ordinary parameter name/)
mutations++
reject('functionType.ts', n => { n.type.typeParameters = n.type.parameters })
reject('functionType.ts', n => { n.type.modifiers = n.type.parameters })
reject('functionType.ts', n => { n.type.parameters = undefined })
reject('functionType.ts', n => { n.type.type = undefined })
reject('emptyFunctionType.ts', n => { n.type.typeParameters = undefined })
reject('genericFunctionType.tsx', n => { n.type.typeParameters.hasTrailingComma = false })
reject('genericFunctionType.tsx', n => { n.type.parameters[0].type = undefined })
reject('constructorType.ts', n => { n.type.parameters.end++ })
reject('constructorType.ts', n => { n.type.type = undefined })
reject('abstractConstructorType.tsx', n => { n.type.modifiers = undefined })
reject('abstractConstructorType.tsx', n => { n.type.modifiers.pos = n.type.getStart() })
reject('abstractConstructorType.tsx', n => { n.type.modifiers[0].kind = k.PublicKeyword })
reject('abstractConstructorType.tsx', n => { n.type.typeArguments = n.type.typeParameters })
reject('attributes.tsx', n => { n.expression.attributes.properties = undefined })
reject('text.tsx', n => { n.expression.children[0].text = ' ' })
reject('text.tsx', n => { n.expression.children[0].containsOnlyTriviaWhiteSpaces = false })
reject('this.ts', n => { n.expression.kind = k.SuperKeyword })
reject('super.tsx', n => { n.expression.argumentExpression = undefined })
reject('dynamic.ts', n => { n.expression.expression.kind = k.ThisKeyword })
reject('dynamic.ts', n => { n.parent.flags &= ~ts.NodeFlags.PossiblyContainsDynamicImport })
reject('instantiated.ts', n => { n.expression.typeArguments.pos++ })
reject('instantiated.ts', n => { n.expression.typeArguments[0].typeName.end++ })
reject('genericCall.tsx', n => { n.expression.typeArguments = undefined })
reject('genericCall.tsx', n => { n.expression.arguments.hasTrailingComma = true })
reject('optionalAfterTypes.ts', n => { n.expression.typeArguments = n.expression.expression.typeArguments })
reject('optionalAfterTypes.ts', n => { n.expression.expression.flags |= ts.NodeFlags.OptionalChain })
reject('optionalBeforeTypes.tsx', n => { n.expression.questionDotToken = undefined })
reject('optionalBeforeTypes.tsx', n => { n.expression.typeArguments.end++ })
reject('genericTag.tsx', n => { n.expression.typeArguments[0].pos++ })
reject('optionalGenericTag.ts', n => { n.expression.typeArguments = undefined })
reject('optionalGenericTag.ts', n => { n.expression.flags &= ~ts.NodeFlags.OptionalChain })
reject('genericConstructor.ts', n => { n.expression.typeArguments = undefined })
reject('genericConstructorArgs.ts', n => { n.expression.arguments = undefined })
reject('target.ts', n => { n.expression.keywordToken = k.ImportKeyword })
reject('target.ts', n => { n.expression.keywordToken = k.MetaProperty })
reject('meta.tsx', n => { n.expression.name = undefined })
reject('meta.tsx', n => { n.parent.flags &= ~ts.NodeFlags.PossiblyContainsImportMeta })
reject('privateMeta.ts', n => { n.expression.name.kind = k.PrivateIdentifier })
reject('privateMeta.ts', n => { n.expression.name.escapedText = 'a' })
reject('plainTemplate.ts', n => { n.expression.rawText = n.expression.text })
reject('plainTemplate.ts', n => { n.expression.hasExtendedUnicodeEscape = undefined })
reject('template.ts', n => { n.expression.head.text = '' })
reject('template.ts', n => { n.expression.templateSpans.pos++ })
reject('template.ts', n => { n.expression.templateSpans[0].literal.rawText = '🍐' })
reject('template.ts', n => { delete n.expression.templateSpans[0].literal.hasExtendedUnicodeEscape })
reject('template.ts', n => { n.expression.templateSpans[0].literal.hasExtendedUnicodeEscape = false })
reject('tagged.tsx', n => { n.expression.template.templateSpans[0].literal.templateFlags = 0 })
reject('tagged.tsx', n => { n.expression.template.templateSpans[0].literal.text = '8' })
reject('groupedConditional.ts', n => { n.expression.condition = n.expression.condition.expression })
reject('groupedConditional.ts', n => { n.expression.questionToken = undefined })
reject('groupedConditional.ts', n => { n.expression.colonToken.pos++ })
reject('groupedConditional.ts', n => { n.expression.condition.expression.expression.operatorToken.kind = k.BarToken })

const privateFile = compare(fixtures.get('privateMeta.ts'))
const privateTrace = [['normal', 'kwNew\t0\t3\t0\t'], ['normal', 'dot\t3\t4\t0\t'],
  ['normal', 'privateIdentifier\t4\t11\t0\t\t0\t1'], ['normal', 'eof\t11\t11\t0\t']]
compareTrace(privateFile, privateTrace)
privateFile.statements[0].expression.name.kind = k.PrivateIdentifier
assert.throws(() => compareTrace(privateFile, privateTrace), /Expected identifier name/)

for (const [index, key, value] of [
  [0, 'kind', ts.SyntaxKind.FalseKeyword], [1, 'kind', ts.SyntaxKind.NullKeyword],
  [2, 'kind', ts.SyntaxKind.TrueKeyword], [3, 'text', '0xF_F'], [3, 'numericLiteralFlags', 0],
  [4, 'text', '0b1_0n'], [5, 'text', '🍐\uFFFD'], [5, 'singleQuote', true],
  [5, 'hasExtendedUnicodeEscape', false], [6, 'text', '/x/g'],
]) reject('literals.ts', n => { n.expression.elements[index][key] = value })

console.log(`Matched ${sources.length} whole files, ${cases.length} Lean trees, ${literals.length} literals, ${names.length} names, ` +
  `${keywords.length} keywords, ${atoms.length} atoms, ${operators.length} operators, ${pairs.length} pairs, ` +
  `${assignments.length} assignments, ${expressions.length} expressions, ` +
  `${awaits.length} await and ${yields.length} yield cases, ${yieldChains.length} yield chains, ` +
  `${typeStarts.length} type starts, ${typeCases.length} type cases, ${typeParameters.length} type parameter lists, ` +
  `${expressionTypes.length} expression type lists, ${declarations.length} declarations, ` +
  `${modules.length} module indicators, ${pragmas.length} directive cases, ${arrows.length} arrow cases, ${callables.length} callable cases, ` +
  `${classes.length} class cases, ${jsx.length} JSX cases, ${angles.length} angle cases, ${signatures.length} signatures, ${modifiers.length} modifiers, ` +
  `${decorators.length} decorators, ${decoratorLists.length} decorator lists, ${parameterCases.length} parameters, ` +
  `${parameterLists.length} parameter lists, ${bindings.length} bindings and ${contexts.length} contexts, ` +
  `checked ${jsdocChecks.length} JSDoc cases and ${expressionErrors.length} expression errors, ` +
  `rejected ${mutations} mutations`)
