import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { resolve } from 'node:path'
import { readResultKinds } from './audit.mjs'
import { chainTree, expressionTree } from './chains.mjs'
import { chainHeads, ruleInvocations, suffixes } from './invocations.mjs'
import { checkNameToken } from './token_roles.mjs'
import { identifierValue } from './tree.mjs'

const results = new URL('../../crates/seedbed_typescript/grammar/results.tsv', import.meta.url)
const resultKinds = readResultKinds(readFileSync(results, 'utf8'))

function checkRecord(value, keys, label) {
  assert.ok(value && typeof value === 'object' && !Array.isArray(value), label)
  assert.deepEqual(Object.keys(value).sort(), keys, label)
  const { span } = value
  assert.ok(Array.isArray(span) && span.length === 2 && span.every(Number.isSafeInteger) &&
    0 <= span[0] && span[0] <= span[1], `${label} span`)
}

function checkNode(node, label) {
  checkRecord(node, ['fields', 'kind', 'span'], label)
  assert.ok(typeof node.kind === 'string' && node.kind.length, `${label} kind`)
  assert.ok(Array.isArray(node.fields) && node.fields.every(field =>
    Array.isArray(field) && field.length === 2 && typeof field[0] === 'string'), `${label} fields`)
}

function checkItems(items, label) {
  checkRecord(items, ['span', 'trailingComma', 'values'], label)
  assert.equal(typeof items.trailingComma, 'boolean', `${label} trailingComma`)
  assert.ok(Array.isArray(items.values), `${label} values`)
  for (const child of items.values) checkNode(child, `${label} child`)
}

export function checkResult(rule, value, label = rule) {
  const kind = resultKinds.get(rule)
  const name = `${label} ${kind} result`
  if (kind === 'node') return checkNode(value, name)
  if (kind === 'items') return checkItems(value, name)
  assert.equal(kind, 'delimited', `${label} has no parser result`)
  checkRecord(value, ['items', 'span'], name)
  checkItems(value.items, `${name} items`)
  assert.ok(value.span[0] < value.items.span[0] && value.items.span[1] < value.span[1],
    `${name} delimiter bounds`)
}

function nodeInRange(kind, nodes, tokens, label) {
  const start = tokens[0].start
  const end = tokens.at(-1).end
  const matches = nodes.filter(node => node.kind === kind && node.span[0] === start && node.span[1] === end)
  assert.equal(matches.length, 1, `${label} ${kind} count`)
  return matches[0]
}

function typeParameter(nodes, tokens, bytes, label) {
  assert.equal(tokens.length, 1, `${label} token count`)
  checkNameToken(tokens[0], 'Ordinary', label)
  const [{ start, end }] = tokens
  const parent = nodeInRange('TypeParameter', nodes, tokens, label)
  const child = parent.fields.find(([name]) => name === 'name')?.[1]
  const spelling = bytes.subarray(start, end).toString('utf8')
  assert.deepEqual(child, { kind: 'Identifier', span: parent.span,
    fields: [['spelling', spelling], ['value', identifierValue(spelling)]] }, label)
  assert.deepEqual(parent.fields, [['modifiers', null], ['name', child],
    ['constraint', null], ['default', null], ['expression', null]], label)
  return parent
}

function fieldInRange(field, nodes, start, end, label) {
  const matches = nodes.flatMap(node => node.fields ?? []).filter(([name, value]) =>
    name === field && value && value.span[0] === start && value.span[1] === end)
  assert.equal(matches.length, 1, `${label} ${field} count`)
  return matches[0][1]
}

function delimitedList(field, nodes, tokens, label) {
  const first = tokens[0]
  const last = tokens.at(-1)
  const [goal, left, right] = field === 'parameters'
    ? ['normal', 'leftParen', 'rightParen'] : ['typeDelimiter', 'less', 'greater']
  assert.deepEqual([first.goal, first.kind], [goal, left], label)
  assert.deepEqual([last.goal, last.kind], [goal, right], label)
  const items = fieldInRange(field, nodes, first.end, last.fullStart, label)
  return { span: [first.start, last.end], items }
}

function typeParameters(nodes, tokens, bytes, label) {
  const list = delimitedList('typeParameters', nodes, tokens, label)
  assert.ok(tokens.length === 3 || tokens.length === 4, `${label} token count`)
  const comma = tokens.length === 4
  if (comma) assert.deepEqual([tokens[2].goal, tokens[2].kind], ['normal', 'comma'], label)
  assert.equal(list.items.trailingComma, comma, label)
  assert.deepEqual(list.items.values, [typeParameter(nodes, [tokens[1]], bytes, label)], label)
  return list
}

const exact = kind => (nodes, tokens, _, label) => nodeInRange(kind, nodes, tokens, label)
const expression = (nodes, tokens, _, label) => expressionTree(nodes, tokens, label)

const normalLiteral = (kind, token) => (nodes, tokens, _, label) => {
  assert.equal(tokens.length, 1, label)
  assert.deepEqual([tokens[0].goal, tokens[0].kind], ['normal', token], label)
  return nodeInRange(kind, nodes, tokens, label)
}

function conditional(nodes, tokens, _, label) {
  const node = expressionTree(nodes, tokens, label)
  assert.notEqual(node.kind, 'ArrowFunction', label)
  return node
}

const rules = new Map([
  ['file.elements', ([file], tokens, _, label) => {
    assert.equal(file.kind, 'SourceFile', label)
    const list = Object.fromEntries(file.fields).statements
    assert.deepEqual(list?.span, [0, tokens.at(-1)?.end ?? 0], label)
    assert.equal(list.trailingComma, false, label)
    assert.equal(list.values.length === 0, tokens.length === 0, label)
    return list
  }],
  ['statement.variable', exact('VariableStatement')],
  ['statement.if', exact('IfStatement')],
  ['statement.expression', exact('ExpressionStatement')],
  ['variable_statement.const', exact('VariableStatement')],
  ['expression.assignment', expression],
  ['assignment_expression.arrow', exact('ArrowFunction')],
  ['assignment_expression.conditional', conditional],
  ['arrow_function.generic', exact('ArrowFunction')],
  ['concise_body.expression', expression],
  ['conditional_expression.binary', conditional],
  ['primary_expression.name', (nodes, tokens, _, label) => {
    assert.equal(tokens.length, 1, label)
    checkNameToken(tokens[0], 'Ordinary', label)
    return nodeInRange('Identifier', nodes, tokens, label)
  }],
  ['primary_expression.integer', normalLiteral('NumericLiteral', 'numericLiteral')],
  ['primary_expression.bigint', normalLiteral('BigIntLiteral', 'bigIntLiteral')],
  ['primary_expression.string', normalLiteral('StringLiteral', 'stringLiteral')],
  ['primary_expression.regex', exact('RegularExpressionLiteral')],
  ['primary_expression.group', exact('ParenthesizedExpression')],
  ['primary_expression.jsx', exact('JsxSelfClosingElement')],
  ['jsx_self_closing_element.tag', (nodes, tokens, _, label) => {
    checkNameToken(tokens[1], 'Property', label, 'jsxTag')
    return nodeInRange('JsxSelfClosingElement', nodes, tokens, label)
  }],
  ['jsx_attribute.expression', (nodes, tokens, _, label) => {
    checkNameToken(tokens[0], 'Property', label, 'jsxTag')
    return nodeInRange('JsxAttribute', nodes, tokens, label)
  }],
  ['type_parameter.plain', typeParameter],
  ['type_parameters.list', typeParameters],
  ['type.reference', (nodes, tokens, _, label) => {
    checkNameToken(tokens[0], 'GenericType', label)
    return nodeInRange('TypeReference', nodes, tokens, label)
  }],
  ['type.number', (nodes, tokens, _, label) => {
    assert.equal(tokens.length, 1, label)
    assert.deepEqual([tokens[0].goal, tokens[0].kind], ['normal', 'kwNumber'], label)
    return nodeInRange('NumberKeyword', nodes, tokens, label)
  }],
  ['type_arguments.list', (nodes, tokens, _, label) => {
    const list = delimitedList('typeArguments', nodes, tokens, label)
    assert.ok(list.items.values.length > 0 && list.items.trailingComma === false, label)
    return list
  }],
  ['annotation.colon', (nodes, tokens, _, label) => {
    assert.ok(tokens.length >= 2, label)
    assert.deepEqual([tokens[0].goal, tokens[0].kind], ['normal', 'colon'], label)
    return fieldInRange('type', nodes, tokens[1].start, tokens.at(-1).end, label)
  }],
  ['parameter_list.parameters', (nodes, tokens, _, label) => {
    assert.ok(tokens.length >= 3, label)
    const list = delimitedList('parameters', nodes, tokens, label)
    assert.equal(list.items.trailingComma, false, label)
    assert.deepEqual(list.items.values, [nodeInRange('Parameter', nodes, tokens.slice(1, -1), label)], label)
    return list
  }],
])

export function ruleRows({ path, mode, bytes }, { tree, trace, marks }) {
  const nodes = []
  function visit(node) {
    if (!node || typeof node !== 'object' || Array.isArray(node)) return
    nodes.push(node)
    for (const [, child] of node.fields ?? []) visit(child)
    for (const child of node.values ?? []) visit(child)
  }
  visit(tree)
  const boundaries = new Map([[0, 0]])
  let fullStart = 0
  const tokens = trace.map(([goal, row], i) => {
    const [kind, from, to] = row.split('\t')
    const start = Number(from)
    const end = Number(to)
    const token = { goal, kind, fullStart, start, end }
    assert.equal(kind === 'eof', i === trace.length - 1, `${path} token ${i} EOF`)
    if (kind !== 'eof') {
      assert.ok(fullStart <= start && start < end && end <= bytes.length, `${path} token ${i}`)
      boundaries.set(end, i + 1)
      fullStart = end
    }
    return token
  })
  const rows = []
  for (const { id, pos, end, parts } of ruleInvocations(marks)) {
    const project = rules.get(id)
    const chain = chainHeads.has(id)
    if (!project && !chain) continue
    const label = `${path} (${mode}) ${id} at ${pos}..${end}`
    const first = boundaries.get(pos)
    const after = boundaries.get(end)
    if (id === 'file.elements') {
      assert.deepEqual([pos, end], [0, fullStart], label)
      assert.equal(after, tokens.length - 1, label)
    } else assert.ok(first < after, `${label} invalid trace boundaries`)
    const segment = tokens.slice(first, after)
    const value = chain ? chainTree(nodes, segment, parts, label) : project(nodes, segment, bytes, label)
    const [rule] = id.split('.')
    checkResult(rule, value, label)
    const input = [mode, rule, pos, ...bytes].join(' ')
    rows.push({ label, mode, id, parts, input, tree: value, trace: trace.slice(first, after) })
  }
  return rows
}

export function checkRule(row, line) {
  const [json, ...tokens] = line.split('\x1f')
  try {
    assert.deepEqual(JSON.parse(json), row.tree)
    assert.deepEqual(tokens, row.trace.map(([goal, token]) => `${goal}\t${token}`))
  } catch (cause) {
    throw new Error(`Rust rule mismatch for ${row.label}`, { cause })
  }
}

export function compareRules(rows, alternatives) {
  const ledger = new URL('../../crates/seedbed_typescript/grammar/implementations.tsv', import.meta.url)
  const ids = readFileSync(ledger, 'utf8').trimEnd().split('\n').slice(1)
    .map(row => row.split('\t')[0]).filter(id => alternatives.has(id))
  const probes = new Set([...rules.keys(), ...chainHeads, ...suffixes])
  assert.deepEqual(probes, new Set(ids), 'Rust rule probes must match implemented alternatives')
  if (!process.env.ONLY) {
    for (const id of ids) {
      const modes = new Set(rows.filter(row => row.parts.some(([part]) => part === id)).map(row => row.mode))
      assert.deepEqual(modes, new Set(alternatives.get(id)), `Missing Rust comparison for ${id}`)
    }
  }
  compareRows(rows)
  const count = rows.filter(row => row.parts.length).length
  const noun = count === 1 ? 'result' : 'results'
  if (count) console.log(`Compared ${count} rule ${noun} between Rust, Lean and TypeScript`)
}

const suffix = process.platform === 'win32' ? '.exe' : ''
const driver = resolve(import.meta.dirname, `../../target/debug/examples/ts_scan${suffix}`)

export function parserDepth() {
  const output = execFileSync(driver, ['depth'], { encoding: 'utf8', timeout: 60000 })
  assert.match(output, /^[1-9][0-9]*\r?\n$/)
  const depth = Number(output)
  assert.ok(Number.isSafeInteger(depth), 'Invalid Rust parser depth')
  return depth
}

export function compareRows(rows) {
  if (!rows.length) return
  const input = rows.map(r => r.input).join('\n') + '\n'
  const output = execFileSync(driver, ['rule'], {
    input, encoding: 'utf8', timeout: 60000, maxBuffer: 32 * 1024 * 1024,
  })
  const lines = output.split(/\r?\n/)
  assert.equal(lines.pop(), '', 'Rust rule probe missing final newline')
  assert.equal(lines.length, rows.length, 'Rust rule result count')
  for (const [i, row] of rows.entries()) checkRule(row, lines[i])
}
