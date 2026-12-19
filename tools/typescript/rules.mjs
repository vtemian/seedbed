import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { resolve } from 'node:path'
import { chainTree } from './chains.mjs'
import { chainHeads, ruleInvocations } from './invocations.mjs'

function nodeInRange(kind, nodes, tokens, label) {
  const start = tokens[0].start
  const end = tokens.at(-1).end
  const matches = nodes.filter(node => node.kind === kind && node.span[0] === start && node.span[1] === end)
  assert.equal(matches.length, 1, `${label} ${kind} count`)
  return matches[0]
}

function typeParameter(nodes, tokens, bytes, label) {
  assert.equal(tokens.length, 1, `${label} token count`)
  const [{ goal, kind, start, end }] = tokens
  assert.equal(goal, 'normal', label)
  assert.ok(kind === 'identifier' || kind === 'kwNumber', label)
  const parent = nodeInRange('TypeParameter', nodes, tokens, label)
  const child = parent.fields.find(([name]) => name === 'name')?.[1]
  assert.deepEqual(child, { kind: 'Identifier', span: parent.span,
    fields: [['spelling', bytes.subarray(start, end).toString('utf8')]] }, label)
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

const rules = new Map([
  ['type_parameter.plain', typeParameter],
  ['type_parameters.list', typeParameters],
  ['type.reference', (nodes, tokens, _, label) => {
    assert.deepEqual([tokens[0].goal, tokens[0].kind], ['normal', 'identifier'], label)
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
    if (!node || typeof node !== 'object') return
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
    assert.ok(first < after, `${label} invalid trace boundaries`)
    const segment = tokens.slice(first, after)
    const value = chain ? chainTree(nodes, segment, parts, label) : project(nodes, segment, bytes, label)
    if (!project) continue
    const input = [mode, id.split('.')[0], pos, ...bytes].join(' ')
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
  assert.deepEqual(new Set(rules.keys()), new Set(ids), 'Rust rule probes must match implemented alternatives')
  if (!process.env.ONLY) {
    for (const id of ids) {
      const modes = new Set(rows.filter(row => row.parts.some(([part]) => part === id)).map(row => row.mode))
      assert.deepEqual(modes, new Set(alternatives.get(id)), `Missing Rust comparison for ${id}`)
    }
  }
  if (!rows.length) return
  const suffix = process.platform === 'win32' ? '.exe' : ''
  const driver = resolve(import.meta.dirname, `../../target/debug/examples/ts_scan${suffix}`)
  const input = rows.map(r => r.input).join('\n') + '\n'
  const output = execFileSync(driver, ['rule'], {
    input, encoding: 'utf8', timeout: 60000, maxBuffer: 32 * 1024 * 1024,
  })
  const lines = output.split(/\r?\n/)
  assert.equal(lines.pop(), '', 'Rust rule probe missing final newline')
  assert.equal(lines.length, rows.length, 'Rust rule result count')
  for (const [i, row] of rows.entries()) checkRule(row, lines[i])
  const noun = rows.length === 1 ? 'result' : 'results'
  console.log(`Compared ${rows.length} rule ${noun} between Rust, Lean and TypeScript`)
}
