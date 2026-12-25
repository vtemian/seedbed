import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { checks, offset } from './fixtures.mjs'
import { projectFull } from './full_tree.mjs'
import { ts } from './oracle.mjs'
import { compareRows } from './rules.mjs'
import { compareTrace } from './scanner.mjs'
import { sourceView } from './source.mjs'

function first(all) {
  let best = null
  for (const hit of all) {
    if (!best || hit[1][0] < best[1][0] ||
        (hit[1][0] === best[1][0] && hit[2] < best[2])) best = hit
  }
  return best
}

function assertIssues({ all, first: winner, stack }, order, bytes) {
  for (const hit of all) {
    const [id, [start, end], priority] = hit
    assert.deepEqual(hit, [id, [start, end], priority])
    assert.ok(Number.isSafeInteger(priority) && priority >= 0 && priority < order.length)
    assert.equal(order[priority], id)
    assert.ok(Number.isSafeInteger(start) && Number.isSafeInteger(end) && start <= end)
    offset(String(start), bytes)
    offset(String(end), bytes)
  }
  assert.deepEqual(winner, first(all), 'Invalid first issue in byte and priority order')
  assert.deepEqual(stack, winner, 'Iterative traversal disagrees with candidate minimum')
}

function visitIssues(result) {
  const all = []
  const groups = []
  const expanded = []
  let previousVisit = -1
  for (const [visit, shared, environments] of result.groups) {
    assert.ok(Number.isSafeInteger(visit) && visit > previousVisit && visit < result.visits.length)
    previousVisit = visit
    assert.ok(environments.length)
    const local = new Set(shared.map(([id]) => id))
    const literal = []
    for (const found of environments) {
      const extra = found.filter(([id]) => !local.has(id))
      assert.deepEqual(found.filter(([id]) => local.has(id)), shared,
        'Regex environments changed the local results')
      assert.ok(extra.length <= 1 && extra.every(([id]) => id.startsWith('regex_')))
      literal.push(...extra)
      expanded.push(...found)
    }
    const hits = [...shared, ...literal.length ? [first(literal)] : []].sort((a, b) => a[2] - b[2])
    assert.ok(hits.length)
    let previousRank = -1
    for (const hit of hits) {
      assert.ok(hit[2] > previousRank, 'Expected strictly ordered checks at one visit')
      previousRank = hit[2]
      all.push(hit)
    }
    groups.push([visit, hits.length])
  }
  assert.deepEqual(expanded, result.active.all, 'Regex environments drift')
  assert.deepEqual(first(all), result.active.first, 'Per-visit minimum drift')
  return { all, groups }
}

function preorder(root) {
  const keys = []
  function visit(node) {
    keys.push([node.kind, node.span])
    for (const [, value] of node.fields) {
      if (value?.kind) visit(value)
      if (Array.isArray(value?.values)) value.values.forEach(visit)
    }
  }
  visit(root)
  return keys
}

function rawRow(sample, file, layouts, result, input) {
  const { alternative, check, expected, path } = sample.fixture
  const { id, after } = checks.get(check)
  const { marks, nodes, reparsed, suite, active, trace } = result
  const range = expected === 'pass' ? null : expected.split(':').map(Number)
  const target = range && [id, range]
  for (const { first, all } of [suite, active]) {
    if (range && after) {
      assert.equal(first?.[0], after, path)
      assert.deepEqual(all.filter(([key]) => key === id).map(([, span]) => span), [range], path)
    } else assert.deepEqual(first?.slice(0, 2) ?? null, target, path)
  }
  const marked = marks.filter(([key]) => key === alternative)
  assert.ok(marked.length, 'No committed ' + alternative)
  for (const [, [start, end]] of suite.all.filter(([key]) => key === id)) {
    assert.ok(marked.some(([, a, b]) => a <= start && end <= b), 'Unmarked ' + id)
  }
  compareTrace(file, trace)
  const tree = projectFull(file, layouts)
  assert.deepEqual(preorder(tree), nodes, 'Lean and compiler tree kinds or ranges differ')
  const { indicator } = result
  return { label: 'raw ' + path, input: input.replace('full/checks/', 'full/source_file/'),
    tree: { file: tree, indicator, reparsed }, trace }
}

export function checkedRows(samples, modes, enabled) {
  const lines = samples.map(s => [s.fixture ? 'fixture' : 'syntax', s.name, ...s.bytes].join(' '))
  const out = execFileSync('env', [
    '-u', 'GIT_DIR', '-u', 'GIT_INDEX_FILE', '-u', 'GIT_WORK_TREE',
    'lake', 'env', 'lean', '--run', '../tools/typescript/CheckProbe.lean', ...enabled,
  ], { cwd: new URL('../../lean/', import.meta.url), input: lines.join('\n') + '\n',
    encoding: 'utf8', maxBuffer: 64 * 1024 * 1024 })
  const results = out.split(/\r?\n/)
  assert.equal(results.pop(), '', 'Lean check probe missing final newline')
  const { order, schema } = JSON.parse(results.shift())
  assert.equal(results.length, samples.length)
  assert.equal(order.length, modes.size, 'Repeated check priority')
  assert.deepEqual(new Set(order), new Set(modes.keys()), 'Syntax registry drift')
  const layouts = new Map(schema)
  const active = new Set(enabled)
  const registry = order.map((id, i) => [id, i]).filter(([id]) => active.has(id))
  assert.equal(registry.length, enabled.length, 'Unknown or duplicate active ID')
  const rows = [{ label: 'active checks', input: 'ts full/check_registry/ts 0',
    tree: registry, trace: [] }]

  function accept(i, file) {
    const { name, bytes, fixture } = samples[i]
    const result = JSON.parse(results[i])
    assert.notEqual(result, 'parse error', name)
    assertIssues(result.suite, order, bytes)
    assertIssues(result.active, order, bytes)
    const all = result.suite.all.filter(([id]) => active.has(id))
    assert.deepEqual(result.active.all, all, 'Active check visit order or priority changed')
    const suffix = name.match(/\.(d\.[mc]?ts|[mc]?ts|tsx)$/)?.[1]
    assert.ok(suffix, name)
    const mode = suffix === 'tsx' ? 'tsx' : 'ts'
    const input = [mode, 'full/checks/' + suffix, 0, ...bytes].join(' ')
    if (fixture) rows.push(rawRow(samples[i], file, layouts, result, input))
    const label = name + ' ' + JSON.stringify(file.text)
    assert.ok(Array.isArray(result.visits) && result.visits.length >= 2, 'SourceFile and EOF must be visited')
    const indicator = file.externalModuleIndicator ? sourceView(file).span(file.externalModuleIndicator) : null
    const hints = [Boolean(file.flags & ts.NodeFlags.PossiblyContainsDynamicImport),
      Boolean(file.flags & ts.NodeFlags.PossiblyContainsImportMeta)]
    assert.deepEqual(result.indicator, indicator, label)
    assert.deepEqual(result.hints, hints, label)
    const tree = { ...visitIssues(result), first: result.active.first, visits: result.visits,
      reparsed: result.reparsed, indicator, hints }
    rows.push({ label, input, tree, trace: result.trace })
    return result
  }

  function compare() {
    for (let i = 0; i < rows.length; i += 512) compareRows(rows.slice(i, i + 512))
  }
  return { accept, compare }
}
