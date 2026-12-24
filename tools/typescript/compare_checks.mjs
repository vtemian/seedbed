import assert from 'node:assert/strict'
import { compareAccepted, fileComparisons, leanTrees } from './compare_tree.mjs'
import { checkFixtures, checks } from './fixtures.mjs'
import { diagnostics, ts } from './oracle.mjs'
import { compareRows } from './rules.mjs'
import { parseBytes, sourceView } from './source.mjs'

function firstDuplicate(file) {
  const { syntactic, later } = diagnostics(file)
  assert.deepEqual(syntactic, [])
  const view = sourceView(file)
  const ranges = later.filter(d => d.code === 17001).map(d => {
    const key = ts.getTokenAtPosition(file, d.start)
    assert.ok(ts.isJsxAttribute(key.parent) && key.parent.name === key)
    const range = view.diagnostic(d)
    assert.deepEqual(range, view.span(key))
    return range
  })
  return ranges.sort(([a], [b]) => a - b)[0] ?? null
}

function compareCheck(fixture, result) {
  const { raw, checked, rows } = fileComparisons(fixture, result)
  const { path, bytes, alternative, check, expected, suppressed } = fixture
  const file = parseBytes(path, bytes)
  if (!suppressed) assert.doesNotMatch(file.text, /@ts-(?:expect-error|ignore|nocheck)\b/i)
  compareAccepted(file, raw, bytes)
  const range = expected === 'pass' ? null : expected.split(':').map(Number)
  const found = raw.marks.some(([id, start, end]) =>
    id === alternative && (!range || (start <= range[0] && range[1] <= end)))
  assert.ok(found, `Missing committed ${alternative} for ${expected}`)
  assert.deepEqual(checked, range && { error: check, offset: range[0] })
  assert.deepEqual(firstDuplicate(file), suppressed ? null : range)
  return rows
}

const { files: selected, enabled } = checkFixtures(process.env.ONLY)
const files = selected.filter(f => checks.get(f.check).initial)
const full = selected.filter(f => !checks.get(f.check).initial)
const count = files.length
if (!process.env.ONLY) {
  for (const directive of ['ignore', 'expect-error', 'nocheck']) {
    const prefix = `// @ts-${directive}\n`
    const bytes = Buffer.from(prefix + '<a x={1} x={2}/>;')
    files.push({
      path: `suppression/${directive}.tsx`, mode: 'tsx', bytes,
      alternative: 'jsx_attribute.expression', check: 'duplicateJsxAttribute',
      expected: `${prefix.length + 9}:${prefix.length + 10}`, suppressed: true,
    })
  }
}
const results = files.length ? leanTrees(files, true) : []
const rows = files.flatMap((fixture, i) => {
  try {
    return compareCheck(fixture, results[i])
  } catch (cause) {
    const only = fixture.suppressed ? '' : ' ONLY=' + fixture.path.split('.')[0]
    throw new Error(`${fixture.path} (${fixture.mode})\nRun make ts-checks${only}`, { cause })
  }
})
compareRows(rows)
if (!process.env.ONLY) {
  await import('./probe_number_keys.mjs')
  await import('./probe_regex_properties.mjs')
  await import('./probe_regex_patterns.mjs')
}
if (full.length || !process.env.ONLY) {
  const { probeSyntax } = await import('./probe_syntax.mjs')
  probeSyntax(full, enabled, !process.env.ONLY)
}
if (count) {
  console.log(`Compared ${count} initial JSX fixtures and ${files.length - count} suppression probes`)
}
