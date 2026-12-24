import assert from 'node:assert/strict'
import { offset, selected, suiteCases } from './fixtures.mjs'

export function fullFixtures(only) {
  return fullCases(suiteCases('full', 'full'), only)
}

export function fullCases({ table, sources, alternatives }, only) {
  const required = new Set()
  for (const [id, modes] of alternatives) {
    for (const mode of modes) required.add(`${id}:${mode}`)
  }
  assert.ok(required.delete('jsx_self_closing_element.tag:tsx'))
  const marks = new Map(Array.from(sources.keys(), path => [path, []]))
  const lines = table.split('\n')
  assert.equal(lines.shift(), 'path\tmode\talternative\tstart\tstop')
  assert.equal(lines.pop(), '', 'Missing final newline in cases.tsv')
  for (const line of lines) {
    const fields = line.split('\t')
    assert.equal(fields.length, 5, line)
    const [path, mode, id, first, last] = fields
    assert.ok(sources.has(path), `Missing full fixture ${path}`)
    assert.equal(mode, path.endsWith('.tsx') ? 'tsx' : 'ts', line)
    assert.ok(required.delete(`${id}:${mode}`), `Unexpected or duplicate full alternative in ${line}`)
    const bytes = sources.get(path)
    const start = offset(first, bytes)
    const stop = offset(last, bytes)
    assert.ok(start <= stop, line)
    marks.get(path).push([id, start, stop])
  }
  assert.equal(required.size, 0, `Missing full alternatives ${[...required].join(', ')}`)
  const utf8 = new TextDecoder('utf-8', { fatal: true, ignoreBOM: true })
  const files = []
  for (const [path, bytes] of sources) {
    const entries = marks.get(path)
    assert.ok(entries.length, `Unlisted full fixture ${path}`)
    const text = utf8.decode(bytes)
    if (selected(path, only)) files.push({ path, text, marks: entries })
  }
  assert.ok(files.length, `Empty full selection ${only}`)
  return files
}
