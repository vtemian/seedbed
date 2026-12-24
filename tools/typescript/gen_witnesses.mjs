import assert from 'node:assert/strict'
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { collect, discover, requirements } from './witnesses.mjs'

const owners = new Map(readFileSync(new URL('../../crates/seedbed_typescript/grammar/manifest.tsv',
  import.meta.url), 'utf8').trimEnd().split('\n').slice(1).map(row => {
  const [id, , owner] = row.split('\t')
  return [id, Number(owner)]
}))

function group(id) {
  const batch = owners.get(id)
  if (batch < 22) return 'statement'
  if (batch < 29) return 'primary'
  if (batch < 33) return 'operator'
  if (batch === 33) return 'arrow'
  if (batch < 39) return 'statement'
  if (batch < 41) return 'function'
  if (batch < 43) return 'class'
  if (batch < 53) return 'type'
  if (batch < 55) return 'declaration'
  if (batch < 60) return 'module'
  return 'jsx'
}

function candidates(inputs, needed) {
  const rows = []
  for (const { ext, text, marks } of inputs) {
    if (!marks || /^[ \t]* \t|[ \t]$/m.test(text) || /\n\s*\n$/.test(text)) continue
    const mode = ext === 'tsx' ? 'tsx' : 'ts'
    const hits = new Map()
    for (const mark of marks) {
      const key = mark[0] + ':' + mode
      if (needed.has(key) && !hits.has(key)) hits.set(key, mark)
    }
    if (hits.size) rows.push({ ext, text, mode, hits })
  }
  return rows.sort((a, b) => a.text.length - b.text.length)
}

export function select(inputs) {
  const needed = requirements()
  assert.ok(needed.delete('jsx_self_closing_element.tag:tsx'))
  const rows = candidates(inputs, needed)
  const counts = new Map()
  for (const { hits } of rows) {
    for (const key of hits.keys()) counts.set(key, (counts.get(key) ?? 0) + 1)
  }
  const numbers = new Map()
  const files = []
  while (needed.size) {
    let best
    for (const row of rows) {
      if (row.hits.size > (best?.hits.size ?? 0)) best = row
    }
    if (!best) break
    const { ext, mode, text, hits } = best
    const keys = [...hits.keys()].sort((a, b) => counts.get(a) - counts.get(b))
    const [id] = hits.get(keys[0])
    const stem = group(id) + '/' + id.split('.')[0]
    const number = (numbers.get(stem) ?? 0) + 1
    numbers.set(stem, number)
    files.push({ path: stem + '__' + number + '.' + ext, mode, text, marks: [...hits.values()] })
    for (const key of keys) {
      needed.delete(key)
      for (const row of rows) row.hits.delete(key)
    }
  }
  return { files, missing: [...needed] }
}

function writeSuite(directory, files) {
  mkdirSync(directory)
  const ledger = []
  for (const { path, text, mode, marks } of files) {
    mkdirSync(join(directory, path.split('/')[0]), { recursive: true })
    writeFileSync(join(directory, path), text, { flag: 'wx' })
    for (const mark of marks) ledger.push([path, mode, ...mark].join('\t'))
  }
  const header = 'path\tmode\talternative\tstart\tstop\n'
  writeFileSync(join(directory, 'cases.tsv'), header + ledger.sort().join('\n') + '\n')
}

if (import.meta.main) {
  const [, , directory, pool] = process.argv
  const inputs = pool ? JSON.parse(readFileSync(pool, 'utf8')) : discover()
  const whitespace = collect([['tsx', '<A>\n\t <B/>\n</A>;']])
  const { files, missing } = select([...inputs, ...whitespace])
  console.log(JSON.stringify({ files: files.length, missing }))
  if (directory) {
    assert.deepEqual(missing, [], 'Missing committed alternatives')
    writeSuite(directory, files)
  }
}
