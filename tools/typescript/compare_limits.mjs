import assert from 'node:assert/strict'
import { compareAccepted, fileComparisons, leanTrees } from './compare_tree.mjs'
import { checkNesting, limitFixtures } from './fixtures.mjs'
import { compareRows, parserDepth } from './rules.mjs'
import { parseBytes } from './source.mjs'

function compareLimit(fixture, full, capped) {
  const { path, bytes, exhausted } = fixture
  const { checked, ...raw } = full
  compareAccepted(parseBytes(path, bytes), raw, bytes)
  assert.equal(checked, null, `${path} failed a post-parse check`)
  checkNesting(fixture, raw.marks)
  assert.deepEqual(capped, exhausted ? { error: 'exhausted' } : full, path)
  return fileComparisons(fixture, capped).rows
}

if (import.meta.main) {
  const depth = parserDepth()
  const files = limitFixtures(process.env.ONLY)
  const full = leanTrees(files, true)
  const capped = leanTrees(files, true, depth)
  const rows = files.flatMap((fixture, i) => {
    try {
      return compareLimit(fixture, full[i], capped[i])
    } catch (cause) {
      const only = fixture.path.split('.')[0]
      throw new Error(`${fixture.path} at depth ${depth}\nRun make ts-limits ONLY=${only}`, { cause })
    }
  })
  compareRows(rows)
  console.log(`Compared ${files.length} valid files with and without the parser depth limit of ${depth}`)
}
