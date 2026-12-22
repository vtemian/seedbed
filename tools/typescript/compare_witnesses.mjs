import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { fullFixtures } from './full_fixtures.mjs'
import { compareSourceFile } from './source_files.mjs'

export function compareWitnesses(files) {
  const input = files.map(({ path, text }) => [path, ...Buffer.from(text)].join(' ') + '\n').join('')
  const { schema, sources } = JSON.parse(execFileSync('env', [
    '-u', 'GIT_DIR', '-u', 'GIT_INDEX_FILE', '-u', 'GIT_WORK_TREE',
    'lake', 'env', 'lean', '--run', '../tools/typescript/FullTreeProbe.lean', 'witnesses',
  ], { cwd: new URL('../../lean/', import.meta.url), input, encoding: 'utf8', maxBuffer: 128 * 1024 * 1024 }))
  const layouts = new Map(schema)
  assert.equal(sources.length, files.length)
  const errors = []
  let count = 0
  for (const [i, { path, text, marks }] of files.entries()) {
    const source = sources[i]
    try {
      assert.equal(source.name, path)
      assert.equal(source.text, text)
      compareSourceFile(source, layouts)
      for (const [id, start, stop] of marks) {
        assert.ok(source.marks.some(([key, p, q]) => key === id && p === start && q === stop),
          `Missing committed ${id} at ${start}:${stop}`)
      }
      count += marks.length
    } catch (error) {
      errors.push([path, JSON.stringify(text), (error.cause ?? error).message].join(' '))
    }
  }
  assert.equal(errors.length, 0, errors.join('\n'))
  console.log(`Matched ${count} full alternative and dialect pairs in ${files.length} files`)
}

if (import.meta.main) compareWitnesses(fullFixtures(process.env.ONLY))
