import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { branchWitnesses } from './branch_witnesses.mjs'
import { fullFixtures } from './full_fixtures.mjs'
import { projectFull } from './full_tree.mjs'
import { parse, ts } from './oracle.mjs'
import { compareParsedSources, compareSourceFile } from './source_files.mjs'

function compareDirectSelfClosing({ file, tree, trace, marks }, layouts) {
  compareSourceFile(file, layouts)
  const source = parse(file.name, file.text)
  const root = source.statements[0].expression
  assert.ok(ts.isJsxSelfClosingElement(root))
  const stop = Buffer.byteLength(file.text)
  assert.deepEqual(projectFull(source, layouts, root), tree)
  assert.deepEqual(file.trace.slice(0, -1), trace)
  assert.deepEqual(marks[0], ['jsx_self_closing_element.tag', 0, stop])
  const same = file.marks.findIndex(([id, start, end]) =>
    id === 'jsx_element.tag' && start === 0 && end === stop)
  assert.ok(same >= 0)
  assert.ok(marks.slice(1).some(([id]) => id === 'jsx_opening_element.self_closing'))
  assert.deepEqual(file.marks.slice(same + 1, same + marks.length), marks.slice(1))
}

export function compareWitnesses(files) {
  const branches = branchWitnesses()
  const cases = [...files, ...branches]
  const input = cases.map(({ path, text }) => [path, ...Buffer.from(text)].join(' ') + '\n').join('')
  const { schema, sources, self } = JSON.parse(execFileSync('env', [
    '-u', 'GIT_DIR', '-u', 'GIT_INDEX_FILE', '-u', 'GIT_WORK_TREE',
    'lake', 'env', 'lean', '--run', '../tools/typescript/FullTreeProbe.lean', 'witnesses',
  ], { cwd: new URL('../../lean/', import.meta.url), input, encoding: 'utf8', maxBuffer: 128 * 1024 * 1024 }))
  const layouts = new Map(schema)
  compareDirectSelfClosing(self, layouts)
  assert.equal(sources.length, cases.length)
  const errors = []
  let count = 0
  for (const [i, { path, text, marks, inspect }] of cases.entries()) {
    const source = sources[i]
    try {
      assert.equal(source.name, path)
      assert.equal(source.text, text)
      compareSourceFile(source, layouts)
      for (const [id, start, stop] of marks) {
        assert.ok(source.marks.some(([key, p, q]) => key === id && p === start && q === stop),
          `Missing committed ${id} at ${start}:${stop}`)
      }
      if (inspect) inspect(parse(path, text), source)
      else count += marks.length
    } catch (error) {
      errors.push([path, JSON.stringify(text), (error.cause ?? error).message].join(' '))
    }
  }
  assert.equal(errors.length, 0, errors.join('\n'))
  compareParsedSources([...sources, self.file])
  console.log(`Matched ${sources.length + 1} witness files through the Rust source-file entry`)
  console.log(`Matched ${branches.length} optional grammar branches`)
  console.log(`Matched ${count} full alternative and dialect pairs in ${files.length} files`)
}

if (import.meta.main) compareWitnesses(fullFixtures(process.env.ONLY))
