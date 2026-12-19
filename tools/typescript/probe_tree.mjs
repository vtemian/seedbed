import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { parse } from './oracle.mjs'
import { projectTree } from './tree.mjs'

const arrow = 'const id = <T,>(x: T) => x;'
const bare = 'const id = <T>(x: T) => x;'
const cases = [
  ['ts', ''],
  ['tsx', ' //x\r\n/*🍐*/ '],
  ['ts', 'if (ok) /x/g.test(s);'],
  ['ts', 'f(ok) / x / g;'],
  ['ts', 'const box: Box<Box<number>> = value;'],
  ['ts', 'const n = a >> b;'],
  ['ts', bare],
  ['ts', arrow],
  ['tsx', arrow],
  ['tsx', 'const id = < T , >( x : T ) => x;'],
  ['tsx', 'const view = <Box<T> x={id<T>(a)} />;'],
  ['tsx', '/*🍐*/ const n = (1); f(); <A />; //α'],
  ['tsx', bare, 'syntaxError', 10, 1382],
  ['ts', 'const x = 1; )', 'syntaxError', 13, 1128],
  ['ts', 'if (ok) /x', 'unterminatedRegex', 8, 1161],
]
const env = { ...process.env }
for (const key of ['GIT_DIR', 'GIT_INDEX_FILE', 'GIT_WORK_TREE']) delete env[key]
const output = execFileSync('lake', ['env', 'lean', '--run', '../tools/typescript/TreeProbe.lean'], {
  cwd: new URL('../../lean/', import.meta.url), encoding: 'utf8', env, timeout: 60000,
  input: cases.map(([mode, text]) => [mode, ...Buffer.from(text)].join(' ')).join('\n') + '\n',
})
const lines = output.split(/\r?\n/)
assert.equal(lines.pop(), '', 'Lean tree probe missing final newline')
assert.equal(lines.length, cases.length, 'Lean tree result count')
const kinds = new Set()
function visit(value) {
  if (!value || typeof value !== 'object') return
  if (value.kind) kinds.add(value.kind)
  for (const child of Object.values(value)) visit(child)
}
for (const [i, [mode, text, error, offset, code]] of cases.entries()) {
  const file = parse(`probe${i}.${mode}`, text)
  const result = JSON.parse(lines[i])
  if (error) {
    assert.ok(file.parseDiagnostics.some(d => d.code === code), text)
    assert.throws(() => projectTree(file), /Cannot project a recovered tree/)
    assert.deepEqual(result, { error, offset }, text)
    continue
  }
  assert.deepEqual(file.parseDiagnostics, [], text)
  assert.deepEqual(result.tree, projectTree(file), `${mode} ${text}`)
  visit(result.tree)
  if (text === arrow || text === bare) {
    assert.deepEqual(result.marks.filter(([id]) => id === 'arrow_function.generic'),
      [['arrow_function.generic', 10, text.length - 1]], text)
  }
}
assert.equal(kinds.size, 26, 'Missing tree kind')
const changed = parse('changed.ts', 'const x = 1;')
changed.statements[0].newField = undefined
assert.throws(() => projectTree(changed), /VariableStatement fields/)
delete changed.statements[0].newField
changed.statements[0].declarationList.flags = 0
assert.throws(() => projectTree(changed), /VariableDeclarationList flags/)
console.log(`${cases.length} tree probes cover ${kinds.size} kinds in Lean and TypeScript`)
