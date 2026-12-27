import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'

const rules = new Map([
  ['tuple_check.optional_rest', [190, 5085]],
  ['tuple_check.trailing_optional', [191, 5086]],
  ['tuple_check.misplaced_rest', [192, 5087]],
  ['jsdoc_type_check.documentation_only', [324, 8020]],
  ['jsdoc_type_check.prefix', [325, 17020]],
  ['jsdoc_type_check.postfix', [326, 17019]],
  ['angle_check.assertion', [332, 7059]]
])

// The compiler can mark several nodes with the same start and code.
// The grammar's preorder selects the outer wrapper for number!!.
const probes = [
  ['ts', 'let x:number?; let y:*;', 'issue 6 326 13'],
  ['tsx', 'let x:*!;', 'issue 6 324 7'],
  ['ts', 'let x:/*π*/number!!;', 'issue 12 326 20'],
  ['tsx', 'let x:number!!!;', 'issue 6 326 15'],
  ['ts', 'let x:[x: /*π*/...boolean[]];', 'issue 16 192 28'],
  ['tsx', 'let x:[...xs?: number[]?];', 'issue 7 190 24'],
  ['ts', 'let x:[...xs?: ...number[]];', 'issue 7 190 26'],
  ['ts', 'let x:[x: (number | string)?];', 'issue 10 191 28'],
  ['tsx', 'let x:[x: number | string?];', 'issue 19 326 26'],
  ['ts', 'let x:[?number];', 'issue 7 325 14'],
  ['tsx', 'let x:[...type: (number | string)[]];', 'ok'],
  ['ts', 'let x:[x: [inner?: number]];', 'ok'],
  ['cts', 'const x = <number>1;', 'issue 10 332 19'],
  ['ts', 'const x = <number>1;', 'ok'],
  ['d.ts', 'type T = [x: string?];', 'issue 13 191 20'],
  ['d.mts', 'declare const x: number;', 'ok'],
  ['d.cts', 'declare const x: !number;', 'issue 17 325 24'],
  ['ts', 'let x:*; let y = ;', 'error 1109 17']
]

function sharedCases() {
  const dir = new URL('../../crates/seedbed_typescript/resources/checks/', import.meta.url)
  const rows = readFileSync(new URL('cases.tsv', dir), 'utf8').trimEnd().split('\n').slice(1)
  const cases = []
  const covered = new Set()
  for (const line of rows) {
    const [path, , , name, expected] = line.split('\t')
    if (!rules.has(name)) continue
    const [start, end] = expected.split(':')
    const pass = expected === 'pass'
    covered.add(name + '/' + pass)
    const result = pass ? 'ok' : `issue ${start} ${rules.get(name)[0]} ${end}`
    cases.push([path.split('/').at(-1).split('.').slice(1).join('.'), readFileSync(new URL(path, dir), 'utf8'), result])
  }
  assert.equal(covered.size, 2 * rules.size, 'Each rule needs a refusal and a near miss')
  return cases
}

function firstIssue(ts, file, later, rank) {
  const byte = i => Buffer.byteLength(file.text.substring(0, i))
  const issues = later.filter(d => rank.has(d.code))
  if (!issues.length) return 'ok'
  issues.sort((a, b) => a.start - b.start || rank.get(a.code) - rank.get(b.code))
  const { start, code } = issues[0]
  const priority = rank.get(code)
  const ends = new Set(issues.filter(d => d.start === start && rank.get(d.code) === priority)
    .map(d => start + d.length))
  let end = ends.values().next().value
  if (ends.size > 1) {
    // Diagnostic order can put the inner wrapper first. Visit the owning
    // nodes in compiler tree order, independently of the expected range.
    function visit(node) {
      if (ends.has(node.end) && ts.skipTrivia(file.text, node.pos) === start) return node
      return node.forEachChild(visit)
    }
    const winner = file.forEachChild(visit)
    assert.ok(winner, 'No compiler node owns a tied diagnostic in ' + file.text)
    end = winner.end
  }
  return `issue ${byte(start)} ${priority} ${byte(end)}`
}

async function reference() {
  const { ts, parse, diagnostics } = await import('../../tools/typescript/oracle.mjs')
  const rank = new Map([...rules.values()].map(([priority, code]) => [code, priority]))
  const cases = [...sharedCases(), ...probes]
  for (const [suffix, text, expected] of cases) {
    const file = parse('input.' + suffix, text)
    const { syntactic, later } = diagnostics(file)
    const byte = i => Buffer.byteLength(text.substring(0, i))
    if (syntactic.length) {
      const first = syntactic[0]
      assert.equal(expected, `error ${first.code} ${byte(first.start)}`, text)
      continue
    }
    assert.equal(firstIssue(ts, file, later, rank), expected, text)
  }
  console.log(JSON.stringify(cases))
}

function compare(binary, cases) {
  assert.ok(cases.length >= probes.length)
  const dir = mkdtempSync(join(tmpdir(), 'seedbed-syntax-'))
  try {
    for (const [suffix, text, expected] of cases) {
      assert.match(suffix, /^(?:d\.)?(?:tsx?|mts|cts)$/)
      const path = join(dir, 'input.' + suffix)
      writeFileSync(path, text)
      const run = spawnSync(binary, [path, '--syntax'], { encoding: 'utf8', timeout: 5000 })
      if (run.error) throw run.error
      assert.equal(run.status, expected === 'ok' ? 0 : 1, text + '\n' + run.stderr)
      assert.equal(run.stdout, expected + '\n', text)
    }
    console.log(`${cases.length} syntax results agree, including UTF-8 byte ranges and priorities`)
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
}

const [binary, input] = process.argv.slice(2)
if (binary === '--reference') await reference()
else compare(binary, input === '--stdin' ? JSON.parse(readFileSync(0, 'utf8')) : probes)
