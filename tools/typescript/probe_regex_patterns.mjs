import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { ts } from './oracle.mjs'
import { patternCases } from './pattern_cases.mjs'
import { regexCases } from './regex_cases.mjs'
import { sourceView } from './source.mjs'

const k = ts.SyntaxKind
const rows = new Map()

function add(text, whole) {
  const view = sourceView({ text })
  const scanner = ts.createScanner(ts.ScriptTarget.ESNext, true, ts.LanguageVariant.Standard, text)
  const errors = []
  function boundary(i, end) {
    const unit = text.charCodeAt(i)
    if (0xdc00 <= unit && unit <= 0xdfff) return view.offset(i + (end ? 1 : -1))
    return view.offset(i)
  }
  scanner.setOnError(({ code, category }, length) => {
    if (category !== ts.DiagnosticCategory.Error) return
    const start = scanner.getTextPos()
    errors.push([code, boundary(start, false), boundary(start + length, length > 0)])
  })
  assert.ok([k.SlashToken, k.SlashEqualsToken].includes(scanner.scan()), text)
  assert.equal(scanner.reScanSlashToken(true), k.RegularExpressionLiteral, text)
  if (scanner.isUnterminated()) {
    assert.ok(!whole, text)
    return
  }
  const raw = scanner.getTokenText()
  if (whole) assert.equal(raw, text)
  if (rows.has(raw)) assert.deepEqual(errors, rows.get(raw), raw)
  rows.set(raw, errors)
}

for (const raw of regexCases()) add(raw, false)
for (const raw of patternCases()) add(raw, true)
const input = [...rows.keys()].map(raw => Buffer.from(raw).join(' ') + '\n').join('')
const lines = execFileSync('env', [
  '-u', 'GIT_DIR', '-u', 'GIT_INDEX_FILE', '-u', 'GIT_WORK_TREE',
  'lake', 'env', 'lean', '--run', '../tools/typescript/RegexIssues.lean',
], { cwd: new URL('../../lean/', import.meta.url), input, encoding: 'utf8' }).trimEnd().split('\n')
assert.equal(lines.length, rows.size)
const differences = []
for (const [i, [raw, expected]] of [...rows].entries()) {
  const actual = JSON.parse(lines[i])
  if (JSON.stringify(actual) !== JSON.stringify(expected)) {
    differences.push(JSON.stringify({ raw, expected, actual }))
  }
}
assert.equal(differences.length, 0, differences.slice(0, 30).join('\n'))
console.log('Matched regex diagnostics in scanner order on ' + rows.size + ' literals')
