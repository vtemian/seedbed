import assert from 'node:assert/strict'
import { parse, ts } from './oracle.mjs'
import { sourceView } from './source.mjs'

const k = ts.SyntaxKind
const prefix = 'x; /*🍐*/\n'
const base = Buffer.byteLength(prefix)

for (const name of ['punctuation.ts', 'punctuation.tsx']) {
  const jsx = name.endsWith('.tsx')
  function check(text, tokens, errors = []) {
    const file = parse(name, prefix + text)
    const { offset } = sourceView(file)
    const s = ts.createScanner(ts.ScriptTarget.ESNext, true, file.languageVariant, file.text)
    s.setScriptKind(file.scriptKind)
    s.setTextPos(2)
    const diagnostics = []
    s.setOnError(({ code }) => diagnostics.push([code, offset(s.getTextPos())]))
    let full = 2
    for (const [at, kind, raw = ts.tokenToString(kind)] of tokens) {
      const initial = s.scan()
      if (raw.startsWith('>')) {
        assert.deepEqual([initial, s.getTokenText()], [k.GreaterThanToken, '>'], text)
      }
      const actual = kind === k.RegularExpressionLiteral ? s.reScanSlashToken() : s.reScanGreaterToken()
      const end = base + at + Buffer.byteLength(raw)
      assert.deepEqual([actual, s.getTokenText(), offset(s.getTokenFullStart()),
        offset(s.getTokenStart()), offset(s.getTextPos())], [kind, raw, full, base + at, end], text)
      if (full === 2) assert.ok(s.hasPrecedingLineBreak(), text)
      full = end
    }
    assert.deepEqual(diagnostics, errors, text)
  }

  const spellings = new Set()
  for (let kind = k.FirstPunctuation; kind <= k.LastPunctuation; kind++) {
    const raw = ts.tokenToString(kind)
    assert.ok(raw && raw.length <= 4)
    if (kind === k.HashToken || kind === k.BacktickToken || (!jsx && kind === k.LessThanSlashToken)) continue
    check(raw, [[0, kind]])
    spellings.add(raw)
  }
  assert.equal(spellings.size, jsx ? 59 : 58)

  for (const digit of '0123456789') {
    check('?.' + digit, [[0, k.QuestionToken], [1, k.NumericLiteral, '.' + digit]])
  }
  for (const tail of ['٣', '𝟏', '\\u0030', '\n1', '/*c*/1']) check('?.' + tail, [[0, k.QuestionDotToken]])
  check('?/*c*/.5', [[0, k.QuestionToken], [6, k.NumericLiteral, '.5']])
  check('?...', [[0, k.QuestionDotToken], [2, k.DotToken], [3, k.DotToken]])
  check('....5', [[0, k.DotDotDotToken], [3, k.NumericLiteral, '.5']])
  check('>>>==', [[0, k.GreaterThanGreaterThanGreaterThanEqualsToken], [4, k.EqualsToken]])
  check('>/**/>>=', [[0, k.GreaterThanToken], [5, k.GreaterThanGreaterThanEqualsToken]])
  check('</=', jsx ? [[0, k.LessThanSlashToken], [2, k.EqualsToken]] :
    [[0, k.LessThanToken], [1, k.SlashEqualsToken]])
  check('</**/>', [[0, k.LessThanToken], [5, k.GreaterThanToken]])
  check('</*', [[0, k.LessThanToken], [3, k.EndOfFileToken, '']], [[1010, base + 3]])
  check('<//x\n>', jsx ? [[0, k.LessThanSlashToken], [2, k.SlashToken], [3, k.Identifier, 'x'],
    [5, k.GreaterThanToken]] : [[0, k.LessThanToken], [5, k.GreaterThanToken]])
  check('/*c*//=/=x/', [[5, k.SlashEqualsToken], [7, k.RegularExpressionLiteral, '/=x/']])
  check('//x\n/=x/', [[4, k.RegularExpressionLiteral, '/=x/']])
  check('#x', [[0, k.PrivateIdentifier, '#x']])
  check('#', [[0, k.PrivateIdentifier, '#']], [[1127, base]])
  check('`', [[0, k.NoSubstitutionTemplateLiteral, '`']], [[1160, base + 1]])

  const file = parse(name, 'a?.3:4; a?./*x*/b; a/*c*//=/=x/;')
  assert.deepEqual(file.parseDiagnostics, [])
  const [conditional, access, assignment] = file.statements.map(s => s.expression)
  assert.equal(conditional.kind, k.ConditionalExpression)
  assert.equal(access.questionDotToken.kind, k.QuestionDotToken)
  assert.equal(assignment.operatorToken.kind, k.SlashEqualsToken)
  assert.equal(assignment.right.kind, k.RegularExpressionLiteral)
}

if (import.meta.main) console.log('TypeScript punctuation probes passed')
