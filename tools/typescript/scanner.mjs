import assert from 'node:assert/strict'
import { numericDiagnostics } from './number.mjs'
import { ts } from './oracle.mjs'
import { sourceView } from './source.mjs'
import { stringDiagnostics } from './string.mjs'

const k = ts.SyntaxKind
const tokens = {
  [k.Identifier]: 'identifier', [k.PrivateIdentifier]: 'privateIdentifier',
  [k.NumericLiteral]: 'numericLiteral', [k.BigIntLiteral]: 'bigIntLiteral',
  [k.StringLiteral]: 'stringLiteral', [k.RegularExpressionLiteral]: 'regex',
  [k.OpenBraceToken]: 'leftBrace', [k.CloseBraceToken]: 'rightBrace',
  [k.OpenParenToken]: 'leftParen', [k.CloseParenToken]: 'rightParen',
  [k.OpenBracketToken]: 'leftBracket', [k.CloseBracketToken]: 'rightBracket',
  [k.DotToken]: 'dot', [k.DotDotDotToken]: 'ellipsis', [k.SemicolonToken]: 'semicolon',
  [k.CommaToken]: 'comma', [k.QuestionDotToken]: 'questionDot',
  [k.LessThanToken]: 'less', [k.LessThanSlashToken]: 'lessSlash', [k.GreaterThanToken]: 'greater',
  [k.LessThanEqualsToken]: 'lessEqual', [k.GreaterThanEqualsToken]: 'greaterEqual',
  [k.EqualsEqualsToken]: 'equalEqual', [k.ExclamationEqualsToken]: 'notEqual',
  [k.EqualsEqualsEqualsToken]: 'strictEqual', [k.ExclamationEqualsEqualsToken]: 'strictNotEqual',
  [k.EqualsGreaterThanToken]: 'arrow', [k.PlusToken]: 'plus', [k.MinusToken]: 'minus',
  [k.AsteriskToken]: 'star', [k.AsteriskAsteriskToken]: 'power',
  [k.SlashToken]: 'slash', [k.PercentToken]: 'percent',
  [k.PlusPlusToken]: 'increment', [k.MinusMinusToken]: 'decrement',
  [k.LessThanLessThanToken]: 'leftShift', [k.GreaterThanGreaterThanToken]: 'rightShift',
  [k.GreaterThanGreaterThanGreaterThanToken]: 'unsignedRightShift',
  [k.AmpersandToken]: 'ampersand', [k.BarToken]: 'bar', [k.CaretToken]: 'caret',
  [k.ExclamationToken]: 'bang', [k.TildeToken]: 'tilde',
  [k.AmpersandAmpersandToken]: 'logicalAnd', [k.BarBarToken]: 'logicalOr',
  [k.QuestionToken]: 'question', [k.ColonToken]: 'colon', [k.AtToken]: 'at',
  [k.QuestionQuestionToken]: 'nullish', [k.BacktickToken]: 'backtick', [k.HashToken]: 'hash',
  [k.EqualsToken]: 'equal', [k.PlusEqualsToken]: 'plusAssign', [k.MinusEqualsToken]: 'minusAssign',
  [k.AsteriskEqualsToken]: 'starAssign', [k.AsteriskAsteriskEqualsToken]: 'powerAssign',
  [k.SlashEqualsToken]: 'slashAssign', [k.PercentEqualsToken]: 'percentAssign',
  [k.LessThanLessThanEqualsToken]: 'leftShiftAssign',
  [k.GreaterThanGreaterThanEqualsToken]: 'rightShiftAssign',
  [k.GreaterThanGreaterThanGreaterThanEqualsToken]: 'unsignedRightShiftAssign',
  [k.AmpersandEqualsToken]: 'ampersandAssign', [k.BarEqualsToken]: 'barAssign',
  [k.BarBarEqualsToken]: 'logicalOrAssign', [k.AmpersandAmpersandEqualsToken]: 'logicalAndAssign',
  [k.QuestionQuestionEqualsToken]: 'nullishAssign', [k.CaretEqualsToken]: 'caretAssign',
  [k.EndOfFileToken]: 'eof',
}

export function punctuationKind(id) {
  assert.ok(Number.isInteger(id) && id >= k.FirstPunctuation && id <= k.LastPunctuation,
    `Expected punctuation kind, got ${id}`)
  assert.ok(tokens[id], `Unsupported punctuation kind ${id}`)
  return tokens[id]
}

for (let id = k.FirstKeyword; id <= k.LastKeyword; id++) {
  const word = ts.tokenToString(id)
  tokens[id] = 'kw' + word[0].toUpperCase() + word.slice(1)
}
const trivia = {
  [k.WhitespaceTrivia]: 'space', [k.NewLineTrivia]: 'lineTerminator',
  [k.SingleLineCommentTrivia]: 'lineComment', [k.MultiLineCommentTrivia]: 'blockComment',
  [k.ShebangTrivia]: 'hashbang',
}
export const scannerDiagnostics = {
  ...numericDiagnostics,
  ...stringDiagnostics,
  1010: 'unterminatedComment', 1127: 'unexpectedByte', 1161: 'unterminatedRegex',
  1185: 'conflictMarker', 18026: 'misplacedHashbang',
}

function scanner(file, skipTrivia) {
  const s = ts.createScanner(ts.ScriptTarget.ESNext, skipTrivia, file.languageVariant, file.text)
  s.setScriptKind(file.scriptKind)
  s.setJSDocParsingMode(ts.JSDocParsingMode.ParseNone)
  return s
}

function leading(raw, offset, pos, start) {
  raw.setTextPos(pos)
  const parts = []
  function append(kind, from, to) {
    const last = parts.at(-1)
    if (kind === k.WhitespaceTrivia && last?.kind === kind && last.to === from) {
      last.to = to
      return
    }
    const flag = kind === k.MultiLineCommentTrivia
      ? `:${Number(ts.computeLineStarts(raw.getTokenText()).length > 1)}` : ''
    parts.push({ kind, from, to, flag })
  }
  while (raw.getTextPos() < start) {
    const kind = raw.scan()
    const p = raw.getTokenStart()
    const q = raw.getTokenEnd()
    for (let i = raw.getTokenFullStart(); i < p; i++) {
      const ch = raw.getText().charCodeAt(i)
      assert.ok(ch === 0x85 || ch === 0x2028 || ch === 0x2029, `Unexpected trivia gap at ${i}`)
      append(ch === 0x85 ? k.WhitespaceTrivia : k.NewLineTrivia, i, i + 1)
    }
    if (p === start) break
    assert.ok(trivia[kind] && p < q && q <= start, `Unexpected trivia ${kind} at ${p}`)
    append(kind, p, q)
  }
  return parts.map(({ kind, from, to, flag }) =>
    `${trivia[kind]}@${offset(from)}:${offset(to)}${flag}`).join(',')
}

export function scannerOracle(file, view) {
  const { offset, utf16 } = view
  const s = scanner(file, true)
  const raw = scanner(file, false)
  return (byte, goal) => {
    const pos = utf16(byte)
    s.setTextPos(pos)
    let error
    s.setOnError(({ code }) => {
      if (error) return
      assert.ok(scannerDiagnostics[code], `Unexpected scanner diagnostic TS${code}`)
      error = `error\t${scannerDiagnostics[code]}\t${offset(s.getTextPos())}`
    })
    let kind = s.scan()
    if (goal === 'normal') kind = s.reScanGreaterToken()
    else if (goal === 'regex') kind = s.reScanSlashToken()
    else if (goal === 'jsxTag') kind = s.scanJsxIdentifier()
    else {
      assert.equal(goal, 'typeDelimiter', `Unknown lexical goal ${goal}`)
      if (kind === k.LessThanLessThanToken) kind = s.reScanLessThanToken()
      else if (kind === k.QuestionQuestionToken) kind = s.reScanQuestionToken()
      else if (kind === k.AsteriskEqualsToken) {
        assert.equal(s.reScanAsteriskEqualsToken(), k.EqualsToken)
        assert.equal(s.getTokenText(), '*')
        kind = k.AsteriskToken
      }
    }
    if (error) return error
    assert.ok(tokens[kind], `Unsupported scanner token ${kind}`)
    const start = s.getTokenStart()
    const line = Number(s.hasPrecedingLineBreak())
    const row = [tokens[kind], offset(start), offset(s.getTokenEnd()), line,
      leading(raw, offset, pos, start)]
    const flags = s.getTokenFlags()
    const fixed = (flags & ts.TokenFlags.UnicodeEscape) !== 0
    const braced = (flags & ts.TokenFlags.ExtendedUnicodeEscape) !== 0
    if (fixed || braced) row.push(Number(fixed), Number(braced))
    return row.join('\t')
  }
}

export function compareTrace(file, trace) {
  assert.equal(file.parseDiagnostics.length, 0, 'Cannot compare a recovered tree')
  assert.ok(Array.isArray(trace), 'Missing scanner trace')
  const view = sourceView(file)
  const scan = scannerOracle(file, view)
  let pos = 0
  let index = 0
  let eof = false

  function visit(node) {
    if (!ts.isToken(node)) {
      for (const child of node.getChildren(file)) visit(child)
      return
    }
    const label = `${file.fileName} token ${index} at byte ${pos}`
    assert.ok(!eof, `Unexpected leaf after EOF in ${label}`)
    const row = trace[index++]
    assert.ok(Array.isArray(row) && row.length === 2, `Missing or malformed trace entry in ${label}`)
    const [goal, expected] = row
    assert.equal(view.offset(node.getFullStart()), pos, `Full start of ${label}`)
    const actual = scan(pos, goal)
    assert.equal(actual, expected, `${label} with goal ${goal}`)
    const [kind, start, end] = actual.split('\t')
    const leaf = node.kind === k.Identifier ? ts.stringToToken(node.text) ?? k.Identifier : node.kind
    assert.equal(kind, tokens[leaf], `Leaf kind of ${label}`)
    assert.deepEqual([Number(start), Number(end)], view.span(node), `Leaf range of ${label}`)
    pos = Number(end)
    eof = node.kind === k.EndOfFileToken
  }

  visit(file)
  assert.ok(eof, 'Missing EOF leaf')
  assert.equal(pos, view.offset(file.text.length), 'Trace ends before source')
  assert.equal(trace.length, index, 'Trace token count')
}
