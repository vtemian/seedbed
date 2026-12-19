import assert from 'node:assert/strict'
import { ts } from './oracle.mjs'

const k = ts.SyntaxKind
const tokens = {
  [k.Identifier]: 'identifier', [k.NumericLiteral]: 'integer', [k.RegularExpressionLiteral]: 'regex',
  [k.ConstKeyword]: 'kwConst', [k.IfKeyword]: 'kwIf', [k.NumberKeyword]: 'kwNumber',
  [k.OpenParenToken]: 'leftParen', [k.CloseParenToken]: 'rightParen',
  [k.OpenBraceToken]: 'leftBrace', [k.CloseBraceToken]: 'rightBrace',
  [k.LessThanToken]: 'less', [k.LessThanSlashToken]: 'lessSlash', [k.GreaterThanToken]: 'greater',
  [k.CommaToken]: 'comma', [k.ColonToken]: 'colon', [k.SemicolonToken]: 'semicolon',
  [k.DotToken]: 'dot', [k.EqualsToken]: 'equal', [k.EqualsGreaterThanToken]: 'arrow',
  [k.SlashToken]: 'slash', [k.GreaterThanGreaterThanToken]: 'rightShift', [k.EndOfFileToken]: 'eof',
}
const trivia = {
  [k.WhitespaceTrivia]: 'space', [k.NewLineTrivia]: 'lineTerminator',
  [k.SingleLineCommentTrivia]: 'lineComment', [k.MultiLineCommentTrivia]: 'blockComment',
}
const errors = { 1010: 'unterminatedComment', 1161: 'unterminatedRegex' }

function scanner(file, skipTrivia) {
  const s = ts.createScanner(ts.ScriptTarget.ESNext, skipTrivia, file.languageVariant, file.text)
  s.setScriptKind(file.scriptKind)
  s.setJSDocParsingMode(ts.JSDocParsingMode.ParseNone)
  return s
}

function leading(raw, offset, pos, start) {
  raw.setTextPos(pos)
  const parts = []
  while (raw.getTextPos() < start) {
    const kind = raw.scan()
    const p = raw.getTokenStart()
    const q = raw.getTokenEnd()
    for (let i = raw.getTokenFullStart(); i < p; i++) {
      const ch = raw.getText().charCodeAt(i)
      assert.ok(ch === 0x2028 || ch === 0x2029, `Unexpected trivia gap at ${i}`)
      parts.push(`lineTerminator@${offset(i)}:${offset(i + 1)}`)
    }
    if (p === start) break
    assert.ok(trivia[kind] && p < q && q <= start, `Unexpected trivia ${kind} at ${p}`)
    let part = `${trivia[kind]}@${offset(p)}:${offset(q)}`
    if (kind === k.MultiLineCommentTrivia) {
      part += `:${Number(ts.computeLineStarts(raw.getTokenText()).length > 1)}`
    }
    parts.push(part)
  }
  return parts.join(',')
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
      assert.ok(errors[code], `Unexpected scanner diagnostic TS${code}`)
      error ??= `error\t${errors[code]}\t${offset(s.getTextPos())}`
    })
    let kind = s.scan()
    if (goal === 'normal') kind = s.reScanGreaterToken()
    else if (goal === 'regex') kind = s.reScanSlashToken()
    else if (goal === 'jsxTag') kind = s.scanJsxIdentifier()
    else assert.equal(goal, 'typeDelimiter', `Unknown lexical goal ${goal}`)
    if (error) return error
    assert.ok(tokens[kind], `Unsupported scanner token ${kind}`)
    if (kind === k.NumericLiteral) assert.match(s.getTokenText(), /^[0-9]+$/)
    const start = s.getTokenStart()
    const line = Number(s.hasPrecedingLineBreak())
    return [tokens[kind], offset(start), offset(s.getTokenEnd()), line,
      leading(raw, offset, pos, start)].join('\t')
  }
}
