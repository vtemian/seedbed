import assert from 'node:assert/strict'
import { numericDiagnostics } from './number.mjs'
import { ts } from './oracle.mjs'
import { sourceView } from './source.mjs'
import { stringDiagnostics } from './string.mjs'

const k = ts.SyntaxKind
export const scannerGoals = Object.freeze([
  'normal', 'regex', 'typeDelimiter', 'jsxTag',
  'templateStart', 'templateContinuation', 'taggedTemplateContinuation',
  'jsxChild', 'jsxAttribute', 'jsdocNamepath',
])

const tokens = {
  [k.Identifier]: 'identifier', [k.PrivateIdentifier]: 'privateIdentifier',
  [k.NumericLiteral]: 'numericLiteral', [k.BigIntLiteral]: 'bigIntLiteral',
  [k.StringLiteral]: 'stringLiteral', [k.RegularExpressionLiteral]: 'regex',
  [k.NoSubstitutionTemplateLiteral]: 'noSubstitutionTemplateLiteral', [k.TemplateHead]: 'templateHead',
  [k.TemplateMiddle]: 'templateMiddle', [k.TemplateTail]: 'templateTail',
  [k.JsxText]: 'jsxText', [k.JsxTextAllWhiteSpaces]: 'jsxTextAllWhiteSpaces',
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

export function tokenName(id) {
  assert.ok(Number.isInteger(id) && Object.hasOwn(tokens, id), `Unsupported token kind ${id}`)
  return tokens[id]
}

function jsxName(node) {
  let name = node
  while (name.parent?.kind === k.PropertyAccessExpression && name.parent.expression === name) {
    name = name.parent
  }
  if (name.parent?.kind === k.JsxNamespacedName) name = name.parent
  const owner = name.parent
  return owner?.tagName === name || (owner?.kind === k.JsxAttribute && owner.name === name)
}

export function jsxGoal(node) {
  const p = node.parent
  if (!p) return
  if (node.kind === k.JsxText || node.kind === k.LessThanSlashToken) return 'jsxChild'
  if ((ts.isIdentifier(node) || node.kind === k.ThisKeyword) && jsxName(node)) return 'jsxTag'
  if (ts.isStringLiteral(node) && ts.isJsxAttribute(p)) return 'jsxAttribute'
  const opening = ts.isJsxOpeningElement(p) || ts.isJsxOpeningFragment(p)
  const self = ts.isJsxSelfClosingElement(p)
  if (node.kind === k.GreaterThanToken && node.end === p.end &&
      (opening || self || ts.isJsxClosingElement(p) || ts.isJsxClosingFragment(p))) return 'jsxTag'
  if (node.pos === p.pos && ((node.kind === k.LessThanToken && (opening || self)) ||
      (node.kind === k.OpenBraceToken && ts.isJsxExpression(p)))) {
    const owner = opening ? p.parent.parent : p.parent
    if (ts.isJsxAttribute(owner)) return 'jsxAttribute'
    if (ts.isJsxElement(owner) || ts.isJsxFragment(owner)) return 'jsxChild'
    return 'normal'
  }
}

export function identifierToken(node, raw) {
  assert.ok(ts.isIdentifier(node) || ts.isPrivateIdentifier(node))
  assert.equal(typeof node.text, 'string', 'Identifier text')
  const hash = raw.startsWith('#')
  assert.equal(node.text.startsWith('#'), hash, 'Identifier hash')
  if (hash) {
    const jsx = jsxName(node)
    const meta = node.parent?.kind === k.MetaProperty && node.parent.name === node
    if (jsx || meta) assert.ok(ts.isIdentifier(node), 'Expected identifier name')
    return jsx ? k.Identifier : k.PrivateIdentifier
  }
  assert.ok(ts.isIdentifier(node), 'Missing hash in private name')
  return ts.stringToToken(node.text) ?? k.Identifier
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
  1010: 'unterminatedComment', 1127: 'unexpectedByte', 1490: 'nonTextFile',
  1160: 'unterminatedTemplate', 1161: 'unterminatedRegex',
  1381: 'unexpectedJsxRightBrace', 1382: 'unexpectedJsxGreater',
  1185: 'conflictMarker', 18026: 'misplacedHashbang',
}

function scanner(file, skipTrivia, text = file.text) {
  const s = ts.createScanner(ts.ScriptTarget.ESNext, skipTrivia, file.languageVariant, text)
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

function scanGoal(s, goal) {
  if (goal === 'jsxChild') return s.scanJsxToken()
  if (goal === 'jsxAttribute') return s.scanJsxAttributeValue()
  const kind = s.scan()
  if (goal === 'normal' || goal === 'jsdocNamepath') return s.reScanGreaterToken()
  if (goal === 'regex') return s.reScanSlashToken()
  if (goal === 'jsxTag') return s.scanJsxIdentifier()
  if (goal === 'templateStart') {
    if ((kind === k.TemplateHead || kind === k.NoSubstitutionTemplateLiteral) &&
        (s.getTokenFlags() & ts.TokenFlags.ContainsInvalidEscape)) {
      return s.reScanTemplateToken(false)
    }
  } else if (goal === 'templateContinuation' || goal === 'taggedTemplateContinuation') {
    if (kind === k.CloseBraceToken) return s.reScanTemplateToken(goal === 'taggedTemplateContinuation')
  } else if (goal === 'typeDelimiter') {
    if (kind === k.LessThanLessThanToken) return s.reScanLessThanToken()
    if (kind === k.QuestionQuestionToken) return s.reScanQuestionToken()
    if (kind === k.AsteriskEqualsToken) {
      assert.equal(s.reScanAsteriskEqualsToken(), k.EqualsToken)
      assert.equal(s.getTokenText(), '*')
      return k.AsteriskToken
    }
  } else assert.fail(`Unknown lexical goal ${goal}`)
  return kind
}

function jsdocNamepathEnd(file, s, report) {
  const stops = [k.CommaToken, k.CloseBraceToken, k.WhitespaceTrivia, k.EndOfFileToken]
  s.setSkipJsDocLeadingAsterisks(true)
  try {
    if (stops.includes(s.scan())) return s.getTokenFullStart()
  } finally {
    s.setSkipJsDocLeadingAsterisks(false)
  }
  let tail = s
  if (file.text.endsWith('-')) {
    tail = scanner(file, true, file.text + ',')
    tail.setTextPos(s.getTokenEnd())
    tail.setOnError(report(tail))
  }
  while (!stops.includes(tail.scanJsDocToken())) {
    assert.ok(tail.getTokenEnd() > tail.getTokenFullStart())
  }
  return tail.getTokenFullStart()
}

export function scannerOracle(file, view) {
  const { offset, utf16 } = view
  const s = scanner(file, true)
  const raw = scanner(file, false)
  return (byte, goal) => {
    const pos = utf16(byte)
    s.setTextPos(pos)
    let error
    const report = current => ({ code }) => {
      if (error) return
      assert.ok(scannerDiagnostics[code], `Unexpected scanner diagnostic TS${code}`)
      error = `error\t${scannerDiagnostics[code]}\t${offset(current.getTextPos())}`
    }
    s.setOnError(report(s))
    const kind = scanGoal(s, goal)
    if (error) return error
    assert.ok(tokens[kind], `Unsupported scanner token ${kind}`)
    const start = s.getTokenStart()
    const line = Number(s.hasPrecedingLineBreak())
    const flags = s.getTokenFlags()
    const path = goal === 'jsdocNamepath' && kind === k.ModuleKeyword
    const end = path ? jsdocNamepathEnd(file, s, report) : s.getTokenEnd()
    if (error) return error
    const row = [path ? 'jsdocNamepath' : tokens[kind], offset(start), offset(end), line,
      leading(raw, offset, pos, start)]
    const fixed = (flags & ts.TokenFlags.UnicodeEscape) !== 0
    const braced = (flags & ts.TokenFlags.ExtendedUnicodeEscape) !== 0
    if (fixed || braced) row.push(Number(fixed), Number(braced))
    return row.join('\t')
  }
}

function splitKinds(owner, child, from) {
  if (owner.kind === k.JSDocAllType && !child && from === owner.pos) {
    return ['starAssign', 'star']
  }
  if (owner.kind === k.JSDocNullableType && !owner.postfix &&
      child === owner.type && from === owner.pos) {
    return ['nullish', 'question']
  }
  const args = owner.typeArguments
  if (child?.kind === k.SyntaxList && args?.[0]?.kind === k.FunctionType &&
      args.pos === child.pos && args.end === child.end && args[0].pos === child.pos) {
    return ['leftShift', 'less']
  }
  assert.fail(`Unexplained gap in ${k[owner.kind]} at ${from}`)
}

export function sourceChildren(file, node) {
  if (ts.isJsxClosingElement(node) || ts.isJsxClosingFragment(node)) {
    const children = node.getChildren(file)
    const [left, slash] = children
    if (left.kind === k.LessThanSlashToken) return children
    const start = node.pos
    assert.deepEqual([left.kind, left.pos, left.end, slash.kind, slash.pos, slash.end],
      [k.LessThanToken, start, start + 1, k.SlashToken, start + 1, start + 2])
    assert.equal(file.text.slice(start, slash.end), '</')
    const pair = Object.assign(Object.create(Object.getPrototypeOf(left)), left,
      { kind: k.LessThanSlashToken, end: slash.end })
    return [pair, ...children.slice(2)]
  }
  if (ts.isThrowStatement(node) && ts.isIdentifier(node.expression) &&
      node.expression.pos === node.expression.end && node.expression.text === '') {
    return node.getChildren(file).filter(child => child !== node.expression)
  }
  if (!ts.isTypeParameterDeclaration(node) || !node.expression || !node.default) return node.getChildren(file)
  assert.equal(node.constraint, undefined)
  assert.ok(node.name.end <= node.expression.pos && node.expression.end <= node.default.pos)
  const ordered = Object.assign(Object.create(Object.getPrototypeOf(node)), node, {
    default: node.expression, expression: node.default,
  })
  return ordered.getChildren(file)
}

export function compareTrace(file, trace, root = file) {
  assert.equal(file.parseDiagnostics.length, 0, 'Cannot compare a recovered tree')
  assert.ok(Array.isArray(trace), 'Missing scanner trace')
  const view = sourceView(file)
  const scan = scannerOracle(file, view)
  let pos = root === file ? 0 : view.offset(root.getFullStart())
  let index = 0
  let eof = false

  function consume(fullStart, expectedKind, range, requiredGoal) {
    const label = `${file.fileName} token ${index} at byte ${pos}`
    assert.ok(!eof, `Unexpected leaf after EOF in ${label}`)
    const row = trace[index++]
    assert.ok(Array.isArray(row) && row.length === 2, `Missing or malformed trace entry in ${label}`)
    const [goal, expected] = row
    assert.equal(view.offset(fullStart), pos, `Full start of ${label}`)
    if (requiredGoal) assert.equal(goal, requiredGoal, `Goal of ${label}`)
    const actual = scan(pos, goal)
    assert.equal(actual, expected, `${label} with goal ${goal}`)
    const [kind, start, end] = actual.split('\t')
    assert.equal(kind, expectedKind, `Leaf kind of ${label}`)
    assert.deepEqual([Number(start), Number(end)], range, `Leaf range of ${label}`)
    pos = Number(end)
    eof = kind === 'eof'
  }

  function gap(owner, from, child) {
    const to = child ? child.pos : owner.end
    if (from === to) return
    assert.ok(from < to, `Overlapping children of ${k[owner.kind]}`)
    const [whole, first] = splitKinds(owner, child, from)
    const stop = view.offset(to)
    const [kind, start, end] = scan(view.offset(from), 'normal').split('\t')
    assert.deepEqual([kind, Number(start), Number(end)], [whole, stop - 1, stop + 1],
      `Expected a split ${whole} at byte ${stop - 1}`)
    consume(from, first, [stop - 1, stop], 'typeDelimiter')
  }

  function visit(node) {
    if (node.kind === k.JSDocNamepathType) {
      assert.equal(node.type, undefined)
      assert.equal(sourceChildren(file, node).length, 0)
      const start = ts.skipTrivia(file.text, node.pos)
      return consume(node.pos, 'jsdocNamepath', [view.offset(start), view.offset(node.end)], 'jsdocNamepath')
    }
    if (ts.isToken(node)) {
      const leaf = ts.isIdentifier(node) || ts.isPrivateIdentifier(node)
        ? identifierToken(node, view.raw(node))
        : node.kind === k.JsxText && node.containsOnlyTriviaWhiteSpaces ? k.JsxTextAllWhiteSpaces : node.kind
      consume(node.getFullStart(), tokenName(leaf), view.span(node))
      return
    }
    let from = node.pos
    for (const child of sourceChildren(file, node)) {
      gap(node, from, child)
      visit(child)
      from = child.end
    }
    gap(node, from)
  }

  visit(root)
  if (root === file) {
    assert.ok(eof, 'Missing EOF leaf')
    assert.equal(pos, view.offset(file.text.length), 'Trace ends before source')
  } else assert.equal(pos, view.offset(root.end), 'Trace ends outside subtree')
  assert.equal(trace.length, index, 'Trace token count')
}
