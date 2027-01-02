import { readFileSync } from 'node:fs'
import { createRequire } from 'node:module'
import ts from 'typescript'

export function awaitBarrier({ kind }) {
  const flag = ts.TransformFlags.ContainsPossibleTopLevelAwait
  if (!flag || !Number.isInteger(kind) || kind < 0 || kind >= ts.SyntaxKind.Count) {
    throw Error('Expected a TypeScript syntax kind and top-level await flag')
  }
  const children = ts.factory.createNodeArray([{ kind, transformFlags: flag }])
  return (children.transformFlags & flag) === 0
}

export function parserFunctions() {
  if (ts.version !== '5.9.3') throw Error('Expected TypeScript 5.9.3')
  const bundle = readFileSync(createRequire(import.meta.url).resolve('typescript'), 'utf8')
  const start = '((Parser2) => {'
  const finish = '})(Parser || (Parser = {}));'
  const i = bundle.indexOf(start)
  const j = bundle.indexOf(finish)
  if (i < 0 || j < i || bundle.lastIndexOf(start) !== i || bundle.lastIndexOf(finish) !== j) {
    throw Error('Expected one TypeScript parser closure')
  }
  const file = ts.createSourceFile('parser.js', bundle.slice(i, j + finish.length),
    ts.ScriptTarget.Latest, true, ts.ScriptKind.JS)
  if (file.parseDiagnostics.length || file.statements.length !== 1) throw Error('Invalid parser closure')
  const parser = file.statements[0].expression.expression.expression
  if (!ts.isArrowFunction(parser) || !ts.isBlock(parser.body)) throw Error('Missing parser body')
  const functions = new Map()
  for (const stmt of parser.body.statements) {
    if (!ts.isFunctionDeclaration(stmt)) continue
    const name = stmt.name.text
    if (functions.has(name)) throw Error(`Duplicate parser function ${name}`)
    functions.set(name, stmt)
  }
  return functions
}

function directKinds(call) {
  const name = call.expression.text
  if (name === 'parseBreakOrContinueStatement') {
    const [arg] = call.arguments
    if (!ts.isNumericLiteral(arg)) throw Error('Expected jump kind')
    return [Number(arg.text)]
  }
  if (name === 'parseForOrForInOrForOfStatement') {
    return [ts.SyntaxKind.ForStatement, ts.SyntaxKind.ForInStatement, ts.SyntaxKind.ForOfStatement]
  }
  if (['parseDeclaration', 'parseFunctionDeclaration', 'parseClassDeclaration',
    'parseVariableStatement'].includes(name)) return []
  const kind = ts.SyntaxKind[name.slice('parse'.length)]
  if (!Number.isInteger(kind) || !ts.isStatement({ kind })) throw Error(`Unknown statement ${name}`)
  return [kind]
}

export function statementActions(fn) {
  const [dispatch, fallback, ...rest] = fn.body.statements
  if (rest.length || !ts.isReturnStatement(fallback) ||
      fallback.expression.getText() !== 'parseExpressionOrLabeledStatement()') {
    throw Error('Unexpected statement dispatch')
  }
  const arms = tokenSwitch(dispatch, 'token()', false)
  if (arms.size !== 41) throw Error('Incomplete statement switch')
  const actions = new Map()
  for (const [k, body] of arms) {
    const [first, stop] = body
    let guard = null
    if (ts.isIfStatement(first)) {
      if (body.length !== 2 || !ts.isBreakStatement(stop) || stop.label || first.elseStatement ||
          !ts.isBlock(first.thenStatement) || !ts.isCallExpression(first.expression) ||
          first.expression.arguments.length || !ts.isIdentifier(first.expression.expression)) {
        throw Error('Expected statement guard and break')
      }
      guard = first.expression.expression.text
    }
    const call = singleReturn(guard ? first.thenStatement.statements : body)
    if (!ts.isCallExpression(call) || !ts.isIdentifier(call.expression)) throw Error('Expected statement parser call')
    const name = call.expression.text
    if (guard) {
      const expected = new Map([
        ['isLetDeclaration', 'parseVariableStatement'],
        ['isAwaitUsingDeclaration', 'parseVariableStatement'],
        ['isUsingDeclaration', 'parseVariableStatement'],
        ['isStartOfDeclaration', 'parseDeclaration']
      ])
      if (expected.get(guard) !== name) throw Error('Unexpected statement guard ' + guard)
    }
    const recovery = k === ts.SyntaxKind.CatchKeyword || k === ts.SyntaxKind.FinallyKeyword
    if (recovery && (guard || name !== 'parseTryStatement')) throw Error('Unexpected try recovery')
    actions.set(k, { name, guard, recovery, roots: guard || recovery ? [] : directKinds(call) })
  }
  return actions
}

export function statementCases(fn) {
  return new Map([...statementActions(fn)].map(([k, action]) => [k, action.roots]))
}

function primaryRoots(token, body) {
  const k = ts.SyntaxKind
  const head = body[0]
  if (ts.isIfStatement(head)) {
    const test = head.expression
    if (ts.isBinaryExpression(test) && test.left.getText() === 'reScanSlashToken()' &&
        test.operatorToken.kind === k.EqualsEqualsEqualsToken && ts.isNumericLiteral(test.right) &&
        head.thenStatement.statements[0].getText() === 'return parseLiteralNode();' &&
        body.length === 2 && ts.isBreakStatement(body[1])) {
      return [Number(test.right.text)]
    }
    if (test.getText() === '!lookAhead(nextTokenIsFunctionKeywordOnSameLine)' &&
        head.thenStatement.statements.length === 1 && ts.isBreakStatement(head.thenStatement.statements[0]) &&
        body.length === 2 && body[1].getText() === 'return parseFunctionExpression();') {
      return [k.Identifier, k.FunctionExpression]
    }
    throw Error('Unexpected primary guard')
  }
  if (body.length !== 1 || !ts.isReturnStatement(head) || !ts.isCallExpression(head.expression)) {
    throw Error('Expected primary expression call')
  }
  const action = head.expression.expression.getText()
  if (action === 'parseLiteralNode' || action === 'parseTokenNode') return [token]
  if (action === 'parseDecoratedExpression') return [k.ClassExpression]
  if (action === 'parseNewExpressionOrNewDotTarget') return [k.NewExpression, k.MetaProperty]
  const root = k[action.replace(/^parse/, '')]
  if (!Number.isInteger(root) || !ts.isExpression({ kind: root })) throw Error('Unknown primary action ' + action)
  return [root]
}

export function primaryCases(fn) {
  const [dispatch, fallback] = fn.body.statements
  if (fn.body.statements.length !== 2 || !ts.isSwitchStatement(dispatch) ||
      dispatch.expression.getText() !== 'token()' ||
      fallback.getText() !== 'return parseIdentifier(Diagnostics.Expression_expected);') {
    throw Error('Unexpected primary fallback')
  }
  const cases = new Map()
  const pending = []
  for (const clause of dispatch.caseBlock.clauses) {
    if (!ts.isCaseClause(clause) || !ts.isNumericLiteral(clause.expression)) throw Error('Expected primary token')
    const token = Number(clause.expression.text)
    if (token > ts.SyntaxKind.LastToken || cases.has(token) || pending.includes(token)) {
      throw Error('Duplicate or invalid primary token')
    }
    pending.push(token)
    const body = clause.statements
    if (token === ts.SyntaxKind.NoSubstitutionTemplateLiteral) {
      const [guard] = body
      if (body.length !== 1 || !ts.isIfStatement(guard) || guard.elseStatement ||
          guard.expression.getText().replace(/\s/g, '') !== 'scanner2.getTokenFlags()&' + ts.TokenFlags.IsInvalid ||
          guard.thenStatement.statements.length !== 1 ||
          guard.thenStatement.statements[0].expression.expression.getText() !== 'reScanTemplateToken' ||
          guard.thenStatement.statements[0].expression.arguments[0].kind !== ts.SyntaxKind.FalseKeyword) {
        throw Error('Unexpected primary template rescan')
      }
      continue
    }
    if (!body.length) continue
    for (const first of pending) cases.set(first, primaryRoots(first, body))
    pending.length = 0
  }
  if (pending.length || cases.size !== 21) throw Error('Incomplete primary switch')
  return cases
}

function tokenSwitch(node, dispatch = 'token()', fallback = true) {
  if (!ts.isSwitchStatement(node) || node.expression.getText() !== dispatch) {
    throw Error('Expected declaration token switch')
  }
  const arms = new Map()
  const pending = []
  for (const clause of node.caseBlock.clauses) {
    if (ts.isDefaultClause(clause)) {
      if (pending.length || arms.has(null)) throw Error('Unexpected declaration default')
      arms.set(null, clause.statements)
      continue
    }
    const token = clause.expression
    if (!ts.isNumericLiteral(token) || arms.has(null)) throw Error('Expected declaration token number')
    pending.push(Number(token.text))
    if (!clause.statements.length) continue
    for (const k of pending) {
      if (k > ts.SyntaxKind.LastToken || arms.has(k)) throw Error('Duplicate or invalid declaration token')
      arms.set(k, clause.statements)
    }
    pending.length = 0
  }
  if (pending.length || arms.has(null) !== fallback) throw Error('Incomplete declaration switch')
  return arms
}

function contextNames(dispatch) {
  const names = new Map()
  for (const clause of dispatch.caseBlock.clauses) {
    if (ts.isDefaultClause(clause)) continue
    const name = /^\s*\/\* (\w+) \*\/\s*:$/.exec(
      clause.getSourceFile().text.slice(clause.expression.end, clause.statements.pos))?.[1]
    const id = Number(clause.expression.text)
    if (!name || names.has(id)) throw Error('Expected named parsing context ' + id)
    names.set(id, name)
  }
  return names
}

function singleReturn(body) {
  if (body.length !== 1 || !ts.isReturnStatement(body[0])) throw Error('Expected list predicate return')
  return body[0].expression
}

function testToken(node, lhs = 'token()', op = ts.SyntaxKind.EqualsEqualsEqualsToken) {
  if (!ts.isBinaryExpression(node) || node.left.getText() !== lhs ||
      node.operatorToken.kind !== op || !ts.isNumericLiteral(node.right) ||
      Number(node.right.text) > ts.SyntaxKind.LastToken) throw Error('Expected list token comparison')
  return Number(node.right.text)
}

function tokenAlternatives(node, lhs) {
  if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.BarBarToken) {
    return [...tokenAlternatives(node.left, lhs), ...tokenAlternatives(node.right, lhs)]
  }
  return [testToken(node, lhs)]
}

function trueGuard(stmt) {
  if (!ts.isIfStatement(stmt) || stmt.elseStatement || !ts.isBlock(stmt.thenStatement) ||
      singleReturn(stmt.thenStatement.statements).kind !== ts.SyntaxKind.TrueKeyword) {
    throw Error('Expected list guard returning true')
  }
  return stmt.expression
}

function sameBody(stmts, expected) {
  return stmts.map(stmt => stmt.getText().replace(/ \/\* [A-Za-z0-9]+ \*\//g, '')).join(' ').replace(/\s+/g, ' ') === expected
}

function lookaheadBody(parser, name, expected) {
  const fn = parser.get(name)
  if (!fn || !sameBody(fn.body.statements, expected)) throw Error('Unexpected declaration lookahead ' + name)
}

function declarationNames(parser) {
  const [id, contextual, ...extra] = parser.get('isBindingIdentifier').body.statements
  if (extra.length || !ts.isReturnStatement(contextual)) throw Error('Expected binding identifier predicate')
  const identifier = testToken(trueGuard(id))
  const reserved = testToken(contextual.expression, 'token()', ts.SyntaxKind.GreaterThanToken)
  lookaheadBody(parser, 'isIdentifier2',
    `if (token() === ${identifier}) { return true; } ` +
    'if (token() === 127 && inYieldContext()) { return false; } ' +
    'if (token() === 135 && inAwaitContext()) { return false; } ' +
    `return token() > ${reserved};`)
  const sameLine = '!scanner2.hasPrecedingLineBreak()'
  lookaheadBody(parser, 'nextTokenIsIdentifierOnSameLine', `nextToken(); return ${sameLine} && isIdentifier2();`)
  lookaheadBody(parser, 'nextTokenIsIdentifierOrStringLiteralOnSameLine',
    `nextToken(); return ${sameLine} && (isIdentifier2() || token() === 11);`)
  for (let k = 0; k <= ts.SyntaxKind.LastToken; k++) {
    if (ts.tokenIsIdentifierOrKeyword(k) !== (k >= identifier)) throw Error('Unexpected import identifier threshold')
  }
  return { identifier, reserved }
}

function declarationBindings(parser) {
  const binding = 'nextTokenIsBindingIdentifierOrStartOfDestructuring'
  const using = binding + 'OnSameLine'
  const awaited = 'nextTokenIsUsingKeywordThenBindingIdentifierOrStartOfObjectDestructuringOnSameLine'
  lookaheadBody(parser, 'isLetDeclaration', `return lookAhead(${binding});`)
  lookaheadBody(parser, 'isUsingDeclaration', `return lookAhead(${using});`)
  lookaheadBody(parser, 'isAwaitUsingDeclaration', `return lookAhead(${awaited});`)
  lookaheadBody(parser, awaited, `if (nextToken() === 160) { return ${using}(disallowOf); } return false;`)
  lookaheadBody(parser, binding, 'nextToken(); return isBindingIdentifier() || token() === 19 || token() === 23;')
  const [next, guard, result, ...extra] = parser.get(using).body.statements
  if (extra.length || next.getText() !== 'nextToken();' ||
      !sameBody([guard], 'if (disallowOf && token() === 165) { return lookAhead(nextTokenIsEqualsOrSemicolonOrColonToken); }') ||
      !sameBody([result], 'return (isBindingIdentifier() || token() === 19) && !scanner2.hasPrecedingLineBreak();')) {
    throw Error('Unexpected using binding lookahead')
  }
  const [step, ...rest] = parser.get('nextTokenIsEqualsOrSemicolonOrColonToken').body.statements
  if (step.getText() !== 'nextToken();') throw Error('Expected lookahead after of')
  return tokenAlternatives(singleReturn(rest))
}

function declarationAction(body, tests) {
  const [first, second, third, fourth, last] = body
  if (body.length === 1) {
    const name = singleReturn(body).getText()
    const actions = new Map([
      ['true', 'direct'], ['isUsingDeclaration()', 'using'], ['isAwaitUsingDeclaration()', 'awaitUsing'],
      ['nextTokenIsIdentifierOnSameLine()', 'typed'],
      ['nextTokenIsIdentifierOrStringLiteralOnSameLine()', 'ambient']
    ])
    if (actions.has(name)) return actions.get(name)
  }
  if (body.length === 2 && first.getText() === 'nextToken();') {
    if (second.getText() === 'continue;') return 'advance'
    const expr = singleReturn([second])
    if (ts.isBinaryExpression(expr) && expr.operatorToken.kind === ts.SyntaxKind.BarBarToken &&
        expr.right.getText() === 'tokenIsIdentifierOrKeyword(token())') {
      tests.imports = tokenAlternatives(expr.left)
      return 'imports'
    }
    tests.globals = tokenAlternatives(expr)
    return 'globals'
  }
  if (body.length === 5 && first.getText() === 'const previousToken = token();' &&
      second.getText() === 'nextToken();' && last.getText() === 'continue;' &&
      sameBody([third], 'if (scanner2.hasPrecedingLineBreak()) { return false; }')) {
    const test = trueGuard(fourth)
    if (!ts.isBinaryExpression(test) || test.operatorToken.kind !== ts.SyntaxKind.AmpersandAmpersandToken) {
      throw Error('Expected two-token modifier test')
    }
    tests.declare = testToken(test.left, 'previousToken')
    tests.type = testToken(test.right)
    return 'modifier'
  }
  if (body.length === 4 && first.getText() === 'let currentToken2 = nextToken();' &&
      ts.isIfStatement(second) && !second.elseStatement &&
      second.thenStatement.getText().trim().replace(/\s+/g, ' ') === '{ currentToken2 = lookAhead(nextToken); }' &&
      fourth.getText() === 'continue;') {
    tests.skipType = testToken(second.expression, 'currentToken2')
    tests.exports = tokenAlternatives(trueGuard(third), 'currentToken2')
    return 'exports'
  }
  throw Error('Unknown declaration lookahead action')
}

export function declarationLookahead(parser) {
  lookaheadBody(parser, 'isStartOfDeclaration', 'return lookAhead(isDeclaration2);')
  const [loop, ...rest] = parser.get('isDeclaration2').body.statements
  if (rest.length || !ts.isWhileStatement(loop) || loop.expression.kind !== ts.SyntaxKind.TrueKeyword ||
      !ts.isBlock(loop.statement) || loop.statement.statements.length !== 1) throw Error('Expected declaration loop')
  const arms = tokenSwitch(loop.statement.statements[0])
  if (arms.size !== 26 || singleReturn(arms.get(null)).kind !== ts.SyntaxKind.FalseKeyword) {
    throw Error('Incomplete declaration lookahead')
  }
  arms.delete(null)
  const tests = { ...declarationNames(parser), of: declarationBindings(parser) }
  const groups = new Map()
  const actions = new Map()
  for (const [k, body] of arms) {
    if (!actions.has(body)) {
      const action = declarationAction(body, tests)
      if (groups.has(action)) throw Error('Repeated declaration lookahead action')
      actions.set(body, action)
      groups.set(action, [])
    }
    groups.get(actions.get(body)).push(k)
  }
  if (groups.size !== 10) throw Error('Incomplete declaration lookahead actions')
  return { groups, tests }
}

function semicolonGuard(parser) {
  const [explicit, implicit, ...other] = parser.get('canParseSemicolon').body.statements
  const test = singleReturn([implicit])
  if (other.length || !ts.isBinaryExpression(test) || test.operatorToken.kind !== ts.SyntaxKind.BarBarToken ||
      test.right.getText() !== 'scanner2.hasPrecedingLineBreak()') throw Error('Missing line break condition')
  return { explicit: testToken(trueGuard(explicit)), implicit: tokenAlternatives(test.left) }
}

function checkProduction(parser, name, parameters, body) {
  const fn = parser.get(name)
  checkCompilerCode(name + ' parameters', fn.parameters, parameters)
  checkCompilerCode(name, fn.body.statements, body)
}

export function variableStatement(parser) {
  const { explicit, implicit } = semicolonGuard(parser)
  const enumeration = listCases(parser).get('EnumMembers')
  const check = (name, parameters, body) => checkProduction(parser, name, parameters, body)
  check('token', '', 'return currentToken;')
  check('parseExpected', 'kind diagnosticMessage shouldAdvance = true', `
    if (token() === kind) {
      if (shouldAdvance) { nextToken(); }
      return true;
    }
    if (diagnosticMessage) { parseErrorAtCurrentToken(diagnosticMessage); }
    else { parseErrorAtCurrentToken(Diagnostics._0_expected, tokenToString(kind)); }
    return false;`)
  check('getExpectedCommaDiagnostic', 'kind', `
    return kind === ${enumeration.id} ? Diagnostics.An_enum_member_name_must_be_followed_by_a_or : void 0;`)
  check('tryParseSemicolon', '', `
    if (!canParseSemicolon()) { return false; }
    if (token() === ${explicit}) { nextToken(); }
    return true;`)
  check('parseSemicolon', '', `return tryParseSemicolon() || parseExpected(${explicit});`)
  check('parseVariableStatement', 'pos hasJSDoc modifiers', `
    const declarationList = parseVariableDeclarationList(false);
    parseSemicolon();
    const node = factoryCreateVariableStatement(modifiers, declarationList);
    return withJSDoc(finishNode(node, pos), hasJSDoc);`)
  const kind = ts.factory.createVariableStatement(undefined, []).kind
  const diagnostic = ts.Diagnostics._0_expected.code
  if (kind !== ts.SyntaxKind.VariableStatement || !Number.isInteger(diagnostic)) {
    throw Error('Expected variable statement and punctuation diagnostic')
  }
  return { explicit, implicit, kind, diagnostic }
}

function variableStop(parser) {
  const [semi, keyword, arrow, fallback, ...extra] = parser.get('isVariableDeclaratorListTerminator').body.statements
  if (extra.length || trueGuard(semi).getText() !== 'canParseSemicolon()' ||
      trueGuard(keyword).getText() !== 'isInOrOfKeyword(token())' ||
      singleReturn([fallback]).kind !== ts.SyntaxKind.FalseKeyword) throw Error('Unexpected declarator stop')
  const { explicit, implicit } = semicolonGuard(parser)
  const words = singleReturn(parser.get('isInOrOfKeyword').body.statements)
  return [explicit, ...implicit, ...tokenAlternatives(words, 't'), testToken(trueGuard(arrow))]
}

function stopTest(parser, name, test) {
  if (name === 'VariableDeclarations') {
    if (test.getText() !== 'isVariableDeclaratorListTerminator()') throw Error('Expected variable list test')
    return { tokens: variableStop(parser), line: true }
  }
  if (name === 'JsxChildren') {
    if (!ts.isBinaryExpression(test) || test.operatorToken.kind !== ts.SyntaxKind.AmpersandAmpersandToken ||
        test.right.getText() !== 'lookAhead(nextTokenIsSlash)') throw Error('Expected JSX lookahead')
    const slash = singleReturn(parser.get('nextTokenIsSlash').body.statements)
    return { tokens: [], pair: [testToken(test.left), testToken(slash, 'nextToken()')] }
  }
  if (name === 'TypeArguments') {
    return { tokens: [], except: testToken(test, 'token()', ts.SyntaxKind.ExclamationEqualsEqualsToken) }
  }
  if (test.kind === ts.SyntaxKind.FalseKeyword) return { tokens: [] }
  return { tokens: tokenAlternatives(test) }
}

export function optionalProductions(parser) {
  function token(name, call) {
    const branch = singleReturn(parser.get(name).body.statements)
    if (!ts.isConditionalExpression(branch) || !ts.isCallExpression(branch.condition) ||
        branch.condition.expression.getText() !== 'parseOptional' || branch.condition.arguments.length !== 1 ||
        !ts.isNumericLiteral(branch.condition.arguments[0]) || branch.whenFalse.getText() !== 'void 0') {
      throw Error('Unexpected optional production ' + name)
    }
    checkCompilerCode('optional production ' + name, [branch.whenTrue], call)
    const value = Number(branch.condition.arguments[0].text)
    if (value > ts.SyntaxKind.LastToken) throw Error('Expected optional token')
    return value
  }
  return {
    colon: token('parseTypeAnnotation', 'parseType()'),
    equals: token('parseInitializer', 'parseAssignmentExpressionOrHigher(true)')
  }
}

export function typeStarts(parser) {
  const k = ts.SyntaxKind
  const fn = parser.get('isStartOfType')
  checkCompilerCode('type start parameter', fn.parameters, 'inStartOfParameter')
  if (fn.body.statements.length !== 1) throw Error('Expected type start switch')
  const arms = tokenSwitch(fn.body.statements[0])
  function branch(token, code) {
    checkCompilerCode('type start case ' + token, arms.get(token), code)
    arms.delete(token)
  }
  branch(null, 'return isIdentifier2();')
  branch(k.FunctionKeyword, 'return !inStartOfParameter;')
  branch(k.MinusToken, 'return !inStartOfParameter && lookAhead(nextTokenIsNumericOrBigIntLiteral);')
  branch(k.OpenParenToken, 'return !inStartOfParameter && lookAhead(isStartOfParenthesizedOrFunctionType);')
  for (const body of arms.values()) checkCompilerCode('type start token', body, 'return true;')
  checkProduction(parser, 'isStartOfParenthesizedOrFunctionType', '', `
    nextToken();
    return token() === ${k.CloseParenToken} || isStartOfParameter(false) || isStartOfType();`)
  checkProduction(parser, 'isStartOfParameter', 'isJSDocParameter', `
    return token() === ${k.DotDotDotToken} || isBindingIdentifierOrPrivateIdentifierOrPattern() ||
        isModifierKind(token()) || token() === ${k.AtToken} || isStartOfType(!isJSDocParameter);`)
  checkProduction(parser, 'nextTokenIsNumericOrBigIntLiteral', '', `
    nextToken();
    return token() === ${k.NumericLiteral} || token() === ${k.BigIntLiteral};`)
  yieldCases(parser)
  if (ts.getBinaryOperatorPrecedence(k.AsteriskToken) <= 0) throw Error('Expected binary asterisk')
  const modifiers = []
  for (let t = 0; t <= k.LastToken; t++) if (ts.isModifierKind(t)) modifiers.push(t)
  const sorted = values => [...new Set(values)].sort((a, b) => a - b)
  return {
    ordinary: sorted([...arms.keys(), k.FunctionKeyword]),
    parameter: sorted([k.CloseParenToken, k.DotDotDotToken, k.AtToken, ...modifiers]),
    numeric: [k.NumericLiteral, k.BigIntLiteral],
    minus: k.MinusToken, paren: k.OpenParenToken
  }
}

function referenceCallers(parser) {
  const k = ts.SyntaxKind
  const check = (name, body) => checkProduction(parser, name, '', body)
  check('parseTypeReference', `
    const pos = getNodePos();
    return finishNode(factory2.createTypeReferenceNode(
      parseEntityNameOfTypeReference(), parseTypeArgumentsOfTypeReference()), pos);`)
  check('parseEntityNameOfTypeReference', 'return parseEntityName(true, Diagnostics.Type_expected);')
  checkProduction(parser, 'parseEntityName', 'allowReservedWords diagnosticMessage', `
    const pos = getNodePos();
    let entity = allowReservedWords ? parseIdentifierName(diagnosticMessage) : parseIdentifier(diagnosticMessage);
    while (parseOptional(${k.DotToken})) {
      if (token() === ${k.LessThanToken}) { break; }
      entity = finishNode(factory2.createQualifiedName(entity,
        parseRightSideOfDot(allowReservedWords, false, true)), pos);
    }
    return entity;`)
  check('parseTypeQuery', `
    const pos = getNodePos();
    parseExpected(${k.TypeOfKeyword});
    const entityName = parseEntityName(true);
    const typeArguments = !scanner2.hasPrecedingLineBreak() ? tryParseTypeArguments() : void 0;
    return finishNode(factory2.createTypeQueryNode(entityName, typeArguments), pos);`)
  check('parseImportType', `
    sourceFlags |= 4194304;
    const pos = getNodePos();
    const isTypeOf = parseOptional(${k.TypeOfKeyword});
    parseExpected(${k.ImportKeyword});
    parseExpected(${k.OpenParenToken});
    const type = parseType();
    let attributes;
    if (parseOptional(${k.CommaToken})) {
      const openBracePosition = scanner2.getTokenStart();
      parseExpected(${k.OpenBraceToken});
      const currentToken2 = token();
      if (currentToken2 === ${k.WithKeyword} || currentToken2 === ${k.AssertKeyword}) {
        nextToken();
      } else {
        parseErrorAtCurrentToken(Diagnostics._0_expected, tokenToString(${k.WithKeyword}));
      }
      parseExpected(${k.ColonToken});
      attributes = parseImportAttributes(currentToken2, true);
      parseOptional(${k.CommaToken});
      if (!parseExpected(${k.CloseBraceToken})) {
        const lastError = lastOrUndefined(parseDiagnostics);
        if (lastError && lastError.code === Diagnostics._0_expected.code) {
          addRelatedInfo(lastError, createDetachedDiagnostic(fileName, sourceText, openBracePosition, 1,
            Diagnostics.The_parser_expected_to_find_a_1_to_match_the_0_token_here, "{", "}"));
        }
      }
    }
    parseExpected(${k.CloseParenToken});
    const qualifier = parseOptional(${k.DotToken}) ? parseEntityNameOfTypeReference() : void 0;
    const typeArguments = parseTypeArgumentsOfTypeReference();
    return finishNode(factory2.createImportTypeNode(type, attributes, qualifier, typeArguments, isTypeOf), pos);`)
  return { reference: k.TypeReference, query: k.TypeQuery, imported: k.ImportType,
    typeOf: k.TypeOfKeyword, fromImport: k.ImportKeyword, dot: k.DotToken }
}

export function typeArguments(parser, source = ts.createScanner.toString()) {
  const k = ts.SyntaxKind
  const { open, close, comma } = genericProduction(parser)
  const shift = k.LessThanLessThanToken
  const contexts = listCases(parser)
  const { startArms } = listDispatch(parser)
  for (const name of ['TypeArguments', 'TupleElementTypes']) {
    checkCompilerCode(name + ' item', startArms.get(contexts.get(name).id),
      `return token() === ${comma} || isStartOfType();`)
  }
  const id = contexts.get('TypeArguments').id
  const list = `parseBracketedList(${id}, parseType, ${open}, ${close})`
  checkProduction(parser, 'tryParseTypeArguments', '', `return token() === ${open} ? ${list} : void 0;`)
  checkProduction(parser, 'parseTypeArgumentsOfTypeReference', '', `
    if (!scanner2.hasPrecedingLineBreak() && reScanLessThanToken() === ${open}) {
      return ${list};
    }`)
  checkProduction(parser, 'reScanLessThanToken', '', 'return currentToken = scanner2.reScanLessThanToken();')
  const scan = scannerFactory(source).filter(s => ts.isFunctionDeclaration(s) && s.name.text === 'reScanLessThanToken')
  if (scan.length !== 1 || scan[0].parameters.length) throw Error('Expected one angle rescan')
  checkCompilerCode('angle rescan', scan[0].body.statements, `
    if (token === ${shift}) {
      pos = tokenStart + 1;
      return token = ${open};
    }
    return token;`)
  return { open, close, shift, comma, callers: referenceCallers(parser) }
}

export function genericProduction(parser) {
  const { id } = listCases(parser).get('TypeParameters')
  const k = ts.SyntaxKind
  const open = k.LessThanToken
  const close = k.GreaterThanToken
  const constraint = k.ExtendsKeyword
  const fallback = k.EqualsToken
  const check = (name, parameters, body) => checkProduction(parser, name, parameters, body)
  check('parseTypeParameters', '', `
    if (token() === ${open}) {
      return parseBracketedList(${id}, parseTypeParameter, ${open}, ${close});
    }`)
  check('parseBracketedList', 'kind parseElement open close', `
    if (parseExpected(open)) {
      const result = parseDelimitedList(kind, parseElement);
      parseExpected(close);
      return result;
    }
    return createMissingList();`)
  check('parseTypeParameter', '', `
    const pos = getNodePos();
    const modifiers = parseModifiers(false, true);
    const name = parseIdentifier();
    let constraint;
    let expression;
    if (parseOptional(${constraint})) {
      if (isStartOfType() || !isStartOfExpression()) {
        constraint = parseType();
      } else {
        expression = parseUnaryExpressionOrHigher();
      }
    }
    const defaultType = parseOptional(${fallback}) ? parseType() : void 0;
    const node = factory2.createTypeParameterDeclaration(modifiers, name, constraint, defaultType);
    node.expression = expression;
    return finishNode(node, pos);`)
  const errors = tokenSwitch(parser.get('parsingContextErrors').body.statements[0], 'context')
  checkCompilerCode('type parameter diagnostic', errors.get(id),
    'return parseErrorAtCurrentToken(Diagnostics.Type_parameter_declaration_expected);')
  const kind = ts.factory.createTypeParameterDeclaration(undefined, 'T').kind
  const diagnostic = ts.Diagnostics.Type_parameter_declaration_expected.code
  if (kind !== k.TypeParameter || !Number.isInteger(diagnostic)) throw Error('Expected type parameter and diagnostic')
  return { open, close, constraint, fallback, comma: k.CommaToken, kind, diagnostic }
}

function variableProduction(parser, id, list) {
  const k = ts.SyntaxKind
  const flags = ts.NodeFlags
  const body = name => parser.get(name).body.statements
  declarationBindings(parser)
  checkCompilerCode('variable heads', list.slice(0, 3), `
    const pos = getNodePos();
    let flags = 0;
    switch (token()) {
      case ${k.VarKeyword}: break;
      case ${k.LetKeyword}: flags |= ${flags.Let}; break;
      case ${k.ConstKeyword}: flags |= ${flags.Const}; break;
      case ${k.UsingKeyword}: flags |= ${flags.Using}; break;
      case ${k.AwaitKeyword}:
        Debug.assert(isAwaitUsingDeclaration());
        flags |= ${flags.AwaitUsing};
        nextToken();
        break;
      default: Debug.fail();
    }`)
  const heads = [...tokenSwitch(list[2]).keys()].filter(v => v !== null)
  checkCompilerCode('variable callback', body('parseVariableDeclarationAllowExclamation'),
    'return parseVariableDeclaration(true);')
  checkCompilerCode('variable patterns', body('parseIdentifierOrPattern'), `
    if (token() === ${k.OpenBracketToken}) { return parseArrayBindingPattern(); }
    if (token() === ${k.OpenBraceToken}) { return parseObjectBindingPattern(); }
    return parseBindingIdentifier(privateIdentifierDiagnosticMessage);`)
  checkCompilerCode('binding identifier', body('parseBindingIdentifier'),
    'return createIdentifier(isBindingIdentifier(), void 0, privateIdentifierDiagnosticMessage);')
  checkCompilerCode('private binding', body('createIdentifier').slice(1, 2), `
    if (token() === ${k.PrivateIdentifier}) {
      parseErrorAtCurrentToken(privateIdentifierDiagnosticMessage ||
        Diagnostics.Private_identifiers_are_not_allowed_outside_class_bodies);
      return createIdentifier(true);
    }`)
  const declaration = body('parseVariableDeclaration')
  const bang = testToken(declaration[4].expression.left.right)
  checkCompilerCode('variable declaration', declaration, `
    const pos = getNodePos();
    const hasJSDoc = hasPrecedingJSDocComment();
    const name = parseIdentifierOrPattern(Diagnostics.Private_identifiers_are_not_allowed_in_variable_declarations);
    let exclamationToken;
    if (allowExclamation && name.kind === ${k.Identifier} && token() === ${bang} &&
        !scanner2.hasPrecedingLineBreak()) { exclamationToken = parseTokenNode(); }
    const type = parseTypeAnnotation();
    const initializer = isInOrOfKeyword(token()) ? void 0 : parseInitializer();
    const node = factoryCreateVariableDeclaration(name, exclamationToken, type, initializer);
    return withJSDoc(finishNode(node, pos), hasJSDoc);`)
  const { colon, equals } = optionalProductions(parser)
  if (colon !== k.ColonToken || equals !== k.EqualsToken) throw Error('Unexpected variable punctuation')
  const errors = tokenSwitch(body('parsingContextErrors')[0], 'context')
  checkCompilerCode('variable list error', errors.get(id), `
    return isKeyword(token()) ?
      parseErrorAtCurrentToken(Diagnostics._0_is_not_allowed_as_a_variable_declaration_name, tokenToString(token())) :
      parseErrorAtCurrentToken(Diagnostics.Variable_declaration_expected);`)
  const codes = [ts.Diagnostics.Private_identifiers_are_not_allowed_in_variable_declarations,
    ts.Diagnostics._0_is_not_allowed_as_a_variable_declaration_name, ts.Diagnostics.Variable_declaration_expected]
  if (!codes.every(d => Number.isInteger(d?.code))) throw Error('Expected variable diagnostic codes')
  for (let i = 0; i <= k.LastToken; i++) {
    if (ts.isKeyword(i) !== (k.FirstKeyword <= i && i <= k.LastKeyword)) throw Error('Unexpected keyword range')
  }
  return { heads, await: k.AwaitKeyword, using: k.UsingKeyword, patterns: [k.OpenBracketToken, k.OpenBraceToken],
    bang, private: k.PrivateIdentifier, keyword: [k.FirstKeyword, k.LastKeyword], codes: codes.map(d => d.code) }
}

function variableItems(parser, id, arm) {
  checkCompilerCode('variable list item', arm, 'return isBindingIdentifierOrPrivateIdentifierOrPattern();')
  const item = singleReturn(parser.get('isBindingIdentifierOrPrivateIdentifierOrPattern').body.statements)
  if (!ts.isBinaryExpression(item) || item.operatorToken.kind !== ts.SyntaxKind.BarBarToken ||
      item.right.getText() !== 'isBindingIdentifier()') throw Error('Expected variable binding test')
  const patterns = tokenAlternatives(item.left)
  declarationNames(parser)
  lookaheadBody(parser, 'nextTokenIsIdentifier', 'nextToken(); return isIdentifier2();')
  const after = singleReturn(parser.get('canFollowContextualOfKeyword').body.statements)
  if (!ts.isBinaryExpression(after) || after.operatorToken.kind !== ts.SyntaxKind.AmpersandAmpersandToken ||
      after.left.getText() !== 'nextTokenIsIdentifier()') throw Error('Expected contextual of follower')
  const close = testToken(after.right, 'nextToken()')
  const list = parser.get('parseVariableDeclarationList').body.statements
  const branch = list[5]
  if (!ts.isIfStatement(branch) || !ts.isBinaryExpression(branch.expression) ||
      branch.expression.operatorToken.kind !== ts.SyntaxKind.AmpersandAmpersandToken ||
      branch.expression.right.getText() !== 'lookAhead(canFollowContextualOfKeyword)') {
    throw Error('Expected variable omission guard')
  }
  const of = testToken(branch.expression.left)
  checkCompilerCode('variable list entry', list.slice(3), `
    nextToken();
    let declarations;
    if (token() === ${of} && lookAhead(canFollowContextualOfKeyword)) {
      declarations = createMissingList();
    } else {
      const savedDisallowIn = inDisallowInContext();
      setDisallowInContext(inForStatementInitializer);
      declarations = parseDelimitedList(${id},
        inForStatementInitializer ? parseVariableDeclaration : parseVariableDeclarationAllowExclamation);
      setDisallowInContext(savedDisallowIn);
    }
    return finishNode(factoryCreateVariableDeclarationList(declarations, flags), pos);`)
  return { patterns, of, close, declaration: variableProduction(parser, id, list) }
}

function listDispatch(parser) {
  const [cached, reuse, starts, ...other] = parser.get('isListElement2').body.statements
  if (cached.getText() !== 'const node = currentNode(parsingContext2);' ||
      trueGuard(reuse).getText() !== 'node' || other.length) throw Error('Unexpected element context')
  const startArms = tokenSwitch(starts, 'parsingContext2')
  const names = contextNames(starts)
  const count = names.size - 1
  if (names.get(count) !== 'Count' || count !== 26) throw Error('Incomplete parsing contexts')
  return { startArms, names, count }
}

export function listItemGuards(parser) {
  const { startArms: arms, names } = listDispatch(parser)
  function arm(name) {
    const pair = [...names].find(([, label]) => label === name)
    if (!pair) throw Error('Missing list context ' + name)
    return arms.get(pair[0])
  }
  function before(name, call) {
    const expr = singleReturn(arm(name))
    if (!ts.isBinaryExpression(expr) || expr.operatorToken.kind !== ts.SyntaxKind.BarBarToken ||
        expr.right.getText() !== call + '()') throw Error('Unexpected list item predicate ' + name)
    return tokenAlternatives(expr.left)
  }
  function after(expr) {
    const more = []
    while (ts.isBinaryExpression(expr) && expr.operatorToken.kind === ts.SyntaxKind.BarBarToken) {
      more.unshift(testToken(expr.right))
      expr = expr.left
    }
    if (expr.getText() !== 'tokenIsIdentifierOrKeyword(token())') throw Error('Expected list identifier test')
    return more
  }
  const [dispatch, ...extra] = arm('ObjectLiteralMembers')
  if (extra.length) throw Error('Unexpected object member start')
  const properties = tokenSwitch(dispatch)
  checkCompilerCode('object literal default', properties.get(null), 'return isLiteralPropertyName();')
  properties.delete(null)
  for (const body of properties.values()) checkCompilerCode('object member token', body, 'return true;')
  checkCompilerCode('rest properties', arm('RestProperties'), 'return isLiteralPropertyName();')
  checkCompilerCode('import attribute name', arm('ImportAttributes'), 'return isImportAttributeName2();')
  checkCompilerCode('heritage clause start', arm('HeritageClauses'), 'return isHeritageClause2();')
  return {
    identifier: declarationNames(parser).identifier,
    literal: after(singleReturn(parser.get('isLiteralPropertyName').body.statements)),
    EnumMembers: before('EnumMembers', 'isLiteralPropertyName'),
    ObjectBindingElements: before('ObjectBindingElements', 'isLiteralPropertyName'),
    ObjectLiteralMembers: [...properties.keys()],
    ArrayBindingElements: before('ArrayBindingElements', 'isBindingIdentifierOrPrivateIdentifierOrPattern'),
    TypeParameters: before('TypeParameters', 'isIdentifier2'),
    HeritageClauses: tokenAlternatives(singleReturn(parser.get('isHeritageClause2').body.statements)),
    ImportAttributes: after(singleReturn(parser.get('isImportAttributeName2').body.statements)),
    JsxAttributes: after(singleReturn(arm('JsxAttributes')))
  }
}

export function listCases(parser) {
  listOrder(parser)
  const { startArms, names, count } = listDispatch(parser)
  const [first, stops, ...extra] = parser.get('isListTerminator').body.statements
  const eof = testToken(trueGuard(first))
  if (extra.length || eof !== ts.SyntaxKind.EndOfFileToken) throw Error('Expected list EOF guard')
  const stopArms = tokenSwitch(stops, 'kind')
  for (const [id, name] of contextNames(stops)) {
    if (names.get(id) !== name || id === count) throw Error('Inconsistent list context ' + name)
  }
  if (singleReturn(stopArms.get(null)).kind !== ts.SyntaxKind.FalseKeyword) throw Error('Unexpected list default')
  const cases = new Map()
  for (let id = 0; id < count; id++) {
    const name = names.get(id)
    if (!name || cases.has(name)) throw Error('Invalid list context ' + id)
    const stop = stopTest(parser, name, singleReturn(stopArms.get(id) ?? stopArms.get(null)))
    const tokens = [...new Set([eof, ...stop.tokens])].sort((a, b) => a - b)
    const entry = { id, ...stop, tokens }
    if (name === 'SwitchClauses') entry.starts = tokenAlternatives(singleReturn(startArms.get(id)))
    if (name === 'VariableDeclarations') entry.binding = variableItems(parser, id, startArms.get(id))
    cases.set(name, entry)
  }
  return cases
}

function listOrder(parser) {
  function loopOf(name) {
    const loops = parser.get(name).body.statements.filter(ts.isWhileStatement)
    if (loops.length !== 1 || !ts.isBlock(loops[0].statement)) throw Error('Expected list loop in ' + name)
    return loops[0]
  }
  function isItem(test) {
    return ts.isCallExpression(test) && test.expression.getText() === 'isListElement2' &&
      test.arguments.length === 2 && test.arguments[0].getText() === 'kind' &&
      test.arguments[1].kind === ts.SyntaxKind.FalseKeyword
  }
  function exits(stmt) {
    return ts.isIfStatement(stmt) && stmt.expression.getText() === 'isListTerminator(kind)' &&
      ts.isBlock(stmt.thenStatement) && stmt.thenStatement.statements.length === 1 &&
      ts.isBreakStatement(stmt.thenStatement.statements[0])
  }
  const ordinary = loopOf('parseList')
  const [first] = ordinary.statement.statements
  if (ordinary.expression.getText() !== '!isListTerminator(kind)' ||
      !ts.isIfStatement(first) || !isItem(first.expression)) throw Error('Expected stop before item')
  const delimited = loopOf('parseDelimitedList')
  const [item, stop] = delimited.statement.statements
  if (delimited.expression.kind !== ts.SyntaxKind.TrueKeyword ||
      !ts.isIfStatement(item) || !isItem(item.expression) || !ts.isBlock(item.thenStatement) ||
      !exits(stop)) throw Error('Expected item before stop')
  const body = item.thenStatement.statements
  const comma = body.findIndex(stmt => ts.isIfStatement(stmt) && ts.isCallExpression(stmt.expression) &&
    stmt.expression.expression.getText() === 'parseOptional' &&
    stmt.expression.arguments.length === 1 && Number(stmt.expression.arguments[0].text) === ts.SyntaxKind.CommaToken &&
    ts.isBlock(stmt.thenStatement) && ts.isContinueStatement(stmt.thenStatement.statements[0]))
  if (comma < 0 || body.findIndex(exits) <= comma) throw Error('Expected comma before stop')
  checkCompilerCode('list callback', parser.get('parseListElement').body.statements, `
    const node = currentNode(parsingContext2);
    if (node) { return consumeNode(node); }
    return parseElement();`)
  checkCompilerCode('list delimiter', parser.get('parseOptional').body.statements, `
    if (token() === t) { nextToken(); return true; }
    return false;`)
  checkCompilerCode('delimited item', body, `
    const startPos = scanner2.getTokenFullStart();
    const result = parseListElement(kind, parseElement);
    if (!result) { parsingContext = saveParsingContext; return void 0; }
    list.push(result);
    commaStart = scanner2.getTokenStart();
    if (parseOptional(${ts.SyntaxKind.CommaToken})) { continue; }
    commaStart = -1;
    if (isListTerminator(kind)) { break; }
    parseExpected(${ts.SyntaxKind.CommaToken}, getExpectedCommaDiagnostic(kind));
    if (considerSemicolonAsDelimiter && token() === ${ts.SyntaxKind.SemicolonToken} &&
        !scanner2.hasPrecedingLineBreak()) { nextToken(); }
    if (startPos === scanner2.getTokenFullStart()) { nextToken(); }
    continue;`)
}

export function listSites(parser) {
  const contexts = new Map([...listCases(parser)].map(([name, { id }]) => [id, name]))
  const helpers = new Set(['parseList', 'parseDelimitedList', 'parseBracketedList'])
  const printer = ts.createPrinter({ removeComments: true })
  const sites = []
  let forwarded = 0
  for (const [caller, fn] of parser) {
    function visit(node) {
      if (ts.isCallExpression(node) && ts.isIdentifier(node.expression) && helpers.has(node.expression.text)) {
        const helper = node.expression.text
        const [kind, element, left, right] = node.arguments
        if (caller === 'parseBracketedList') {
          if (node.getText() !== 'parseDelimitedList(kind, parseElement)') throw Error('Unexpected forwarding call')
          forwarded++
        } else {
          const context = ts.isNumericLiteral(kind) && contexts.get(Number(kind.text))
          if (!context || !element) throw Error('Unknown list context in ' + caller)
          const callback = printer.printNode(ts.EmitHint.Expression, element, fn.getSourceFile())
            .replace(/\s+/g, ' ')
          let delimiters = ''
          if (helper === 'parseBracketedList') {
            if (node.arguments.length !== 4 || !ts.isNumericLiteral(left) || !ts.isNumericLiteral(right)) {
              throw Error('Expected list delimiters in ' + caller)
            }
            delimiters = left.text + '/' + right.text
          } else if (node.arguments.length !== 2) {
            if (helper !== 'parseDelimitedList' || node.arguments.length !== 3 ||
                left.kind !== ts.SyntaxKind.TrueKeyword) throw Error('Unexpected list arguments in ' + caller)
            delimiters = 'semicolon recovery'
          }
          sites.push({ context, caller, helper, callback, delimiters })
        }
      }
      ts.forEachChild(node, visit)
    }
    visit(fn)
  }
  if (forwarded !== 1) throw Error('Missing bracketed list forwarding')
  return sites
}

function typeRoots(token, action) {
  const k = ts.SyntaxKind
  const arm = (body, ...roots) => {
    checkCompilerCode('non-array ' + k[token], [action], body)
    return roots
  }
  switch (token) {
    case k.AnyKeyword: case k.UnknownKeyword: case k.NumberKeyword: case k.BigIntKeyword: case k.StringKeyword:
    case k.BooleanKeyword: case k.SymbolKeyword: case k.UndefinedKeyword: case k.NeverKeyword: case k.ObjectKeyword:
      return arm('return tryParse(parseKeywordAndNoDot) || parseTypeReference();', token, k.TypeReference)
    case k.AsteriskToken:
      return arm('return parseJSDocAllType();', k.JSDocAllType)
    case k.QuestionToken:
      return arm('return parseJSDocUnknownOrNullableType();', k.JSDocUnknownType, k.JSDocNullableType)
    case k.FunctionKeyword:
      return arm('return parseJSDocFunctionType();', k.JSDocFunctionType, k.TypeReference)
    case k.ExclamationToken:
      return arm('return parseJSDocNonNullableType();', k.JSDocNonNullableType)
    case k.NoSubstitutionTemplateLiteral: case k.StringLiteral: case k.NumericLiteral: case k.BigIntLiteral:
    case k.TrueKeyword: case k.FalseKeyword: case k.NullKeyword:
      return arm('return parseLiteralTypeNode();', k.LiteralType)
    case k.MinusToken:
      return arm('return lookAhead(nextTokenIsNumericOrBigIntLiteral) ? parseLiteralTypeNode(true) : parseTypeReference();',
        k.LiteralType)
    case k.VoidKeyword:
      return arm('return parseTokenNode();', token)
    case k.ThisKeyword:
      return arm(`{
        const thisKeyword = parseThisTypeNode();
        if (token() === ${k.IsKeyword} && !scanner2.hasPrecedingLineBreak()) {
          return parseThisTypePredicate(thisKeyword);
        } else {
          return thisKeyword;
        }
      }`, k.ThisType, k.TypePredicate)
    case k.TypeOfKeyword:
      return arm('return lookAhead(isStartOfTypeOfImportType) ? parseImportType() : parseTypeQuery();',
        k.ImportType, k.TypeQuery)
    case k.OpenBraceToken:
      return arm('return lookAhead(isStartOfMappedType) ? parseMappedType() : parseTypeLiteral();',
        k.MappedType, k.TypeLiteral)
    case k.OpenBracketToken:
      return arm('return parseTupleType();', k.TupleType)
    case k.OpenParenToken:
      return arm('return parseParenthesizedType();', k.ParenthesizedType)
    case k.ImportKeyword:
      return arm('return parseImportType();', k.ImportType)
    case k.AssertsKeyword:
      return arm('return lookAhead(nextTokenIsIdentifierOrKeywordOnSameLine) ? parseAssertsTypePredicate() : parseTypeReference();',
        k.TypePredicate, k.TypeReference)
    case k.TemplateHead:
      return arm('return parseTemplateType();', k.TemplateLiteralType)
    default: throw Error('Unexpected non-array label ' + token)
  }
}

function assertionSyntax(parser) {
  const k = ts.SyntaxKind
  const flags = ts.NodeFlags
  conditionalProduction(parser)
  if (flags.TypeExcludesFlags !== (flags.YieldContext | flags.AwaitContext)) {
    throw Error('Expected type entry to clear yield and await contexts')
  }
  for (const name of ['YieldContext', 'AwaitContext']) {
    checkProduction(parser, 'in' + name, '', `return inContext(${flags[name]});`)
  }
  checkProduction(parser, 'parseIdentifier', 'diagnosticMessage privateIdentifierDiagnosticMessage',
    'return createIdentifier(isIdentifier2(), diagnosticMessage, privateIdentifierDiagnosticMessage);')
  checkProduction(parser, 'createIdentifier', 'isIdentifier3 diagnosticMessage privateIdentifierDiagnosticMessage', `
    if (isIdentifier3) {
      identifierCount++;
      const pos = scanner2.hasPrecedingJSDocLeadingAsterisks() ? scanner2.getTokenStart() : getNodePos();
      const originalKeywordKind = token();
      const text = internIdentifier(scanner2.getTokenValue());
      const hasExtendedUnicodeEscape = scanner2.hasExtendedUnicodeEscape();
      nextTokenWithoutCheck();
      return finishNode(factoryCreateIdentifier(text, originalKeywordKind, hasExtendedUnicodeEscape), pos);
    }
    if (token() === ${k.PrivateIdentifier}) {
      parseErrorAtCurrentToken(privateIdentifierDiagnosticMessage ||
        Diagnostics.Private_identifiers_are_not_allowed_outside_class_bodies);
      return createIdentifier(true);
    }
    if (token() === ${k.Unknown} && scanner2.tryScan(() => scanner2.reScanInvalidIdentifier() === ${k.Identifier})) {
      return createIdentifier(true);
    }
    identifierCount++;
    const reportAtCurrentPosition = token() === ${k.EndOfFileToken};
    const isReservedWord = scanner2.isReservedWord();
    const msgArg = scanner2.getTokenText();
    const defaultMessage = isReservedWord ?
      Diagnostics.Identifier_expected_0_is_a_reserved_word_that_cannot_be_used_here : Diagnostics.Identifier_expected;
    return createMissingNode(${k.Identifier}, reportAtCurrentPosition, diagnosticMessage || defaultMessage, msgArg);`)
  const subject = ts.factory.createThisTypeNode()
  const predicate = ts.factory.createTypePredicateNode(ts.factory.createToken(k.AssertsKeyword), subject, undefined)
  return {
    subjectNode: subject.kind, predicateNode: predicate.kind,
    privateError: ts.Diagnostics.Private_identifiers_are_not_allowed_outside_class_bodies.code,
    reservedError: ts.Diagnostics.Identifier_expected_0_is_a_reserved_word_that_cannot_be_used_here.code,
    nameError: ts.Diagnostics.Identifier_expected.code
  }
}

export function templateProduction(parser) {
  const k = ts.SyntaxKind
  const f = ts.factory
  const head = k.TemplateHead
  const middle = k.TemplateMiddle
  const tail = k.TemplateTail
  const brace = k.CloseBraceToken
  const tagged = false
  const check = (name, body) => checkProduction(parser, name, '', body)
  check('parseTemplateType', `
    const pos = getNodePos();
    return finishNode(factory2.createTemplateLiteralType(
      parseTemplateHead(${tagged}), parseTemplateTypeSpans()), pos);`)
  check('parseTemplateTypeSpans', `
    const pos = getNodePos();
    const list = [];
    let node;
    do {
      node = parseTemplateTypeSpan();
      list.push(node);
    } while (node.literal.kind === ${middle});
    return createNodeArray(list, pos);`)
  check('parseTemplateTypeSpan', `
    const pos = getNodePos();
    return finishNode(factory2.createTemplateLiteralTypeSpan(
      parseType(), parseLiteralOfTemplateSpan(${tagged})), pos);`)
  checkProduction(parser, 'parseTemplateHead', 'isTaggedTemplate', `
    if (!isTaggedTemplate && scanner2.getTokenFlags() & ${ts.TokenFlags.IsInvalid}) {
      reScanTemplateToken(false);
    }
    const fragment = parseLiteralLikeNode(token());
    Debug.assert(fragment.kind === ${head}, "Template head has wrong token kind");
    return fragment;`)
  checkProduction(parser, 'parseLiteralOfTemplateSpan', 'isTaggedTemplate', `
    if (token() === ${brace}) {
      reScanTemplateToken(isTaggedTemplate);
      return parseTemplateMiddleOrTemplateTail();
    } else {
      return parseExpectedToken(${tail}, Diagnostics._0_expected, tokenToString(${brace}));
    }`)
  checkProduction(parser, 'reScanTemplateToken', 'isTaggedTemplate',
    'return currentToken = scanner2.reScanTemplateToken(isTaggedTemplate);')
  check('parseTemplateMiddleOrTemplateTail', `
    const fragment = parseLiteralLikeNode(token());
    Debug.assert(fragment.kind === ${middle} || fragment.kind === ${tail}, "Template fragment has wrong token kind");
    return fragment;`)
  const start = f.createTemplateHead('a')
  const type = f.createTypeReferenceNode('T')
  const next = f.createTemplateLiteralTypeSpan(type, f.createTemplateMiddle('b'))
  const end = f.createTemplateLiteralTypeSpan(type, f.createTemplateTail('c'))
  const node = f.createTemplateLiteralType(start, [next, end])
  if (node.head !== start || start.kind !== head || next.type !== type || next.literal.kind !== middle ||
      end.type !== type || end.literal.kind !== tail || next.kind !== end.kind ||
      node.templateSpans.length !== 2 || node.templateSpans[0] !== next || node.templateSpans[1] !== end) {
    throw Error('Unexpected template literal type layout')
  }
  return { head, middle, tail, brace, tagged, expected: ts.Diagnostics._0_expected.code, root: node.kind, span: next.kind }
}

export function tupleProduction(parser) {
  const k = ts.SyntaxKind
  const f = ts.factory
  const open = k.OpenBracketToken
  const close = k.CloseBracketToken
  const dots = k.DotDotDotToken
  const colon = k.ColonToken
  const question = k.QuestionToken
  const { identifier } = declarationNames(parser)
  const { id, tokens } = listCases(parser).get('TupleElementTypes')
  checkCompilerCode('tuple item', listDispatch(parser).startArms.get(id),
    `return token() === ${k.CommaToken} || isStartOfType();`)
  const errors = tokenSwitch(parser.get('parsingContextErrors').body.statements[0], 'context')
  checkCompilerCode('tuple diagnostic', errors.get(id), 'return parseErrorAtCurrentToken(Diagnostics.Type_expected);')
  const check = (name, body) => checkProduction(parser, name, '', body)
  check('parseTupleType', `
    const pos = getNodePos();
    return finishNode(factory2.createTupleTypeNode(
      parseBracketedList(${id}, parseTupleElementNameOrTupleElementType, ${open}, ${close})), pos);`)
  check('isTupleElementName', `
    if (token() === ${dots}) {
      return tokenIsIdentifierOrKeyword(nextToken()) && isNextTokenColonOrQuestionColon();
    }
    return tokenIsIdentifierOrKeyword(token()) && isNextTokenColonOrQuestionColon();`)
  check('isNextTokenColonOrQuestionColon', `
    return nextToken() === ${colon} || token() === ${question} && nextToken() === ${colon};`)
  checkProduction(parser, 'parseIdentifierName', 'diagnosticMessage',
    'return createIdentifier(tokenIsIdentifierOrKeyword(token()), diagnosticMessage);')
  check('parseTupleElementNameOrTupleElementType', `
    if (lookAhead(isTupleElementName)) {
      const pos = getNodePos();
      const hasJSDoc = hasPrecedingJSDocComment();
      const dotDotDotToken = parseOptionalToken(${dots});
      const name = parseIdentifierName();
      const questionToken = parseOptionalToken(${question});
      parseExpected(${colon});
      const type = parseTupleElementType();
      const node = factory2.createNamedTupleMember(dotDotDotToken, name, questionToken, type);
      return withJSDoc(finishNode(node, pos), hasJSDoc);
    }
    return parseTupleElementType();`)
  check('parseTupleElementType', `
    const pos = getNodePos();
    if (parseOptional(${dots})) {
      return finishNode(factory2.createRestTypeNode(parseType()), pos);
    }
    const type = parseType();
    if (isJSDocNullableType(type) && type.pos === type.type.pos) {
      const node = factory2.createOptionalTypeNode(type.type);
      setTextRange(node, type);
      node.flags = type.flags;
      return node;
    }
    return type;`)
  const type = f.createTypeReferenceNode('T')
  const nullable = f.createJSDocNullableType(type, true)
  for (let kind = 0; kind < k.Count; kind++) {
    if (ts.isJSDocNullableType({ kind }) !== (kind === nullable.kind)) throw Error('Unexpected nullable predicate')
  }
  const optional = f.createOptionalTypeNode(nullable.type)
  const rest = f.createRestTypeNode(type)
  const name = f.createIdentifier('x')
  const spread = f.createToken(dots)
  const marker = f.createToken(question)
  const named = f.createNamedTupleMember(spread, name, marker, type)
  const tuple = f.createTupleTypeNode([named, optional, rest])
  if (optional.type !== type || rest.type !== type || named.name !== name || named.dotDotDotToken !== spread ||
      named.questionToken !== marker || named.type !== type || tuple.elements[0] !== named ||
      tuple.elements[1] !== optional || tuple.elements[2] !== rest) throw Error('Unexpected tuple layout')
  return { open, close, dots, colon, question, identifier, tokens, diagnostic: ts.Diagnostics.Type_expected.code,
    root: tuple.kind, named: named.kind, rest: rest.kind, nullable: nullable.kind, optional: optional.kind }
}

export function atomicTypes(parser, cases = nonArraySyntax(parser)) {
  const k = ts.SyntaxKind
  const stop = [k.CommaToken, k.CloseBraceToken, k.CloseParenToken, k.GreaterThanToken, k.EqualsToken, k.BarToken]
  const check = (name, body) => checkProduction(parser, name, '', body)
  check('parseJSDocUnknownOrNullableType', `
    const pos = getNodePos();
    nextToken();
    if (${stop.map(n => 'token() === ' + n).join(' || ')}) {
      return finishNode(factory2.createJSDocUnknownType(), pos);
    } else {
      return finishNode(factory2.createJSDocNullableType(parseType(), false), pos);
    }`)
  check('parseJSDocNonNullableType', `
    const pos = getNodePos();
    nextToken();
    return finishNode(factory2.createJSDocNonNullableType(parseNonArrayType(), false), pos);`)
  for (const name of ['ThisTypeNode', 'JSDocAllType']) {
    check('parse' + name, `const pos = getNodePos(); nextToken(); return finishNode(factory2.create${name}(), pos);`)
  }
  check('parseParenthesizedType', `
    const pos = getNodePos();
    parseExpected(${k.OpenParenToken});
    const type = parseType();
    parseExpected(${k.CloseParenToken});
    return finishNode(factory2.createParenthesizedType(type), pos);`)
  checkProduction(parser, 'parseLiteralTypeNode', 'negative', `
    const pos = getNodePos();
    if (negative) { nextToken(); }
    let expression = token() === ${k.TrueKeyword} || token() === ${k.FalseKeyword} || token() === ${k.NullKeyword}
      ? parseTokenNode() : parseLiteralLikeNode(token());
    if (negative) {
      expression = finishNode(factory2.createPrefixUnaryExpression(${k.MinusToken}, expression), pos);
    }
    return finishNode(factory2.createLiteralTypeNode(expression), pos);`)
  const select = predicate => [...cases.keys()].filter(n => predicate(cases.get(n), n)).sort((a, b) => a - b)
  return {
    explicit: select(() => true),
    keyword: select(([first, second], n) => first === n && second === k.TypeReference),
    literal: select(([root], n) => root === k.LiteralType && n !== k.MinusToken),
    star: select(([root]) => root === k.JSDocAllType),
    question: select(([root]) => root === k.JSDocUnknownType),
    stop, identifier: declarationNames(parser).identifier, assertion: assertionSyntax(parser)
  }
}

export function nonArraySyntax(parser) {
  const k = ts.SyntaxKind
  const cases = nonArrayCases(parser.get('parseNonArrayType'))
  declarationNames(parser)
  const check = (name, body) => checkProduction(parser, name, '', body)
  checkProduction(parser, 'parseOptionalToken', 't', `
    if (token() === t) { return parseTokenNode(); }
    return void 0;`)
  check('parseTokenNode', `
    const pos = getNodePos();
    const kind = token();
    nextToken();
    return finishNode(factoryCreateToken(kind), pos);`)
  check('parseKeywordAndNoDot', `
    const node = parseTokenNode();
    return token() === ${k.DotToken} ? void 0 : node;`)
  check('isStartOfTypeOfImportType', `nextToken(); return token() === ${k.ImportKeyword};`)
  check('nextTokenIsNumericOrBigIntLiteral', `
    nextToken();
    return token() === ${k.NumericLiteral} || token() === ${k.BigIntLiteral};`)
  check('nextTokenIsOpenParen', `return nextToken() === ${k.OpenParenToken};`)
  check('nextTokenIsIdentifierOrKeywordOnSameLine',
    'nextToken(); return tokenIsIdentifierOrKeyword(token()) && !scanner2.hasPrecedingLineBreak();')
  check('nextTokenIsIdentifier', 'nextToken(); return isIdentifier2();')
  check('isStartOfMappedType', `
    nextToken();
    if (token() === ${k.PlusToken} || token() === ${k.MinusToken}) {
      return nextToken() === ${k.ReadonlyKeyword};
    }
    if (token() === ${k.ReadonlyKeyword}) { nextToken(); }
    return token() === ${k.OpenBracketToken} && nextTokenIsIdentifier() && nextToken() === ${k.InKeyword};`)
  check('parseJSDocFunctionType', `
    const pos = getNodePos();
    const hasJSDoc = hasPrecedingJSDocComment();
    if (tryParse(nextTokenIsOpenParen)) {
      const parameters = parseParameters(4 | 32);
      const type = parseReturnType(${k.ColonToken}, false);
      return withJSDoc(finishNode(factory2.createJSDocFunctionType(parameters, type), pos), hasJSDoc);
    }
    return finishNode(factory2.createTypeReferenceNode(parseIdentifierName(), void 0), pos);`)
  checkProduction(parser, 'parseThisTypePredicate', 'lhs', `
    nextToken();
    return finishNode(factory2.createTypePredicateNode(void 0, lhs, parseType()), lhs.pos);`)
  check('parseAssertsTypePredicate', `
    const pos = getNodePos();
    const assertsModifier = parseExpectedToken(${k.AssertsKeyword});
    const parameterName = token() === ${k.ThisKeyword} ? parseThisTypeNode() : parseIdentifier();
    const type = parseOptional(${k.IsKeyword}) ? parseType() : void 0;
    return finishNode(factory2.createTypePredicateNode(assertsModifier, parameterName, type), pos);`)
  return cases
}

function checkCompilerCode(name, nodes, expected) {
  const printer = ts.createPrinter({ removeComments: true })
  const code = node => printer.printNode(ts.EmitHint.Unspecified, node, node.getSourceFile()).replace(/\s+/g, '')
  if (nodes.map(code).join('') !== expected.replace(/\s+/g, '')) throw Error('Unexpected ' + name)
}

export function invalidNames(parser) {
  const name = 'parseErrorForInvalidName'
  const helper = parser.get(name)
  checkCompilerCode('invalid name parameters', helper.parameters, 'nameDiagnostic blankDiagnostic tokenIfBlankName')
  checkCompilerCode('invalid name diagnostic', helper.body.statements, `
    if (token() === tokenIfBlankName) {
      parseErrorAtCurrentToken(blankDiagnostic);
    } else {
      parseErrorAtCurrentToken(nameDiagnostic, scanner2.getTokenValue());
    }`)
  const parent = parser.get('parseErrorForMissingSemicolonAfter')
  const switches = parent.body.statements.filter(ts.isSwitchStatement)
  if (switches.length !== 1 || switches[0].expression.getText() !== 'expressionText') {
    throw Error('Expected the missing semicolon name switch')
  }
  const diagnostic = node => {
    if (!ts.isPropertyAccessExpression(node) || node.expression.getText() !== 'Diagnostics') {
      throw Error('Expected a name diagnostic')
    }
    const code = ts.Diagnostics[node.name.text]?.code
    if (!Number.isInteger(code)) throw Error('Unknown name diagnostic')
    return code
  }
  const calls = new Set()
  const labels = []
  const rows = []
  for (const clause of switches[0].caseBlock.clauses) {
    if (!ts.isCaseClause(clause) || !ts.isStringLiteral(clause.expression)) throw Error('Expected name label')
    labels.push(clause.expression.text)
    if (!clause.statements.length) continue
    const [stmt, end] = clause.statements
    if (ts.isExpressionStatement(stmt) && ts.isCallExpression(stmt.expression) &&
        stmt.expression.expression.getText() === name) {
      const call = stmt.expression
      const [invalid, missing, token] = call.arguments
      if (clause.statements.length !== 2 || !ts.isReturnStatement(end) || end.expression ||
          call.arguments.length !== 3 || !ts.isNumericLiteral(token)) throw Error('Unexpected invalid name call')
      calls.add(call)
      for (const label of labels) {
        const head = ts.stringToToken(label)
        if (!Number.isInteger(head) || rows.some(row => row.head === head)) throw Error('Invalid declaration label')
        rows.push({ head, blank: Number(token.text), invalid: diagnostic(invalid), missing: diagnostic(missing) })
      }
    }
    labels.length = 0
  }
  function visit(node) {
    if (ts.isCallExpression(node) && node.expression.getText() === name && !calls.delete(node)) {
      throw Error('Unclassified invalid name call')
    }
    ts.forEachChild(node, visit)
  }
  for (const fn of parser.values()) visit(fn)
  if (calls.size || rows.length !== 4) throw Error('Incomplete invalid name switch')
  return rows
}

function scannerFactory(source) {
  const file = ts.createSourceFile('scanner.js', source, ts.ScriptTarget.Latest, true)
  if (file.parseDiagnostics.length || file.statements.length !== 1 ||
      !ts.isFunctionDeclaration(file.statements[0])) throw Error('Expected the TypeScript scanner')
  return file.statements[0].body.statements
}

export function docScan(parser, source = ts.createScanner.toString()) {
  const factory = scannerFactory(source)
  const body = name => factory.find(s => ts.isFunctionDeclaration(s) && s.name.text === name).body.statements
  const counter = factory.filter(ts.isVariableStatement).flatMap(s => [...s.declarationList.declarations])
    .filter(d => d.name.getText() === 'skipJsDocLeadingAsterisks')
  checkCompilerCode('initial JSDoc scan depth', counter, 'skipJsDocLeadingAsterisks = 0')
  checkCompilerCode('JSDoc scan depth', body('setSkipJsDocLeadingAsterisks'),
    'skipJsDocLeadingAsterisks += skip ? 1 : -1;')
  const scan = body('scan')
  checkCompilerCode('scanner full start and flag reset', scan.slice(0, 2), 'fullStartPos = pos; tokenFlags = 0;')
  const loop = scan[2]
  if (!ts.isWhileStatement(loop) || loop.expression.kind !== ts.SyntaxKind.TrueKeyword) {
    throw Error('Expected repeated trivia scanning')
  }
  const steps = loop.statement.statements
  checkCompilerCode('scanner physical start', steps.slice(0, 1), 'tokenStart = pos;')
  const dispatch = steps.find(ts.isSwitchStatement)
  const star = dispatch.caseBlock.clauses.find(c => ts.isCaseClause(c) && c.expression.text === '42')
  const line = ts.TokenFlags.PrecedingLineBreak
  const skipped = ts.TokenFlags.PrecedingJSDocLeadingAsterisks
  const token = ts.SyntaxKind.AsteriskToken
  checkCompilerCode('JSDoc leading star', star.statements, `
    if (charCodeUnchecked(pos + 1) === 61) {
      return pos += 2, token = ${ts.SyntaxKind.AsteriskEqualsToken};
    }
    if (charCodeUnchecked(pos + 1) === 42) {
      if (charCodeUnchecked(pos + 2) === 61) {
        return pos += 3, token = ${ts.SyntaxKind.AsteriskAsteriskEqualsToken};
      }
      return pos += 2, token = ${ts.SyntaxKind.AsteriskAsteriskToken};
    }
    pos++;
    if (skipJsDocLeadingAsterisks && (tokenFlags & ${skipped}) === 0 && tokenFlags & ${line}) {
      tokenFlags |= ${skipped};
      continue;
    }
    return token = ${token};`)
  const type = parser.get('parseJSDocType').body.statements
  checkCompilerCode('JSDoc type scan scope', type.slice(0, 2), `
    scanner2.setSkipJsDocLeadingAsterisks(true);
    const pos = getNodePos();`)
  checkCompilerCode('JSDoc path scan scope', type[2].thenStatement.statements.slice(-2), `
    scanner2.setSkipJsDocLeadingAsterisks(false);
    return finishNode(moduleTag, pos);`)
  checkCompilerCode('JSDoc parameter scan scope', type.slice(3), `
    const hasDotDotDot = parseOptional(26);
    let type = parseTypeOrTypePredicate();
    scanner2.setSkipJsDocLeadingAsterisks(false);
    if (hasDotDotDot) { type = finishNode(factory2.createJSDocVariadicType(type), pos); }
    if (token() === 64) {
      nextToken();
      return finishNode(factory2.createJSDocOptionalType(type), pos);
    }
    return type;`)
  return { token, line, skipped }
}

export function callableGuard(parser) {
  const body = name => parser.get(name).body.statements
  const k = ts.SyntaxKind
  const angle = k.LessThanToken
  const paren = k.OpenParenToken
  const abstract = k.AbstractKeyword
  const construct = k.NewKeyword
  checkCompilerCode('callable start', body('isStartOfFunctionTypeOrConstructorType'), `
    if (token() === ${angle}) { return true; }
    if (token() === ${paren} && lookAhead(isUnambiguouslyStartOfFunctionType)) { return true; }
    return token() === ${construct} || token() === ${abstract} && lookAhead(nextTokenIsNewKeyword);`)
  checkCompilerCode('abstract constructor', body('nextTokenIsNewKeyword'), `
    nextToken();
    return token() === ${construct};`)
  checkCompilerCode('constructor modifier', body('parseModifiersForConstructorType'), `
    let modifiers;
    if (token() === ${abstract}) {
      const pos = getNodePos();
      nextToken();
      const modifier = finishNode(factoryCreateToken(${abstract}), pos);
      modifiers = createNodeArray([modifier], pos);
    }
    return modifiers;`)
  checkCompilerCode('signature factory', body('parseFunctionOrConstructorType'), `
    const pos = getNodePos();
    const hasJSDoc = hasPrecedingJSDocComment();
    const modifiers = parseModifiersForConstructorType();
    const isConstructorType = parseOptional(${construct});
    Debug.assert(!modifiers || isConstructorType, "Per isStartOfFunctionOrConstructorType, a function type cannot have modifiers.");
    const typeParameters = parseTypeParameters();
    const parameters = parseParameters(4);
    const type = parseReturnType(${k.EqualsGreaterThanToken}, false);
    const node = isConstructorType ? factory2.createConstructorTypeNode(modifiers, typeParameters, parameters, type)
      : factory2.createFunctionTypeNode(typeParameters, parameters, type);
    return withJSDoc(finishNode(node, pos), hasJSDoc);`)
  const result = ts.factory.createKeywordTypeNode(k.UnknownKeyword)
  if (!ts.isFunctionTypeNode(ts.factory.createFunctionTypeNode(undefined, [], result)) ||
      ts.isFunctionTypeNode(ts.factory.createConstructorTypeNode(undefined, undefined, [], result))) {
    throw Error('Expected distinct function and constructor nodes')
  }
  checkCompilerCode('signature full start', body('getNodePos'), 'return scanner2.getTokenFullStart();')
  checkCompilerCode('signature position', body('finishNode').slice(0, 1),
    'setTextRangePosEnd(node, pos, end ?? scanner2.getTokenFullStart());')
  checkCompilerCode('signature range', body('parseErrorAtRange'), 'parseErrorAt(range.pos, range.end, message, ...args);')
  checkCompilerCode('diagnostic start', body('parseErrorAt'), 'return parseErrorAtPosition(start, end - start, message, ...args);')
  const reject = parser.get('parseFunctionOrConstructorTypeToError')
  checkCompilerCode('callable context', reject.parameters, 'isInUnionType')
  const statements = reject.body.statements
  const branch = statements[0].thenStatement.statements[2]
  function diagnostic(node) {
    if (!node || !ts.isPropertyAccessExpression(node) || node.expression.getText() !== 'Diagnostics' ||
        !Number.isInteger(ts.Diagnostics[node.name.text]?.code)) throw Error('Unknown callable diagnostic')
    return node.name.text
  }
  function select(block) {
    const pair = block.statements[0].expression.right
    if (!ts.isConditionalExpression(pair)) throw Error('Expected two callable diagnostics')
    return [diagnostic(pair.whenTrue), diagnostic(pair.whenFalse)]
  }
  const [fn, intersectionFn] = select(branch.thenStatement)
  const [ctor, intersectionCtor] = select(branch.elseStatement)
  checkCompilerCode('callable diagnostic', statements, `
    if (isStartOfFunctionTypeOrConstructorType()) {
      const type = parseFunctionOrConstructorType();
      let diagnostic;
      if (isFunctionTypeNode(type)) {
        diagnostic = isInUnionType ? Diagnostics.${fn} : Diagnostics.${intersectionFn};
      } else {
        diagnostic = isInUnionType ? Diagnostics.${ctor} : Diagnostics.${intersectionCtor};
      }
      parseErrorAtRange(type, diagnostic);
      return type;
    }
    return void 0;`)
  const row = (f, c) => ({ fn: ts.Diagnostics[f].code, ctor: ts.Diagnostics[c].code })
  return { angle, paren, abstract, construct, union: row(fn, ctor), intersection: row(intersectionFn, intersectionCtor) }
}

export function typeOperators(parser) {
  const k = ts.SyntaxKind
  const prefix = [k.KeyOfKeyword, k.UniqueKeyword, k.ReadonlyKeyword]
  const infer = k.InferKeyword
  const bang = k.ExclamationToken
  const question = k.QuestionToken
  const open = k.OpenBracketToken
  const close = k.CloseBracketToken
  const check = (name, body) => checkProduction(parser, name, '', body)
  check('parseTypeOperatorOrHigher', `
    const operator = token();
    switch (operator) {
      case ${prefix[0]}:
      case ${prefix[1]}:
      case ${prefix[2]}:
        return parseTypeOperator(operator);
      case ${infer}:
        return parseInferType();
    }
    return allowConditionalTypesAnd(parsePostfixTypeOrHigher);`)
  checkProduction(parser, 'parseTypeOperator', 'operator', `
    const pos = getNodePos();
    parseExpected(operator);
    return finishNode(factory2.createTypeOperatorNode(operator, parseTypeOperatorOrHigher()), pos);`)
  check('parseInferType', `
    const pos = getNodePos();
    parseExpected(${infer});
    return finishNode(factory2.createInferTypeNode(parseTypeParameterOfInferType()), pos);`)
  inferGuard(parser)
  declarationNames(parser)
  checkProduction(parser, 'parseIdentifier', 'diagnosticMessage privateIdentifierDiagnosticMessage',
    'return createIdentifier(isIdentifier2(), diagnosticMessage, privateIdentifierDiagnosticMessage);')
  checkProduction(parser, 'allowConditionalTypesAnd', 'func',
    `return doOutsideOfContext(${ts.NodeFlags.DisallowConditionalTypesContext}, func);`)
  checkProduction(parser, 'lookAhead', 'callback', 'return speculationHelper(callback, 1);')
  check('nextTokenIsStartOfType', 'nextToken(); return isStartOfType();')
  check('parsePostfixTypeOrHigher', `
    const pos = getNodePos();
    let type = parseNonArrayType();
    while (!scanner2.hasPrecedingLineBreak()) {
      switch (token()) {
        case ${bang}:
          nextToken();
          type = finishNode(factory2.createJSDocNonNullableType(type, true), pos);
          break;
        case ${question}:
          if (lookAhead(nextTokenIsStartOfType)) { return type; }
          nextToken();
          type = finishNode(factory2.createJSDocNullableType(type, true), pos);
          break;
        case ${open}:
          parseExpected(${open});
          if (isStartOfType()) {
            const indexType = parseType();
            parseExpected(${close});
            type = finishNode(factory2.createIndexedAccessTypeNode(type, indexType), pos);
          } else {
            parseExpected(${close});
            type = finishNode(factory2.createArrayTypeNode(type), pos);
          }
          break;
        default: return type;
      }
    }
    return type;`)
  const f = ts.factory
  const type = f.createKeywordTypeNode(k.UnknownKeyword)
  const index = f.createKeywordTypeNode(k.NeverKeyword)
  const param = f.createTypeParameterDeclaration(undefined, 'T', type)
  const access = f.createIndexedAccessTypeNode(type, index)
  if (access.objectType !== type || access.indexType !== index) throw Error('Swapped indexed access operands')
  for (const token of prefix) {
    const node = f.createTypeOperatorNode(token, type)
    if (node.operator !== token || node.type !== type || node.kind !== k.TypeOperator) throw Error('Bad type operator')
  }
  return { prefix, infer, bang, question, open, close, operatorNode: k.TypeOperator,
    inferNode: f.createInferTypeNode(param).kind, inferParam: param.kind,
    arrayNode: f.createArrayTypeNode(type).kind, indexNode: access.kind,
    bangNode: f.createJSDocNonNullableType(type, true).kind, questionNode: f.createJSDocNullableType(type, true).kind }
}

export function typeSeries(parser) {
  function production(name, expected) {
    const statements = parser.get(name).body.statements
    const [op, item, factory] = statements[0].expression.arguments
    if (!ts.isNumericLiteral(op) || !ts.isIdentifier(item) || item.text !== expected ||
        !ts.isPropertyAccessExpression(factory) ||
        !['createUnionTypeNode', 'createIntersectionTypeNode'].includes(factory.name.text)) {
      throw Error('Unexpected operand or factory for ' + name)
    }
    const make = factory.name.text
    checkCompilerCode(name, statements, `
      return parseUnionOrIntersectionType(${op.text}, ${expected}, factory2.${make});`)
    const left = ts.factory.createKeywordTypeNode(ts.SyntaxKind.UnknownKeyword)
    const right = ts.factory.createKeywordTypeNode(ts.SyntaxKind.NeverKeyword)
    const one = ts.factory[make]([left])
    const two = ts.factory[make]([left, right])
    if (one.kind !== two.kind || one.types.length !== 1 || one.types[0] !== left ||
        two.types.length !== 2 || two.types[0] !== left || two.types[1] !== right) {
      throw Error('Unexpected type sequence for ' + make)
    }
    return { op: Number(op.text), kind: one.kind }
  }
  const union = production('parseUnionTypeOrHigher', 'parseIntersectionTypeOrHigher')
  const intersection = production('parseIntersectionTypeOrHigher', 'parseTypeOperatorOrHigher')
  if (intersection.op === union.op) throw Error('Duplicate type operator')
  const series = parser.get('parseUnionOrIntersectionType')
  checkCompilerCode('type list parameters', series.parameters, 'operator parseConstituentType createTypeNode')
  checkCompilerCode('type list loop', series.body.statements, `
    const pos = getNodePos();
    const isUnionType = operator === ${union.op};
    const hasLeadingOperator = parseOptional(operator);
    let type = hasLeadingOperator && parseFunctionOrConstructorTypeToError(isUnionType) || parseConstituentType();
    if (token() === operator || hasLeadingOperator) {
      const types = [type];
      while (parseOptional(operator)) {
        types.push(parseFunctionOrConstructorTypeToError(isUnionType) || parseConstituentType());
      }
      type = finishNode(createTypeNode(createNodeArray(types, pos)), pos);
    }
    return type;`)
  checkCompilerCode('optional operator', parser.get('parseOptional').body.statements, `
    if (token() === t) {
      nextToken();
      return true;
    }
    return false;`)
  return { union, intersection }
}

export function conditionalProduction(parser) {
  const body = name => parser.get(name).body.statements
  const type = body('parseType')
  const branch = type[4]
  const steps = branch?.thenStatement?.statements
  const number = node => {
    const arg = node?.arguments?.[0]
    if (!arg || !ts.isNumericLiteral(arg)) throw Error('Expected conditional type token')
    return Number(arg.text)
  }
  const keyword = number(branch?.expression?.right)
  const question = number(steps?.[1]?.expression)
  const colon = number(steps?.[3]?.expression)
  const mode = i => {
    const name = steps[i].declarationList.declarations[0].initializer.expression.getText()
    if (!['disallowConditionalTypesAnd', 'allowConditionalTypesAnd'].includes(name)) {
      throw Error('Expected conditional type mode')
    }
    return name
  }
  const [bound, yes, no] = [0, 2, 4].map(mode)
  const flag = ts.NodeFlags.DisallowConditionalTypesContext
  const exclude = ts.NodeFlags.TypeExcludesFlags
  if (exclude & flag) throw Error('Conditional type context lost at entry')
  checkCompilerCode('conditional type production', type, `
    if (contextFlags & ${exclude}) {
      return doOutsideOfContext(${exclude}, parseType);
    }
    if (isStartOfFunctionTypeOrConstructorType()) {
      return parseFunctionOrConstructorType();
    }
    const pos = getNodePos();
    const type = parseUnionTypeOrHigher();
    if (!inDisallowConditionalTypesContext() && !scanner2.hasPrecedingLineBreak() && parseOptional(${keyword})) {
      const extendsType = ${bound}(parseType);
      parseExpected(${question});
      const trueType = ${yes}(parseType);
      parseExpected(${colon});
      const falseType = ${no}(parseType);
      return finishNode(factory2.createConditionalTypeNode(type, extendsType, trueType, falseType), pos);
    }
    return type;`)
  checkCompilerCode('conditional type guard', body('inDisallowConditionalTypesContext'), `return inContext(${flag});`)
  checkCompilerCode('flag test', body('inContext'), 'return (contextFlags & flags) !== 0;')
  checkCompilerCode('flag update', body('setContextFlag'), 'if (val) { contextFlags |= flag; } else { contextFlags &= ~flag; }')
  for (const inside of [true, false]) {
    const wrapper = inside ? 'disallowConditionalTypesAnd' : 'allowConditionalTypesAnd'
    const enter = inside ? 'doInsideOfContext' : 'doOutsideOfContext'
    const mask = inside ? 'contextFlagsToSet' : 'contextFlagsToClear'
    checkCompilerCode(wrapper, body(wrapper), `return ${enter}(${flag}, func);`)
    checkCompilerCode(enter, body(enter), `
      const ${mask} = context & ${inside ? '~' : ''}contextFlags;
      if (${mask}) {
        setContextFlag(${inside}, ${mask});
        const result = func();
        setContextFlag(${!inside}, ${mask});
        return result;
      }
      return func();`)
  }
  const modes = [bound, yes, no].map(name => name === 'allowConditionalTypesAnd')
  return { keyword, question, colon, modes }
}

export function inferGuard(parser) {
  const body = name => parser.get(name).body.statements
  const trial = body('tryParseConstraintOfInferType')
  const outer = trial[0]
  const condition = outer?.thenStatement?.statements?.[1]?.expression
  const keyword = outer?.expression?.arguments?.[0]
  const question = condition?.right?.right
  if (!keyword || !question || !ts.isNumericLiteral(keyword) || !ts.isNumericLiteral(question) ||
      Number(keyword.text) !== ts.SyntaxKind.ExtendsKeyword || Number(question.text) !== ts.SyntaxKind.QuestionToken) {
    throw Error('Unexpected infer constraint tokens')
  }
  checkCompilerCode('infer constraint guard', trial, `
    if (parseOptional(${keyword.text})) {
      const constraint = disallowConditionalTypesAnd(parseType);
      if (inDisallowConditionalTypesContext() || token() !== ${question.text}) {
        return constraint;
      }
    }`)
  const flag = ts.NodeFlags.DisallowConditionalTypesContext
  checkCompilerCode('constraint context entry', body('disallowConditionalTypesAnd'),
    `return doInsideOfContext(${flag}, func);`)
  checkCompilerCode('constraint context test', body('inDisallowConditionalTypesContext'),
    `return inContext(${flag});`)
  checkCompilerCode('infer parameter', body('parseTypeParameterOfInferType'), `
    const pos = getNodePos();
    const name = parseIdentifier();
    const constraint = tryParse(tryParseConstraintOfInferType);
    const node = factory2.createTypeParameterDeclaration(void 0, name, constraint);
    return finishNode(node, pos);`)
  checkCompilerCode('constraint speculation', body('tryParse'), 'return speculationHelper(callback, 0);')
  checkCompilerCode('constraint rollback', body('speculationHelper'), `
    const saveToken = currentToken;
    const saveParseDiagnosticsLength = parseDiagnostics.length;
    const saveParseErrorBeforeNextFinishedNode = parseErrorBeforeNextFinishedNode;
    const saveContextFlags = contextFlags;
    const result = speculationKind !== 0 ? scanner2.lookAhead(callback) : scanner2.tryScan(callback);
    Debug.assert(saveContextFlags === contextFlags);
    if (!result || speculationKind !== 0) {
      currentToken = saveToken;
      if (speculationKind !== 2) { parseDiagnostics.length = saveParseDiagnosticsLength; }
      parseErrorBeforeNextFinishedNode = saveParseErrorBeforeNextFinishedNode;
    }
    return result;`)
  return { keyword: Number(keyword.text), question: Number(question.text) }
}

export function parameterGuard(parser) {
  const k = ts.SyntaxKind
  const body = name => parser.get(name).body.statements
  const { identifier, reserved } = declarationNames(parser)
  const patterns = [k.OpenBracketToken, k.OpenBraceToken]
  checkCompilerCode('parameter name start', body('isParameterNameStart'),
    `return isBindingIdentifier() || token() === ${patterns[0]} || token() === ${patterns[1]};`)
  checkCompilerCode('ordinary parameter', body('parseParameter'), 'return parseParameterWorker(inOuterAwaitContext);')
  checkCompilerCode('speculative parameter', body('parseParameterForSpeculation'),
    'return parseParameterWorker(inOuterAwaitContext, false);')
  checkCompilerCode('parameter list mode', body('parseParametersWorker'), `
    const savedYieldContext = inYieldContext();
    const savedAwaitContext = inAwaitContext();
    setYieldContext(!!(flags & 1));
    setAwaitContext(!!(flags & 2));
    const parameters = flags & 32 ? parseDelimitedList(17, parseJSDocParameter) :
        parseDelimitedList(16, () => allowAmbiguity ? parseParameter(savedAwaitContext) :
            parseParameterForSpeculation(savedAwaitContext));
    setYieldContext(savedYieldContext);
    setAwaitContext(savedAwaitContext);
    return parameters;`)
  checkCompilerCode('ordinary parameter list', body('parseParameters').slice(1, 2),
    'const parameters = parseParametersWorker(flags, true);')
  checkCompilerCode('arrow prediction', body('tryParseParenthesizedArrowFunctionExpression'), `
    const triState = isParenthesizedArrowFunctionExpression();
    if (triState === 0) { return void 0; }
    return triState === 1 ? parseParenthesizedArrowFunctionExpression(true, true) :
        tryParse(() => parsePossibleParenthesizedArrowFunctionExpression(allowReturnTypeInArrowFunction));`)
  checkCompilerCode('speculative arrow', body('parsePossibleParenthesizedArrowFunctionExpression').slice(2, 3),
    'const result = parseParenthesizedArrowFunctionExpression(false, allowReturnTypeInArrowFunction);')
  checkCompilerCode('arrow parameter mode', body('parseParenthesizedArrowFunctionExpression').slice(6, 7), `
    if (!parseExpected(${k.OpenParenToken})) {
      if (!allowAmbiguity) { return void 0; }
      parameters = createMissingList();
    } else {
      if (!allowAmbiguity) {
        const maybeParameters = parseParametersWorker(isAsync, allowAmbiguity);
        if (!maybeParameters) { return void 0; }
        parameters = maybeParameters;
      } else {
        parameters = parseParametersWorker(isAsync, allowAmbiguity);
      }
      if (!parseExpected(${k.CloseParenToken}) && !allowAmbiguity) { return void 0; }
    }`)
  const worker = parser.get('parseParameterWorker')
  if (worker.parameters.length !== 2) throw Error('Expected two parameter worker arguments')
  checkCompilerCode('parameter outer await', [worker.parameters[0]], 'inOuterAwaitContext')
  checkCompilerCode('parameter mode default', [worker.parameters[1]], 'allowAmbiguity = true')
  const receiver = k.ThisKeyword
  const rest = k.DotDotDotToken
  const optional = k.QuestionToken
  checkCompilerCode('parameter guard', worker.body.statements, `
    const pos = getNodePos();
    const hasJSDoc = hasPrecedingJSDocComment();
    const modifiers = inOuterAwaitContext ? doInAwaitContext(() => parseModifiers(true)) :
        doOutsideOfAwaitContext(() => parseModifiers(true));
    if (token() === ${receiver}) {
      const node2 = factory2.createParameterDeclaration(modifiers, void 0, createIdentifier(true),
          void 0, parseTypeAnnotation(), void 0);
      const modifier = firstOrUndefined(modifiers);
      if (modifier) {
        parseErrorAtRange(modifier, Diagnostics.Neither_decorators_nor_modifiers_may_be_applied_to_this_parameters);
      }
      return withJSDoc(finishNode(node2, pos), hasJSDoc);
    }
    const savedTopLevel = topLevel;
    topLevel = false;
    const dotDotDotToken = parseOptionalToken(${rest});
    if (!allowAmbiguity && !isParameterNameStart()) { return void 0; }
    const node = withJSDoc(finishNode(factory2.createParameterDeclaration(modifiers, dotDotDotToken,
        parseNameOfParameter(modifiers), parseOptionalToken(${optional}), parseTypeAnnotation(), parseInitializer()),
        pos), hasJSDoc);
    topLevel = savedTopLevel;
    return node;`)
  return { identifier, reserved, patterns, receiver, rest, optional }
}

export function yieldCases(parser) {
  const k = ts.SyntaxKind
  const body = name => parser.get(name).body.statements
  const check = checkCompilerCode
  check('yield operand', [body('parseYieldExpression')[2].expression],
    `!scanner2.hasPrecedingLineBreak() && (token() === ${k.AsteriskToken} || isStartOfExpression())`)
  check('binary expression start', body('isBinaryOperator2'), `
    if (inDisallowInContext() && token() === ${k.InKeyword}) { return false; }
    return getBinaryOperatorPrecedence(token()) > 0;`)
  check('identifier start', body('isIdentifier2'), `
    if (token() === ${k.Identifier}) { return true; }
    if (token() === ${k.YieldKeyword} && inYieldContext()) { return false; }
    if (token() === ${k.AwaitKeyword} && inAwaitContext()) { return false; }
    return token() > ${k.LastReservedWord};`)
  const left = body('isStartOfLeftHandSideExpression')
  const unary = body('isStartOfExpression')
  const follower = body('nextTokenIsOpenParenOrLessThanOrDot')
  if (left.length !== 1 || unary.length !== 2 || follower.length !== 2) throw Error('Unexpected expression start')
  check('expression prefix', [unary[0]], 'if (isStartOfLeftHandSideExpression()) { return true; }')
  const starts = tokenSwitch(left[0])
  const prefixes = tokenSwitch(unary[1])
  const afterImport = tokenSwitch(follower[0], 'nextToken()', false)
  check('import fallback', [follower[1]], 'return false;')
  check('import lookahead', starts.get(k.ImportKeyword), 'return lookAhead(nextTokenIsOpenParenOrLessThanOrDot);')
  check('left fallback', starts.get(null), 'return isIdentifier2();')
  check('unary fallback', prefixes.get(null), 'if (isBinaryOperator2()) { return true; } return isIdentifier2();')
  starts.delete(null)
  starts.delete(k.ImportKeyword)
  prefixes.delete(null)
  for (const arms of [starts, prefixes, afterImport]) {
    for (const branch of arms.values()) check('expression case', branch, 'return true;')
  }
  if (!prefixes.has(k.YieldKeyword) || !prefixes.has(k.AwaitKeyword)) throw Error('Missing context override')
  const ordinary = []
  for (let t = 0; t <= k.LastToken; t++) {
    if (starts.has(t) || prefixes.has(t) || t === k.Identifier || t > k.LastReservedWord ||
        t === k.AsteriskToken || ts.getBinaryOperatorPrecedence(t) > 0) ordinary.push(t)
  }
  if (ordinary.includes(k.ImportKeyword) || !ordinary.includes(k.InKeyword) ||
      starts.has(k.InKeyword) || prefixes.has(k.InKeyword)) throw Error('Unexpected context-sensitive start')
  return { ordinary, afterImport: [...afterImport.keys()] }
}

export function updateCases(fn) {
  if (fn.body.statements.length !== 1) throw Error('Expected update token switch')
  const arms = tokenSwitch(fn.body.statements[0])
  const excluded = []
  let jsx
  for (const [k, statements] of arms) {
    if (statements.length !== 1) throw Error('Unexpected update branch length')
    const branch = statements[0]
    if (k === null) {
      if (branch.getText() !== 'return true;') throw Error('Unexpected update fallback')
    } else if (branch.getText() === 'return false;') {
      excluded.push(k)
    } else {
      if (jsx !== undefined || !ts.isIfStatement(branch) || branch.elseStatement ||
          branch.expression.getText() !== 'languageVariant !== 1' ||
          !ts.isBlock(branch.thenStatement) || branch.thenStatement.statements.length !== 1 ||
          branch.thenStatement.statements[0].getText() !== 'return false;') {
        throw Error('Unexpected language variant guard')
      }
      jsx = k
    }
  }
  if (jsx === undefined) throw Error('Missing language variant guard')
  return { excluded, jsx }
}

export function nonArrayCases(fn) {
  if (fn.body.statements.length !== 1) throw Error('Expected non-array type switch')
  const arms = tokenSwitch(fn.body.statements[0])
  if (arms.size !== 34 || arms.get(null).length !== 1 || arms.get(null)[0].getText() !== 'return parseTypeReference();') {
    throw Error('Unexpected type reference fallback')
  }
  arms.delete(null)
  const k = ts.SyntaxKind
  const splits = new Map([
    [k.AsteriskEqualsToken, ['scanner2.reScanAsteriskEqualsToken();', k.AsteriskToken]],
    [k.QuestionQuestionToken, ['scanner2.reScanQuestionToken();', k.QuestionToken]]
  ])
  const cases = new Map()
  const labels = [...arms.keys()]
  for (const [i, token] of labels.entries()) {
    const body = arms.get(token)
    if (body.length !== 1) throw Error('Unexpected type branch')
    if (splits.has(token)) {
      const [rescan, next] = splits.get(token)
      if (body[0].getText() !== rescan || labels[i + 1] !== next) throw Error('Unexpected type rescan')
      cases.set(token, typeRoots(next, arms.get(next)[0]))
    } else {
      cases.set(token, typeRoots(token, body[0]))
    }
  }
  return cases
}

function declarationRoots(body) {
  const [action] = body
  if (body.length !== 1 || !ts.isReturnStatement(action) || !ts.isCallExpression(action.expression)) {
    throw Error('Expected declaration parser call')
  }
  const call = action.expression
  if (!ts.isIdentifier(call.expression) || !call.expression.text.startsWith('parse') ||
      call.arguments.map(a => a.getText()).join(',') !== 'pos,hasJSDoc,modifiersIn') {
    throw Error('Unexpected declaration parser signature')
  }
  return call.expression.text.slice(5).split('Or').map(name => {
    const kind = ts.SyntaxKind[name]
    if (!Number.isInteger(kind) || !ts.isStatement({ kind })) throw Error('Unexpected declaration root ' + name)
    return kind
  })
}

function exportRoots(body) {
  if (body.length !== 2 || !ts.isExpressionStatement(body[0]) || body[0].expression.getText() !== 'nextToken()') {
    throw Error('Expected export keyword consumption')
  }
  const arms = tokenSwitch(body[1])
  const k = ts.SyntaxKind
  const expected = new Map([[k.DefaultKeyword, k.ExportAssignment], [k.EqualsToken, k.ExportAssignment],
    [k.AsKeyword, k.NamespaceExportDeclaration], [null, k.ExportDeclaration]])
  const roots = new Set()
  for (const [token, branch] of arms) {
    const result = declarationRoots(branch)
    if (result.length !== 1 || result[0] !== expected.get(token)) throw Error('Unexpected export dispatch')
    expected.delete(token)
    roots.add(result[0])
  }
  if (expected.size) throw Error('Incomplete export switch')
  return [...roots]
}

export function declarationCases(fn) {
  if (fn.body.statements.length !== 1) throw Error('Expected declaration worker')
  const arms = tokenSwitch(fn.body.statements[0])
  const [guard, fallback] = arms.get(null)
  if (arms.size !== 16 || arms.get(null).length !== 2 || !ts.isIfStatement(guard) ||
      guard.expression.getText() !== 'modifiersIn' || fallback.getText() !== 'return void 0;') {
    throw Error('Incomplete declaration dispatch')
  }
  const missing = guard.thenStatement.statements[0].declarationList.declarations[0].initializer
  if (!ts.isCallExpression(missing) || missing.expression.getText() !== 'createMissingNode' ||
      Number(missing.arguments[0].getText()) !== ts.SyntaxKind.MissingDeclaration) {
    throw Error('Expected missing declaration recovery')
  }
  arms.delete(null)
  const cases = new Map()
  for (const [token, body] of arms) {
    cases.set(token, token === ts.SyntaxKind.ExportKeyword ? exportRoots(body) : declarationRoots(body))
  }
  return cases
}

export function statementFields(visit = ts.forEachChild) {
  return nodeFields(kind => ts.isStatement({ kind }) && kind !== ts.SyntaxKind.MissingDeclaration, visit)
}

export function expressionFields(visit = ts.forEachChild) {
  const kinds = new Set([
    ts.SyntaxKind.BinaryExpression, ts.SyntaxKind.AsExpression, ts.SyntaxKind.SatisfiesExpression,
    ts.SyntaxKind.ConditionalExpression, ts.SyntaxKind.YieldExpression, ts.SyntaxKind.ArrowFunction,
    ts.SyntaxKind.PrefixUnaryExpression, ts.SyntaxKind.PostfixUnaryExpression, ts.SyntaxKind.DeleteExpression,
    ts.SyntaxKind.TypeOfExpression, ts.SyntaxKind.VoidExpression, ts.SyntaxKind.AwaitExpression,
    ts.SyntaxKind.TypeAssertionExpression, ts.SyntaxKind.PropertyAccessExpression, ts.SyntaxKind.ElementAccessExpression,
    ts.SyntaxKind.NonNullExpression, ts.SyntaxKind.CallExpression, ts.SyntaxKind.NewExpression,
    ts.SyntaxKind.TaggedTemplateExpression, ts.SyntaxKind.ExpressionWithTypeArguments,
    ts.SyntaxKind.MetaProperty, ts.SyntaxKind.ParenthesizedExpression, ts.SyntaxKind.ArrayLiteralExpression,
    ts.SyntaxKind.ObjectLiteralExpression, ts.SyntaxKind.SpreadElement, ts.SyntaxKind.TemplateExpression,
    ts.SyntaxKind.TemplateSpan, ts.SyntaxKind.FunctionExpression, ts.SyntaxKind.ClassExpression
  ])
  return nodeFields(kind => kinds.has(kind), visit)
}

export function checkLayouts(kinds) {
  const k = ts.SyntaxKind
  const expected = new Set([k.JsxText])
  const excluded = new Set([k.SyntheticExpression, k.MissingDeclaration, k.ImportTypeAssertionContainer])
  for (let i = k.FirstNode; i <= k.SourceFile; i++) {
    if (!excluded.has(i)) expected.add(i)
  }
  for (let i = k.JSDocAllType; i <= k.JSDocNamepathType; i++) expected.add(i)
  for (const kind of kinds) {
    if (!expected.delete(kind)) throw Error('Unexpected or duplicate syntax layout ' + kind)
  }
  if (expected.size) throw Error('Missing syntax layouts ' + [...expected].join(', '))
}

export function docFields(visit = ts.forEachChild) {
  const k = ts.SyntaxKind
  return nodeFields(kind => kind >= k.JSDocAllType && kind <= k.JSDocNamepathType, visit)
}

export function memberFields(visit = ts.forEachChild) {
  const k = ts.SyntaxKind
  return nodeFields(kind => (kind >= k.PropertySignature && kind <= k.IndexSignature) ||
    kind === k.SemicolonClassElement || (kind >= k.PropertyAssignment && kind <= k.SpreadAssignment), visit)
}

export function declarationChildren(visit = ts.forEachChild) {
  const k = ts.SyntaxKind
  const kinds = new Set([k.QualifiedName, k.OmittedExpression, k.ImportClause, k.NamespaceImport, k.NamedImports,
    k.ImportSpecifier, k.NamedExports, k.NamespaceExport, k.ExportSpecifier, k.ExternalModuleReference,
    k.HeritageClause, k.ImportAttributes, k.ImportAttribute, k.EnumMember])
  return nodeFields(kind => kinds.has(kind), visit)
}

export function containerFields(visit = ts.forEachChild) {
  const k = ts.SyntaxKind
  const kinds = new Set([k.ModuleBlock, k.CaseBlock, k.CaseClause, k.DefaultClause, k.CatchClause, k.SourceFile])
  return nodeFields(kind => kinds.has(kind), visit)
}

export function bindingFields(visit = ts.forEachChild) {
  const k = ts.SyntaxKind
  const kinds = new Set([k.ComputedPropertyName, k.TypeParameter, k.Parameter, k.Decorator, k.ObjectBindingPattern,
    k.ArrayBindingPattern, k.BindingElement, k.VariableDeclaration, k.VariableDeclarationList])
  return nodeFields(kind => kinds.has(kind), visit)
}

export function jsxFields(visit = ts.forEachChild) {
  return nodeFields(kind => kind === ts.SyntaxKind.JsxText ||
    (kind >= ts.SyntaxKind.JsxElement && kind <= ts.SyntaxKind.JsxNamespacedName), visit)
}

export function typeFields(visit = ts.forEachChild) {
  return nodeFields(kind => kind >= ts.SyntaxKind.FirstTypeNode && kind <= ts.SyntaxKind.LastTypeNode, visit)
}

function nodeFields(include, visit) {
  if (ts.version !== '5.9.3') throw Error('Expected TypeScript 5.9.3')
  const path = createRequire(import.meta.url).resolve('typescript/lib/typescript.d.ts')
  const program = ts.createProgram([path], { noLib: true, noResolve: true })
  const file = program.getSourceFile(path)
  if (file.parseDiagnostics.length) throw Error('Invalid compiler declarations')
  const checker = program.getTypeChecker()
  const scope = file.statements.find(s => ts.isModuleDeclaration(s) && s.name.text === 'ts')
  const aliases = new Map([
    ['TypeAssertion', 'TypeAssertionExpression'],
    ['TypeParameterDeclaration', 'TypeParameter'],
    ['ParameterDeclaration', 'Parameter'],
    ['ConstructorDeclaration', 'Constructor'],
    ['GetAccessorDeclaration', 'GetAccessor'],
    ['SetAccessorDeclaration', 'SetAccessor'],
    ['CallSignatureDeclaration', 'CallSignature'],
    ['ConstructSignatureDeclaration', 'ConstructSignature'],
    ['IndexSignatureDeclaration', 'IndexSignature']
  ])
  const layouts = new Map()
  for (const declaration of scope.body.statements) {
    if (!ts.isInterfaceDeclaration(declaration)) continue
    const typeName = declaration.name.text
    const candidate = typeName.replace(/Node$/, '')
    const concrete = ts.SyntaxKind[candidate]
    const typed = concrete >= ts.SyntaxKind.FirstTypeNode && concrete <= ts.SyntaxKind.LastTypeNode
    if (typed && typeName === candidate && !['NamedTupleMember', 'TemplateLiteralTypeSpan'].includes(typeName)) continue
    if (['TypeParameter', 'AssertEntry', 'AssertClause'].includes(typeName)) continue
    const name = typed ? candidate : aliases.get(typeName) ?? typeName
    const kind = ts.SyntaxKind[name]
    if (!Number.isInteger(kind) || kind > ts.SyntaxKind.JSDocNamepathType ||
        !include(kind)) continue
    const type = checker.getTypeAtLocation(declaration)
    const property = key => type.getProperty(key)?.valueDeclaration
    if (name === 'SourceFile' && property('kind')?.parent !== declaration) continue
    if (layouts.has(kind) || property('kind')?.type.getText() !== 'SyntaxKind.' + name) {
      throw Error('Unexpected syntax interface ' + name)
    }
    const fields = []
    function add(key, array) {
      if (typeof key !== 'string' || fields.some(f => f.key === key)) throw Error('Invalid child visit')
      const member = property(key)
      if (!member && name === 'FunctionType' && key === 'modifiers' && array) {
        fields.push({ key, array, type: 'never', optional: false })
        return
      }
      const assignment = name === 'PropertyAssignment' || name === 'ShorthandPropertyAssignment'
      if (!member && key === 'modifiers' && array &&
          (name === 'NamespaceExportDeclaration' || name === 'ClassStaticBlockDeclaration' || assignment)) {
        fields.push({ key, array, type: null, optional: null })
        return
      }
      if (!member && name === 'PropertySignature' && key === 'initializer' && !array) {
        fields.push({ key, array, type: 'Expression', optional: true })
        return
      }
      if (!member && assignment && (key === 'questionToken' || key === 'exclamationToken') && !array) {
        fields.push({ key, array, type: key === 'questionToken' ? 'QuestionToken' : 'ExclamationToken', optional: true })
        return
      }
      if (!member && key === 'questionDotToken' && !array &&
          (name === 'NewExpression' || name === 'TaggedTemplateExpression')) {
        const tag = name === 'TaggedTemplateExpression'
        fields.push({ key, array, type: tag ? 'QuestionDotToken' : 'never', optional: tag })
        return
      }
      if (!member || !ts.isPropertySignature(member)) throw Error(`Unknown child ${name}.${key}`)
      const declared = member.parent !== declaration && member.parent.typeParameters?.length
        ? checker.typeToString(checker.getTypeOfSymbolAtLocation(type.getProperty(key), declaration), declaration)
        : member.type.getText()
      let text = declared.replace(/ \| undefined$/, '')
      if (text === 'JsxAttributeValue' || text === 'PropertyName') {
        const alias = scope.body.statements.find(s => ts.isTypeAliasDeclaration(s) && s.name.text === text)
        if (!alias || !ts.isUnionTypeNode(alias.type) || !alias.type.types.every(t =>
          ts.isTypeReferenceNode(t) && ts.isIdentifier(t.typeName) && !t.typeArguments &&
          Number.isInteger(ts.SyntaxKind[t.typeName.text]))) throw Error('Unsupported ' + text)
        text = alias.type.types.map(t => t.typeName.text).join(' | ')
      }
      const list = /^NodeArray<(.+)>$/.exec(text)
      if (array !== !!list) throw Error(`Unexpected cardinality of ${name}.${key}`)
      const indexResult = name === 'IndexSignature' && key === 'type'
      if (indexResult && (text !== 'TypeNode' || member.questionToken)) throw Error('Unexpected index signature type')
      fields.push({ key, array, type: list ? list[1] : text, optional: indexResult || !!member.questionToken })
    }
    const node = new Proxy({ kind }, { get: (_, key) => key === 'kind' ? kind : key })
    visit(node, key => add(key, false), key => add(key, true))
    if (!fields.length && !['EmptyStatement', 'DebuggerStatement', 'ThisType',
      'JsxText', 'JsxOpeningFragment', 'JsxClosingFragment', 'OmittedExpression', 'SemicolonClassElement',
      'JSDocAllType', 'JSDocUnknownType', 'JSDocNamepathType'].includes(name)) {
      throw Error('Missing visits for ' + name)
    }
    layouts.set(kind, { name, fields })
  }
  for (let kind = 0; kind <= ts.SyntaxKind.JSDocNamepathType; kind++) {
    if (include(kind) && !layouts.has(kind)) {
      throw Error('Missing syntax interface ' + kind)
    }
  }
  return new Map([...layouts].sort(([a], [b]) => a - b))
}

export function productionEvidence(parser) {
  conditionalProduction(parser)
  variableStatement(parser)
  genericProduction(parser)
  typeStarts(parser)
  typeArguments(parser)
  typeSeries(parser)
  callableGuard(parser)
  typeOperators(parser)
  atomicTypes(parser)
  tupleProduction(parser)
  templateProduction(parser)
  const base = {
    production: 'parse_base', source: 'types', visibility: '',
    bridge: {
      file: 'Arguments', theorem: 'base-selection',
      conclusion: 'm ≡ gram.mark p.old → base-result.Result 256 p.old p.new r'
    },
    clauses: {
      start: 'Types.Asserts mark p.old p.new result',
      derivation: 'Modules.NamedBase Links.NamedType mark p.old p.new result',
      grammar: 'Links.ObjectType mark p.old p.new result',
      nested: 'p.old.token.kind ≡ 23 → Links.Tuple mark p.old p.new result',
      transition: 'Links.Grouping mark p.old p.new result',
      run: 'Types.Literals mark p.old p.new result',
      rescan: 'Links.Rescanned mark p.old p.new result',
      failure: 'Types.InvalidBase p.old p.new result',
      template: 'p.old.token.kind ≡ 16 → Links.TypeTemplate mark p.old p.new result',
      bang: 'p.old.token.kind ≡ 54 → Links.NonNull mark p.old p.new result',
      form: 'mark ≡ Grammar.mark p.old → result ≡ Ok tt → Roots.Builds Types.Base p.old p.new × ' +
        'Types.Lead p.old.token.kind (Statements.last p.new).kind',
      frame: 'Grammar.Frame p.old p.new',
      depth: 'result ≡ Ok tt → p.new.depth ≡ p.old.depth'
    }
  }
  const assertion = {
    production: 'parse_assertion', source: 'types', visibility: '', requires: 'p.old.token.kind ≡ 131',
    clauses: {
      derivation: 'Links.Assertion mark p.old p.new result',
      choice: 'AssertionResult.Result 256 mark p.old p.new result'
    }
  }
  const typeEntry = (production, rule, choice, extra = {}) => ({
    production, source: 'types', visibility: '', ...extra, clauses: {
      derivation: 'Links.' + rule + ' p.old p.new result', choice: choice + ' p.old p.new result'
    }
  })
  const template = typeEntry('parse_template_type', 'TypeTemplate mark', 'TypeTemplateResult.Result 256 mark',
    { requires: 'p.old.token.kind ≡ 16' })
  const tuple = typeEntry('parse_tuple', 'Tuple mark', 'TupleResult.Result 256 mark', { requires: 'p.old.token.kind ≡ 23' })
  const tupleMember = typeEntry('parse_tuple_member', 'TupleMember', 'TupleMemberResult.Checked 256')
  const tupleElement = typeEntry('parse_tuple_type', 'TupleValue', 'TupleElementResult.Result 256')
  const atom = (kind, ...predicates) => ({
    grammar: 'AtomBranch', entries: [base], kind, predicateModule: 'CompilerAtoms', predicates
  })
  const operand = { source: 'types', production: 'parse_operand', visibility: '', clauses: {
    derivation: 'Modules.OperandParse Links.BaseType conditional p.old p.new result',
    choice: 'OperandResult.Result 256 conditional p.old p.new result'
  } }
  const index = { source: 'types', production: 'parse_index_type', visibility: '',
    requires: 'p.old.token.kind ≡ 23', clauses: {
      derivation: 'Links.Index mark p.old p.new result',
      choice: 'IndexProduction.Result 256 mark p.old p.new result'
    } }
  const infer = { source: 'types', production: 'parse_infer', visibility: '',
    requires: 'p.old.token.kind ≡ 140', clauses: {
      derivation: 'Links.Infer conditional p.old p.new result',
      choice: 'InferResult.Result 256 conditional p.old p.new result'
    } }
  const head = { source: 'types', production: 'entity_head', clauses: {
    transition: 'Modules.EntityHead strict missing p.old p.new result'
  } }
  const bound = { source: 'types', production: 'infer_bound', visibility: '', clauses: {
    derivation: 'Links.InferBound conditional p.old p.new result',
    choice: 'InferBoundResult.Result 256 conditional p.old p.new result'
  } }
  const seriesEntry = (name, args, choice = 'SeriesAgreement.' + name) => {
    const suffix = 'conditional ' + args + 'p.old p.new result'
    return { source: 'types', production: 'parse_' + name.toLowerCase(), visibility: '', clauses: {
      derivation: 'Unions.' + name + ' Links.BaseType ' + suffix,
      grammar: 'SeriesResult.' + name + ' 256 ' + suffix,
      choice: choice + ' 256 ' + suffix
    } }
  }
  const union = seriesEntry('Union', '')
  const intersection = seriesEntry('Intersection', 'union ')
  const constituent = seriesEntry('Constituent', 'union intersection ', 'ConstituentAgreement.Meaning')
  const series = (entries, predicates) => ({
    grammar: 'SeriesResult', entries, predicateModule: 'CompilerTypeSeries', predicates
  })
  const reference = { source: 'types', production: 'parse_reference', visibility: '', clauses: {
    derivation: 'Modules.Reference Links.NamedType mark p.old p.new result',
    choice: 'ReferenceResult.Result 256 mark p.old p.new result'
  } }
  const argumentsList = { source: 'types', production: 'parse_type_arguments', clauses: {
    run: 'Derivations.Run (Links.type-arguments p.old p.new result)',
    choice: 'ArgumentResult.Result 256 p.old p.new result'
  } }
  const branch = (kind, ...extra) => ({
    grammar: 'ReferenceBranch', kind, entries: [reference, ...extra],
    predicates: ['ref_typeOf', 'ref_fromImport', 'ref_dot', 'ReferenceTail', kind]
  })
  const genericList = { source: 'types', production: 'parse_type_parameters', clauses: {
    derivation: 'Links.GenericList conditional p.old p.new result',
    choice: 'GenericResult.Result 256 conditional p.old p.new result'
  } }
  return new Map([
    ['parseType', {
      source: 'types', production: 'parse_type', flag: 'conditional', goal: 'typed',
      grammar: 'ConditionalAgreement', contract: 'TypeProduction.Verified', projection: '0.0',
      predicates: ['ConditionalStart']
    }],
    ['parseTypeAnnotation', {
      source: 'types', production: 'parse_annotation', flag: 'conditional', goal: 'annotation', fixed: ['false'],
      grammar: 'AnnotationProduction', contract: 'AnnotationProduction.Result', projection: '0.0.0',
      predicates: ['AnnotationStart']
    }],
    ['parseInitializer', {
      source: 'declaration', production: 'initializer', goal: 'initialize',
      grammar: 'InitializerProduction', contract: 'InitializerProduction.Result', projection: '0.0.0',
      predicates: ['InitializerStart']
    }],
    ['parseVariableDeclaration', {
      source: 'statement', production: 'parse_variable', flag: 'allow', goal: 'binding-variable',
      grammar: 'VariableProduction', contract: 'VariableResult.Declarator', projection: '0.0.0',
      predicates: ['PrivateName', 'DefiniteAssignment', 'privateNameError']
    }],
    ['parseVariableDeclarationList', {
      source: 'statement', production: 'parse_variables', flag: 'in_for', goal: 'variables',
      grammar: 'VariableListProduction', contract: 'VariableResult.Declarations', projection: '0.0.0',
      requires: 'Declarations.Head p.old', predicates: ['VariableHead', 'OmitVariables', 'VariableItem', 'VariableError']
    }],
    ['parseVariableStatement', {
      grammar: 'VariableBoundary',
      entries: [
        { source: 'statement', production: 'parse_statement', clauses: {
          run: 'Links.Selected file p.old p.new result',
          choice: 'StatementLookahead.Verdict 256 file p.old p.new result'
        } },
        { source: 'declaration', production: 'parse_declaration', clauses: {
          derivation: 'Links.Declaration p.old p.new result',
          choice: 'ModifiedResult.Whole 256 p.old p.new result'
        } }
      ],
      predicates: ['ExplicitSemicolon', 'CanInsert', 'expectedError', 'variableStatement', 'VariableHead']
    }],
    ['parseTypeParameter', {
      grammar: 'GenericParameter',
      entries: [
        { source: 'types', production: 'type_parameter_head', visibility: '', clauses: {
          derivation: 'Signatures.TypeParameterHead p.old p.new result',
          choice: 'GenericHead.Checked 256 p.old p.new result'
        } },
        { source: 'types', production: 'type_parameter_tail', visibility: '', clauses: {
          derivation: 'Links.GenericTail conditional p.old p.new result',
          choice: 'GenericParameter.Meaning 256 conditional p.old p.new result'
        } },
        { source: 'types', production: 'expression_constraint', visibility: '', clauses: {
          derivation: 'Links.ExpressionConstraint conditional p.old p.new result',
          choice: 'GenericFallback.Meaning 256 conditional p.old p.new result'
        } },
        genericList
      ],
      predicates: ['PlainType', 'ParenthesizedStart', 'NegativeLiteral', 'typeParen', 'StartTypeParameters',
        'genericExtends', 'genericDefault', 'typeParameter']
    }],
    ['parseTypeParameters', {
      entries: [genericList], flag: 'conditional', goal: 'type-parameters',
      grammar: 'GenericProduction', contract: 'GenericResult.Result', projection: '0.0.0',
      predicates: ['genericOpen', 'genericClose', 'genericComma', 'StartTypeParameters', 'typeParameterError']
    }],
    ['parseTypeArgumentsOfTypeReference', {
      entries: [reference, argumentsList], grammar: 'ReferenceSite',
      predicates: ['ReferenceTail', 'ReferenceArguments', 'TryArguments', 'shiftLeft',
        'genericOpen', 'argumentClose', 'argumentComma', 'TypeListItem']
    }],
    ['parseTypeReference', branch('ref_reference')],
    ['parseTypeQuery', branch('ref_query')],
    ['parseImportType', branch('ref_imported',
      { source: 'types', production: 'parse_attributes', visibility: '', clauses: {
        derivation: 'Links.Options p.old p.new result',
        compiler: 'result ≡ Ok tt → SourceFields.OptionsMeaning 256 p.old p.new'
      } },
      { source: 'statement', production: 'parse_attribute_list', clauses: {
        derivation: 'Links.AttributeList list p.old p.new result'
      } })],
    ['parseUnionTypeOrHigher', series([union], ['Union'])],
    ['parseIntersectionTypeOrHigher', series([intersection], ['Intersection'])],
    ['parseUnionOrIntersectionType', series([union, intersection, constituent],
      ['Union', 'Intersection', 'Active', 'NonParen', 'Paren', 'Constructor', 'issue'])],
    ['parseTypeOperatorOrHigher', {
      grammar: 'OperandProduction', entries: [operand], predicates: ['TypeOperator', 'type_infer']
    }],
    ['parseTypeOperator', {
      grammar: 'OperatorBranch', entries: [operand], predicates: ['TypeOperator', 'type_operatorNode']
    }],
    ['parsePostfixTypeOrHigher', {
      grammar: 'PostfixProduction', entries: [operand, index],
      predicates: ['type_bang', 'type_question', 'type_open', 'type_close', 'type_bangNode', 'type_questionNode',
        'type_arrayNode', 'type_indexNode', 'PlainType', 'ParenthesizedStart', 'NegativeLiteral']
    }],
    ['parseInferType', {
      grammar: 'InferProduction', entries: [operand, infer], predicates: ['type_infer', 'type_inferNode']
    }],
    ['parseTypeParameterOfInferType', {
      grammar: 'InferSite', entries: [infer, head, bound],
      predicates: ['Name', 'InferStart', 'InferCommit', 'type_inferParam']
    }],
    ['parseNonArrayType', {
      grammar: 'BaseProduction', entries: [base], predicateModule: 'CompilerAtoms',
      predicates: ['Keyword', 'Word', 'Literal', 'Explicit', 'Function', 'Receiver', 'Key',
        'Mapped', 'Star', 'Question', 'Stop', 'Primitive', 'Assertion']
    }],
    ['parseLiteralTypeNode', atom('value', 'Literal', 'Explicit')],
    ['parseParenthesizedType', atom('parentheses', 'Explicit')],
    ['parseJSDocAllType', atom('star', 'Star')],
    ['parseJSDocUnknownOrNullableType', atom('question', 'Question', 'Stop')],
    ['parseJSDocNonNullableType', atom('bang', 'Explicit')],
    ['parseAssertsTypePredicate', {
      grammar: 'AssertionProduction', entries: [assertion], predicateModule: 'CompilerAtoms',
      predicates: ['Subject', 'Reserved', 'subjectNode', 'predicateNode', 'privateToken',
        'privateError', 'reservedError', 'nameError', 'receiver', 'assertsToken', 'isToken', 'identifier']
    }],
    ['parseThisTypeNode', {
      grammar: 'ReceiverSite', entries: [base, assertion], predicateModule: 'CompilerAtoms',
      predicates: ['subjectNode', 'receiver', 'assertsToken', 'Receiver', 'isToken']
    }],
    ['parseThisTypePredicate', {
      grammar: 'ReceiverSite', entries: [base], predicateModule: 'CompilerAtoms',
      predicates: ['subjectNode', 'receiver', 'Receiver', 'predicateNode']
    }],
    ['parseKeywordAndNoDot', {
      grammar: 'NamedSite', entries: [base], predicateModule: 'CompilerAtoms', predicates: ['Keyword', 'Primitive']
    }],
    ['parseTupleType', {
      grammar: 'TupleProduction', entries: [tuple], predicateModule: 'CompilerAtoms',
      predicates: ['tuple_open', 'tuple_close', 'tuple_root']
    }],
    ['parseTupleElementNameOrTupleElementType', {
      grammar: 'TupleMember', entries: [tupleMember], predicateModule: 'CompilerAtoms',
      predicates: ['tuple_dots', 'tuple_colon', 'tuple_question', 'tuple_diagnostic', 'tuple_named',
        'TupleLabel', 'identifier']
    }],
    ['parseTupleElementType', {
      grammar: 'TupleElement', entries: [tupleElement], predicateModule: 'CompilerAtoms',
      predicates: ['tuple_dots', 'tuple_rest', 'tuple_nullable', 'tuple_optional', 'TupleOptional']
    }],
    ['parseTemplateType', {
      grammar: 'TypeTemplateProduction', entries: [template], predicateModule: 'CompilerAtoms',
      predicates: ['template_head', 'template_middle', 'template_tail', 'template_brace', 'template_tagged',
        'template_expected', 'template_root', 'template_span', 'TemplateMore']
    }]
  ])
}

export function compilerGraph() {
  const functions = parserFunctions()
  const root = functions.get('parseSourceFileWorker')
  const file = root.getSourceFile()
  const options = { allowJs: true, noLib: true, noResolve: true }
  const host = ts.createCompilerHost(options)
  host.getSourceFile = name => name === file.fileName ? file : undefined
  const program = ts.createProgram([file.fileName], options, host)
  const checker = program.getTypeChecker()
  const pending = new Set([root])
  const graph = new Map()
  for (const fn of pending) {
    const sites = []
    function references(node) {
      if (ts.isIdentifier(node) && functions.has(node.text)) {
        const target = functions.get(node.text)
        const symbol = ts.isShorthandPropertyAssignment(node.parent)
          ? checker.getShorthandAssignmentValueSymbol(node.parent)
          : checker.getSymbolAtLocation(node)
        if (symbol?.valueDeclaration === target) {
          const direct = ts.isCallExpression(node.parent) && node.parent.expression === node
          sites.push({ target: node.text, direct, offset: node.getStart(file) - fn.getStart(file) })
          pending.add(target)
        }
      }
      ts.forEachChild(node, references)
    }
    for (const param of fn.parameters) references(param)
    references(fn.body)
    graph.set(fn.name.text, sites)
  }
  return graph
}

export function compilerRules(graph = compilerGraph()) {
  const rules = [...graph.keys()]
    .filter(name => /^(?:parse|tryParse|reparse|tryReparse)/.test(name)).sort()
  if (!rules.includes('parseStatement') || !rules.includes('reparseTopLevelAwait')) {
    throw Error('Missing source file parser references')
  }
  return rules
}

function operatorTokens(fn) {
  const [dispatch, fallback] = fn.body.statements
  if (fn.body.statements.length !== 2 || singleReturn([fallback]).getText() !== '-1') {
    throw Error('Unexpected binary precedence')
  }
  const tokens = []
  for (const [token, body] of tokenSwitch(dispatch, fn.parameters[0].name.text, false)) {
    if (Number(singleReturn(body).getText()) > 0) tokens.push(token)
  }
  return tokens
}

const bundled = new Map()

function bundleFunctions(names) {
  const key = names.join()
  if (bundled.has(key)) return bundled.get(key)
  const file = ts.createSourceFile('typescript.js',
    readFileSync(createRequire(import.meta.url).resolve('typescript'), 'utf8'), ts.ScriptTarget.Latest, true, ts.ScriptKind.JS)
  const found = new Map()
  file.forEachChild(function visit(node) {
    if (ts.isFunctionDeclaration(node) && names.includes(node.name?.text)) {
      if (found.has(node.name.text)) throw Error('Duplicate compiler function ' + node.name.text)
      found.set(node.name.text, node)
    }
    if (!ts.isFunctionDeclaration(node)) ts.forEachChild(node, visit)
  })
  if (found.size !== names.length) throw Error('Missing compiler function')
  bundled.set(key, found)
  return found
}

export function tokenPredicate(name) {
  return name[0].toUpperCase() + name.slice(1)
}

export function tokenDecisions(parser, names, globals = bundleFunctions(
  ['getBinaryOperatorPrecedence', 'isModifierKind', 'tokenIsIdentifierOrKeyword'])) {
  const word = testToken(singleReturn(globals.get('tokenIsIdentifierOrKeyword').body.statements), 'token',
    ts.SyntaxKind.GreaterThanEqualsToken)
  const [modifierDispatch, noModifier] = globals.get('isModifierKind').body.statements
  if (singleReturn([noModifier]).kind !== ts.SyntaxKind.FalseKeyword) throw Error('Unexpected modifier default')
  const modifiers = [...tokenSwitch(modifierDispatch, 'token', false)].map(([token, body]) => {
    if (singleReturn(body).kind !== ts.SyntaxKind.TrueKeyword) throw Error('Unexpected modifier result')
    return token
  })
  const operators = operatorTokens(globals.get('getBinaryOperatorPrecedence'))
  checkCompilerCode('parser token', parser.get('token').body.statements, 'return currentToken;')
  checkCompilerCode('parser advance', parser.get('nextTokenWithoutCheck').body.statements,
    'return currentToken = scanner2.scan();')
  declarationNames(parser)

  const equal = (i, n) => `k${i} ≡ ${n}`
  const any = (i, tokens) => ({ test: tokens.map(n => tokens.length > 1 ? `(${equal(i, n)})` : equal(i, n)).join(' ⊎ ') })
  const results = new Map()
  const last = (value) => Object.assign(() => value, { last: true })
  const show = f => f === true ? '⊤' : f === false ? '⊥' : '(' + f + ')'
  function choose(test, yes, no) {
    if (yes === true && no === false) return test
    if (yes === false && no === true) return `¬ (${test})`
    if (yes === no) return yes
    if (yes === true) return `(${test}) ⊎ ${show(no)}`
    if (no === false) return `(${test}) × ${show(yes)}`
    if (yes === false) return `¬ (${test}) × ${show(no)}`
    if (no === true) return `¬ (${test}) ⊎ ${show(yes)}`
    return `((${test}) × ${show(yes)}) ⊎ (¬ (${test}) × ${show(no)})`
  }

  function atom(node, i, env) {
    const text = node.getText()
    if (ts.isBinaryExpression(node)) {
      const op = node.operatorToken.kind
      const left = node.left.getText()
      const at = left === 'token()' ? i : env.get(left)
      if (at !== undefined && ts.isNumericLiteral(node.right)) {
        const n = Number(node.right.text)
        if (n > ts.SyntaxKind.LastToken) throw Error('Unexpected token comparison')
        if (op === ts.SyntaxKind.EqualsEqualsEqualsToken) return { test: equal(at, n) }
        if (op === ts.SyntaxKind.ExclamationEqualsEqualsToken) return { test: equal(at, n), negated: true }
        if (op === ts.SyntaxKind.GreaterThanToken) return { test: `${n} < k${at}` }
      }
      if (text === 'getBinaryOperatorPrecedence(token()) > 0') return any(i, operators)
    }
    if (text === 'tokenIsIdentifierOrKeyword(token())') return { test: `${word} ≤ k${i}` }
    if (text === 'isModifierKind(token())') return any(i, modifiers)
    if (text === 'isIdentifier2()') return { test: `Name gen async k${i}` }
    if (text === 'inDisallowInContext()') return { test: 'no_in ≡ true' }
    if (text === 'scanner2.hasPrecedingLineBreak()') return { test: `l${i} ≡ true` }
    if (text === 'canParseSemicolon()') return { test: `ExplicitSemicolon k${i} ⊎ CanInsert k${i} l${i}` }
  }

  function still(node, seen = []) {
    if (ts.isCallExpression(node)) {
      const name = node.expression.getText()
      if (name === 'nextToken') return false
      if (name === 'lookAhead') return true
      if (parser.has(name) && name !== 'token' && !seen.includes(name) &&
          !still(parser.get(name).body, [...seen, name])) return false
    }
    return !ts.forEachChild(node, child => !still(child, seen))
  }

  function result(name, active = []) {
    if (results.has(name)) return results.get(name)
    const fn = parser.get(name)
    if (!fn || active.includes(name) || fn.parameters.length > 1) throw Error('Unsupported token test ' + name)
    const env = new Map(fn.parameters.map(param => [param.name.getText(), 0]))
    const formula = run([...fn.body.statements], 0, env, last(true), last(false), [...active, name])
    if (typeof formula !== 'string') throw Error('Constant token test ' + name)
    const used = p => [...new Set(formula.match(p) ?? [])].sort()
    const value = { formula, bools: ['gen', 'async', 'no_in'].filter(x => new RegExp('\\b' + x + '\\b').test(formula)),
      kinds: used(/\bk\d\b/g), lines: used(/\bl\d\b/g), parameter: fn.parameters.length === 1 }
    results.set(name, value)
    return value
  }

  function call(name, i, env, yes, no, active, look = false, bound = false) {
    const fn = parser.get(name)
    if (!fn) throw Error('Unsupported token test ' + name)
    if (look || still(fn.body) || yes.last && no.last) {
      const value = result(name, active)
      if (value.parameter !== bound) throw Error('Unexpected token test arguments ' + name)
      const shift = x => x[0] + (Number(x.slice(1)) + i)
      return choose([tokenPredicate(name), ...value.bools, ...value.kinds.map(shift), ...value.lines.map(shift)].join(' '),
        yes(i), no(i))
    }
    if (active.includes(name) || fn.parameters.length) throw Error('Unsupported token test ' + name)
    return run([...fn.body.statements], i, new Map(), yes, no, [...active, name])
  }

  function decide(node, i, env, yes, no, active) {
    if (ts.isParenthesizedExpression(node)) return decide(node.expression, i, env, yes, no, active)
    if (node.kind === ts.SyntaxKind.TrueKeyword) return yes(i)
    if (node.kind === ts.SyntaxKind.FalseKeyword) return no(i)
    const known = atom(node, i, env)
    if (known) return choose(known.test, (known.negated ? no : yes)(i), (known.negated ? yes : no)(i))
    if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.ExclamationToken) {
      return decide(node.operand, i, env, no, yes, active)
    }
    if (ts.isBinaryExpression(node)) {
      const op = node.operatorToken.kind
      if (op === ts.SyntaxKind.AmpersandAmpersandToken) {
        return decide(node.left, i, env, j => decide(node.right, j, env, yes, no, active), no, active)
      }
      if (op === ts.SyntaxKind.BarBarToken) {
        return decide(node.left, i, env, yes, j => decide(node.right, j, env, yes, no, active), active)
      }
      if (node.left.getText() === 'nextToken()' && op === ts.SyntaxKind.EqualsEqualsEqualsToken &&
          ts.isNumericLiteral(node.right)) {
        return choose(equal(i + 1, Number(node.right.text)), yes(i + 1), no(i + 1))
      }
    }
    if (ts.isCallExpression(node) && ts.isIdentifier(node.expression)) {
      const name = node.expression.text
      const [arg, ...extra] = node.arguments
      if (name === 'lookAhead' && arg && ts.isIdentifier(arg) && !extra.length) {
        return call(arg.text, i, env, yes, no, active, true)
      }
      if (name === 'tokenIsIdentifierOrKeyword' && arg?.getText() === 'nextToken()' && !extra.length) {
        return choose(`${word} ≤ k${i + 1}`, yes(i + 1), no(i + 1))
      }
      if (!arg) return call(name, i, env, yes, no, active)
      if (arg.getText() === 'token()' && !extra.length) return call(name, i, env, yes, no, active, false, true)
    }
    throw Error('Unsupported token test ' + node.getText())
  }

  function run([stmt, ...rest], i, env, yes, no, active) {
    if (!stmt) throw Error('Token test without a result')
    const text = stmt.getText()
    if (ts.isReturnStatement(stmt)) return decide(stmt.expression, i, env, yes, no, active)
    if (ts.isBlock(stmt)) return run([...stmt.statements, ...rest], i, env, yes, no, active)
    if (text === 'nextToken();') return run(rest, i + 1, env, yes, no, active)
    if (text.startsWith('Debug.assert(')) return run(rest, i, env, yes, no, active)
    if (ts.isVariableStatement(stmt)) {
      const [decl, ...extra] = stmt.declarationList.declarations
      if (extra.length || decl.initializer?.getText() !== 'nextToken()') throw Error('Unsupported token binding')
      return run(rest, i + 1, new Map([...env, [decl.name.text, i + 1]]), yes, no, active)
    }
    if (ts.isIfStatement(stmt)) {
      const other = stmt.elseStatement ? [stmt.elseStatement] : []
      return decide(stmt.expression, i, env,
        j => run([stmt.thenStatement, ...rest], j, env, yes, no, active),
        j => run([...other, ...rest], j, env, yes, no, active), active)
    }
    if (ts.isSwitchStatement(stmt)) {
      const dispatch = stmt.expression.getText()
      if (dispatch !== 'token()' && dispatch !== 'nextToken()') throw Error('Unsupported token switch')
      const at = dispatch === 'token()' ? i : i + 1
      const groups = []
      let pending = []
      for (const clause of stmt.caseBlock.clauses) {
        if (ts.isDefaultClause(clause)) {
          if (pending.length || clause !== stmt.caseBlock.clauses.at(-1)) throw Error('Unexpected token default')
          groups.push([null, clause.statements])
          continue
        }
        if (!ts.isNumericLiteral(clause.expression)) throw Error('Expected token label')
        pending.push(Number(clause.expression.text))
        if (!clause.statements.length) continue
        groups.push([pending, clause.statements])
        pending = []
      }
      if (pending.length) throw Error('Unfinished token switch')
      const arms = groups.map(([tokens, body]) => {
        const last = body.at(-1)
        if (!ts.isReturnStatement(last)) throw Error('Token switch falls through')
        return [tokens, body]
      })
      const next = ([arm, ...more]) => {
        if (!arm) return run(rest, at, env, yes, no, active)
        const body = run([...arm[1]], at, env, yes, no, active)
        return arm[0] ? choose(any(at, arm[0]).test, body, next(more)) : body
      }
      return next(arms)
    }
    throw Error('Unsupported token statement ' + text)
  }

  for (const name of names) result(name)
  return results
}

export function nodePositions(parser) {
  checkCompilerCode('node position', parser.get('getNodePos').body.statements, 'return scanner2.getTokenFullStart();')
  checkCompilerCode('finished node', parser.get('finishNode').body.statements, `
    setTextRangePosEnd(node, pos, end ?? scanner2.getTokenFullStart());
    if (contextFlags) { node.flags |= contextFlags; }
    if (parseErrorBeforeNextFinishedNode) {
      parseErrorBeforeNextFinishedNode = false;
      node.flags |= ${ts.NodeFlags.ThisNodeHasError};
    }
    return node;`)
}

export function contextReaders(parser) {
  checkCompilerCode('context test', parser.get('inContext').body.statements, 'return (contextFlags & flags) !== 0;')
  for (const [name, flag] of [['inYieldContext', 'YieldContext'], ['inAwaitContext', 'AwaitContext'],
    ['inDisallowInContext', 'DisallowInContext']]) {
    checkCompilerCode(name, parser.get(name).body.statements, `return inContext(${ts.NodeFlags[flag]});`)
  }
}
