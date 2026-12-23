import { readFileSync } from 'node:fs'
import { createRequire } from 'node:module'
import ts from 'typescript'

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

export function statementCases(fn) {
  const [dispatch, fallback] = fn.body.statements
  if (!ts.isSwitchStatement(dispatch) || dispatch.expression.getText() !== 'token()' ||
      !ts.isReturnStatement(fallback) || fallback.expression.getText() !== 'parseExpressionOrLabeledStatement()') {
    throw Error('Unexpected statement dispatch')
  }
  const cases = new Map()
  const pending = []
  for (const clause of dispatch.caseBlock.clauses) {
    if (!ts.isCaseClause(clause) || !ts.isNumericLiteral(clause.expression)) throw Error('Expected token number')
    pending.push(Number(clause.expression.text))
    if (!clause.statements.length) continue
    const [action] = clause.statements
    const guarded = ts.isIfStatement(action)
    const result = guarded ? action.thenStatement.statements[0] : action
    if (!ts.isReturnStatement(result) || !ts.isCallExpression(result.expression)) throw Error('Expected parser call')
    const roots = guarded ? [] : directKinds(result.expression)
    for (const token of pending) {
      if (cases.has(token) || token > ts.SyntaxKind.LastToken) throw Error(`Unexpected token ${token}`)
      const recovery = token === ts.SyntaxKind.CatchKeyword || token === ts.SyntaxKind.FinallyKeyword
      cases.set(token, recovery ? [] : roots)
    }
    pending.length = 0
  }
  if (pending.length || cases.size !== 41) throw Error('Incomplete statement switch')
  return cases
}

export function compilerRules() {
  const functions = parserFunctions()
  const root = functions.get('parseSourceFileWorker')
  const file = root.getSourceFile()
  const options = { allowJs: true, noLib: true, noResolve: true }
  const host = ts.createCompilerHost(options)
  host.getSourceFile = name => name === file.fileName ? file : undefined
  const program = ts.createProgram([file.fileName], options, host)
  const checker = program.getTypeChecker()
  const pending = new Set([root])
  function references(node) {
    if (ts.isIdentifier(node) && functions.has(node.text)) {
      const target = functions.get(node.text)
      const symbol = ts.isShorthandPropertyAssignment(node.parent)
        ? checker.getShorthandAssignmentValueSymbol(node.parent)
        : checker.getSymbolAtLocation(node)
      if (symbol?.valueDeclaration === target) pending.add(target)
    }
    ts.forEachChild(node, references)
  }
  for (const fn of pending) references(fn)
  const rules = [...pending].map(fn => fn.name.text)
    .filter(name => /^(?:parse|tryParse|reparse|tryReparse)/.test(name)).sort()
  if (!rules.includes('parseStatement') || !rules.includes('reparseTopLevelAwait')) {
    throw Error('Missing source file parser references')
  }
  return rules
}
