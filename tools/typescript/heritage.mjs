import assert from 'node:assert/strict'
import { ts } from './oracle.mjs'

const k = ts.SyntaxKind

export function heritageInstantiation(file, base) {
  if (!base.typeArguments || !ts.isExpressionWithTypeArguments(base) || !ts.isHeritageClause(base.parent)) return false
  const scanner = ts.createScanner(file.languageVersion, true, file.languageVariant, file.text)
  scanner.setTextPos(base.end)
  const next = scanner.scan()
  return scanner.hasPrecedingLineBreak() || next === k.CommaToken || next === k.ExtendsKeyword
}

export function heritageMarks(file, clause, range, visit, lhs, typeFollow) {
  assert.ok(clause.token === k.ExtendsKeyword || clause.token === k.ImplementsKeyword, file.text)
  assert.equal(clause.types.end, clause.end, file.text)
  range('heritage_clause.' + ts.tokenToString(clause.token), clause.pos, clause.end)
  for (const base of clause.types) {
    assert.ok(ts.isExpressionWithTypeArguments(base), file.text)
    range('heritage_element.base', base.pos, base.end)
    lhs(base.expression)
    if (!base.typeArguments) {
      assert.equal(base.expression.end, base.end, file.text)
      continue
    }
    const expression = heritageInstantiation(file, base)
    const start = base.expression.end
    if (expression) range('left_hand_side.instantiation', start, base.end)
    range(expression ? 'type_arguments_in_expression.list' : 'type_arguments.list', start, base.end)
    for (const arg of base.typeArguments) {
      range('type_argument.type', arg.pos, arg.end)
      visit(arg)
    }
    if (expression) {
      const close = base.getLastToken(file)
      assert.equal(close.kind, k.GreaterThanToken, file.text)
      const follow = typeFollow(file, close, base.flags & ts.NodeFlags.DisallowInContext)
      range('type_arguments_in_expression.' + follow, base.end, base.end)
    }
  }
}
