import assert from 'node:assert/strict'
import { ts } from './oracle.mjs'

const k = ts.SyntaxKind

export function controlMarks(file, n, {
  range, terminator, block, statement, statements, expression, variableList, binding,
}) {
  const { text } = file
  const children = n.getChildren(file)
  function mark(id, node = n) {
    range(id, node.pos, node.end)
  }
  function enter(label, rule) {
    mark('statement.' + label)
    if (rule) mark(rule)
  }
  if (ts.isIfStatement(n)) {
    enter('if')
    range('if_statement.then', n.pos, n.thenStatement.end)
    expression(n.expression)
    statement(n.thenStatement)
    if (n.elseStatement) {
      const token = children.at(-2)
      assert.deepEqual([token.kind, token.pos, token.end],
        [k.ElseKeyword, n.thenStatement.end, n.elseStatement.pos], text)
      range('if_statement.else', token.pos, n.end)
      statement(n.elseStatement)
    }
    return
  }
  if (ts.isLabeledStatement(n)) {
    enter('label', 'labelled_statement.label')
    mark('label_identifier.name', n.label)
    return statement(n.statement)
  }
  if (ts.isWithStatement(n)) {
    enter('with', 'with_statement.body')
    expression(n.expression)
    assert.ok(n.statement.flags & ts.NodeFlags.InWithStatement, text)
    return statement(n.statement)
  }
  if (ts.isBreakStatement(n) || ts.isContinueStatement(n)) {
    const jump = ts.isBreakStatement(n) ? 'break' : 'continue'
    enter(jump, jump + '_statement.jump')
    if (n.label) mark('label_identifier.name', n.label)
    return terminator(children.at(-1), (n.label ?? children[0]).end, n.end)
  }
  if (ts.isReturnStatement(n) || ts.isThrowStatement(n) || ts.isDebuggerStatement(n)) {
    const missing = ts.isThrowStatement(n) && n.expression.pos === n.expression.end
    if (ts.isThrowStatement(n)) enter('throw', missing ? 'throw_statement.line_break' : 'throw_statement.expression')
    else if (ts.isReturnStatement(n)) enter('return', 'return_statement.return')
    else enter('debugger', 'debugger_statement.debugger')
    if (n.expression && !missing) expression(n.expression)
    return terminator(children.at(-1), (n.expression ?? children[0]).end, n.end)
  }
  if (ts.isSwitchStatement(n)) {
    enter('switch', 'switch_statement.switch')
    expression(n.expression)
    mark('case_block.braces', n.caseBlock)
    for (const clause of n.caseBlock.clauses) {
      const test = ts.isCaseClause(clause)
      mark(test ? 'case_clause.case' : 'default_clause.default', clause)
      if (test) expression(clause.expression)
      statements(clause.statements)
    }
    return
  }
  if (ts.isTryStatement(n)) {
    enter('try', 'try_statement.try')
    block(n.tryBlock)
    const handler = n.catchClause
    if (handler) {
      mark(handler.variableDeclaration ? 'catch_clause.binding' : 'catch_clause.bare', handler)
      if (handler.variableDeclaration) binding(handler.variableDeclaration)
      block(handler.block)
    }
    if (n.finallyBlock) {
      const token = children.at(-2)
      assert.deepEqual([token.kind, token.pos, token.end],
        [k.FinallyKeyword, (handler ?? n.tryBlock).end, n.finallyBlock.pos], text)
      range('finally_clause.finally', token.pos, n.end)
      block(n.finallyBlock)
    }
    return
  }
  if (ts.isWhileStatement(n)) {
    enter('iteration', 'iteration_statement.while')
    mark('while_statement.loop')
    expression(n.expression)
    return statement(n.statement)
  }
  if (ts.isDoStatement(n)) {
    enter('iteration', 'iteration_statement.do')
    mark('do_statement.loop')
    statement(n.statement)
    expression(n.expression)
    const close = children.find(child => child.kind === k.CloseParenToken)
    const next = ts.skipTrivia(text, close.end)
    if (close.end === n.end && next < text.length && text[next] !== '}' &&
        !/[\r\n\u2028\u2029]/u.test(text.slice(close.end, next))) {
      return range('do_while_terminator.same_line', close.end, n.end)
    }
    range('do_while_terminator.ordinary', close.end, n.end)
    return terminator(children.at(-1), close.end, n.end)
  }
  assert.ok(ts.isForStatement(n) || ts.isForInStatement(n) || ts.isForOfStatement(n), text)
  enter('iteration', 'iteration_statement.for')
  const open = children.find(child => child.kind === k.OpenParenToken)
  const init = n.initializer
  const boundary = (init ?? open).end
  range('for_statement.head', n.pos, boundary)
  if (init) {
    assert.equal(init.pos, open.end, text)
    if (ts.isVariableDeclarationList(init)) {
      mark('for_init.binding', init)
      mark('for_binding.declaration', init)
      variableList(init)
    } else {
      mark('for_init.expression', init)
      expression(init)
    }
  }
  if (ts.isForStatement(n)) {
    range('for_statement.classic', boundary, n.end)
    const [first, second] = children.filter(child => child.kind === k.SemicolonToken)
    assert.deepEqual([first.pos, second.pos], [boundary, (n.condition ?? first).end], text)
    mark('for_separator.explicit', first)
    if (n.condition) expression(n.condition)
    mark('for_separator.explicit', second)
    if (n.incrementor) expression(n.incrementor)
  } else {
    const of = ts.isForOfStatement(n)
    const token = children[children.indexOf(init) + 1]
    assert.deepEqual([token.kind, token.pos, token.end], [of ? k.OfKeyword : k.InKeyword, boundary, n.expression.pos], text)
    range(of ? 'for_statement.of' : 'for_statement.in', boundary, n.end)
    expression(n.expression, of)
  }
  statement(n.statement)
}
