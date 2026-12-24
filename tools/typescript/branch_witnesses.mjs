import assert from 'node:assert/strict'
import { ts } from './oracle.mjs'

function fields(node) {
  return Object.fromEntries(node.fields)
}

function token(source, kind, spelling, goal = 'normal') {
  const rows = source.trace.filter(([, row]) => row.split('\t')[0] === kind)
  const start = source.text.indexOf(spelling)
  assert.deepEqual(rows.map(([g, row]) => [g, ...row.split('\t').slice(1, 3).map(Number)]),
    start < 0 ? [] : [[goal, start, start + spelling.length]])
}

export function branchWitnesses() {
  const rows = []
  for (const enabled of [false, true]) {
    function pair(key, text, marks, inspect, modes = ['ts', 'tsx']) {
      for (const ext of modes) rows.push({
        path: 'branch/' + key + '__' + (enabled ? 2 : 1) + '.' + ext, text, marks,
        inspect(file, source) {
          assert.equal(file.statements.length, 1)
          inspect(file.statements[0], fields(source.tree).statements.values[0], source)
        },
      })
    }

    const cls = 'const C = ' + (enabled ? '@d ' : '') + 'class {};'
    const classMarks = [['class_expression.class', 9, cls.length - 1]]
    if (enabled) classMarks.push(['decorator_list.decorators', 9, 12], ['decorator.at', 9, 12])
    pair('class_expression', cls, classMarks, (stmt, root, source) => {
      const value = stmt.declarationList.declarations[0].initializer
      assert.ok(ts.isClassExpression(value))
      assert.deepEqual(value.modifiers?.map(m => m.kind), enabled ? [ts.SyntaxKind.Decorator] : undefined)
      const decl = fields(fields(root).declarationList).declarations.values[0]
      assert.deepEqual(fields(fields(decl).initializer).modifiers?.values.map(m => m.kind),
        enabled ? ['Decorator'] : undefined)
      assert.equal(source.marks.some(([id]) => id === 'decorator.at'), enabled)
      token(source, 'at', '@')
    })

    const exp = 'export ' + (enabled ? 'type ' : '') + '* as ns from "m";'
    pair('export_declaration', exp, [['export_declaration.namespace', 0, exp.length],
      ['namespace_export.star', exp.indexOf(' *'), exp.indexOf(' from')]], (stmt, root, source) => {
      assert.ok(ts.isExportDeclaration(stmt) && ts.isNamespaceExport(stmt.exportClause))
      assert.equal(stmt.isTypeOnly, enabled)
      assert.equal(fields(root).isTypeOnly, enabled)
      token(source, 'kwType', 'type')
    })

    const loop = 'async function f(){for ' + (enabled ? 'await ' : '') + '(x of xs);}'
    pair('for_statement', loop, [['for_statement.head', loop.indexOf('for'), loop.indexOf(' of')],
      ['for_statement.of', loop.indexOf(' of'), loop.length - 1]], (stmt, root, source) => {
      const body = stmt.body.statements[0]
      assert.ok(ts.isForOfStatement(body))
      assert.equal(body.awaitModifier?.kind, enabled ? ts.SyntaxKind.AwaitKeyword : undefined)
      const projected = fields(fields(root).body).statements.values[0]
      assert.equal(fields(projected).awaitModifier?.kind, enabled ? 'AwaitKeyword' : undefined)
      token(source, 'kwAwait', 'await')
    })

    const jsx = '<A p=' + (enabled ? ' ' : '') + '"\\n"/>'
    pair('jsx_attribute_value', jsx, [['jsx_attribute_value.string', 5, jsx.length - 2]], (stmt, root, source) => {
      const attr = stmt.expression.attributes.properties[0].initializer
      assert.ok(ts.isStringLiteral(attr))
      assert.equal(attr.text, enabled ? '\n' : '\\n')
      const projected = fields(fields(root).expression).attributes
      const init = fields(fields(projected).properties.values[0]).initializer
      assert.deepEqual(fields(init).text, ['"\\n"', enabled ? [10] : [92, 110]])
      token(source, 'stringLiteral', '"\\n"', 'jsxAttribute')
    }, ['tsx'])
  }
  return rows
}
