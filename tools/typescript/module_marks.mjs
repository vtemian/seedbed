import assert from 'node:assert/strict'
import { ts } from './oracle.mjs'

const k = ts.SyntaxKind

export function moduleMarks(file, n, keyword, range, terminator, identifierOrKeyword, expression, attributes) {
  const { text } = file
  const children = n.getChildren(file)
  const importing = ts.isImportDeclaration(n) || ts.isImportEqualsDeclaration(n)
  assert.equal(keyword.kind, importing ? k.ImportKeyword : k.ExportKeyword, text)
  assert.equal(keyword.pos, n.modifiers?.end ?? n.pos, text)

  function mark(id, node) {
    range(id, node.pos, node.end)
  }
  function finish(last) {
    terminator(children.at(-1), last.end, n.end)
  }
  function identifier(name) {
    assert.ok(ts.isIdentifier(name), text)
    mark('identifier_reference.name', name)
  }
  function moduleName(name) {
    if (ts.isStringLiteral(name)) return mark('module_export_name.string', name)
    mark('module_export_name.name', name)
    identifierOrKeyword(name)
  }
  function bindings(node) {
    const star = ts.isNamespaceImport(node) || ts.isNamespaceExport(node)
    const kind = star ? 'namespace' : 'named'
    mark((importing ? 'named_bindings.' : 'export_clause.') + kind, node)
    if (star) {
      mark(importing ? 'namespace_import.star' : 'namespace_export.star', node)
      return importing ? identifier(node.name) : moduleName(node.name)
    }
    mark(importing ? 'named_imports.braces' : 'named_exports.braces', node)
    for (const spec of node.elements) {
      const label = spec.isTypeOnly ? spec.propertyName ? 'type_alias' : 'type'
        : spec.propertyName ? 'alias' : 'value'
      mark((importing ? 'import_specifier.' : 'export_specifier.') + label, spec)
      if (spec.propertyName) moduleName(spec.propertyName)
      moduleName(spec.name)
    }
  }
  function commaExpression(node) {
    if (ts.isBinaryExpression(node) && node.operatorToken.kind === k.CommaToken) {
      commaExpression(node.left)
      range('expression.comma', node.operatorToken.pos, node.end)
      return expression(node.right)
    }
    mark('expression.assignment', node)
    expression(node)
  }
  function source(node) {
    if (ts.isStringLiteral(node)) return mark('module_specifier.string', node)
    mark('module_specifier.expression', node)
    commaExpression(node)
  }
  function reference(node) {
    if (ts.isExternalModuleReference(node)) {
      mark('module_reference.external', node)
      mark('external_module_reference.require', node)
      return source(node.expression)
    }
    if (ts.isQualifiedName(node)) {
      reference(node.left)
      range('module_reference.dot', node.left.end, node.end)
      return identifier(node.right)
    }
    mark('module_reference.name', node)
    identifier(node)
  }
  if (ts.isImportEqualsDeclaration(n)) {
    range(n.isTypeOnly ? 'import_equals_declaration.type' : 'import_equals_declaration.ordinary', keyword.pos, n.end)
    identifier(n.name)
    reference(n.moduleReference)
    const dot = children.at(-1)
    if (dot.kind === k.DotToken) {
      assert.equal(dot.pos, n.moduleReference.end, text)
      assert.equal(text[ts.skipTrivia(text, dot.end)], '<', text)
      range('module_reference.type_dot', dot.pos, dot.end)
      return finish(dot)
    }
    return finish(n.moduleReference)
  }
  if (ts.isNamespaceExportDeclaration(n)) {
    range('namespace_export_declaration.namespace', keyword.pos, n.end)
    identifier(n.name)
    return finish(n.name)
  }
  if (ts.isExportAssignment(n)) {
    range(n.isExportEquals ? 'export_assignment.equals' : 'export_default.expression', keyword.pos, n.end)
    assert.ok(n.expression.flags & ts.NodeFlags.AwaitContext, text)
    expression(n.expression)
    return finish(n.expression)
  }
  if (importing) {
    const clause = n.importClause
    const deferred = !clause && keyword.end !== n.moduleSpecifier.pos
    const label = clause ? 'clause' : deferred ? 'deferred_side_effect' : 'side_effect'
    range('import_declaration.' + label, keyword.pos, n.end)
    if (deferred) {
      const phase = children[children.indexOf(keyword) + 1]
      assert.deepEqual([phase.kind, phase.pos, phase.end], [k.DeferKeyword, keyword.end, n.moduleSpecifier.pos], text)
    }
    if (clause) {
      assert.equal(clause.pos, keyword.end, text)
      const phase = clause.phaseModifier === undefined ? 'ordinary' : ts.tokenToString(clause.phaseModifier)
      mark('import_clause.' + phase, clause)
      if (clause.name) identifier(clause.name)
      if (clause.namedBindings) bindings(clause.namedBindings)
    }
  } else {
    assert.ok(ts.isExportDeclaration(n), text)
    const clause = n.exportClause
    const label = !clause ? 'star' : ts.isNamespaceExport(clause) ? 'namespace' : 'named'
    range('export_declaration.' + label, keyword.pos, n.end)
    for (const child of [clause, n.moduleSpecifier, n.attributes]) {
      if (child) assert.ok(child.flags & ts.NodeFlags.AwaitContext, text)
    }
    if (clause) bindings(clause)
  }
  if (n.moduleSpecifier) source(n.moduleSpecifier)
  if (n.attributes) {
    const attrs = n.attributes
    assert.equal(attrs.pos, n.moduleSpecifier.end, text)
    mark(attrs.token === k.WithKeyword ? 'module_attributes.with' : 'module_attributes.assert', attrs)
    if (attrs.token === k.AssertKeyword) mark('assert_clause.assert', attrs)
    attributes(attrs)
  }
  finish(n.attributes ?? n.moduleSpecifier ?? n.exportClause)
}
