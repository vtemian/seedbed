import assert from 'node:assert/strict'
import { projectKind } from './kinds.mjs'
import { ts } from './oracle.mjs'
import { identifierToken, tokenName } from './scanner.mjs'
import { sourceView } from './source.mjs'
import { identifierValue, literalChecker, syntaxKeys } from './tree.mjs'

const literalKinds = new Map([
  ['number', 'NumericLiteral'], ['bigint', 'BigIntLiteral'], ['string', 'StringLiteral'],
])

const flagBits = Object.entries({
  ambient: ts.NodeFlags.Ambient,
  optionalChain: ts.NodeFlags.OptionalChain,
  disallowIn: ts.NodeFlags.DisallowInContext,
  yieldContext: ts.NodeFlags.YieldContext,
  decorator: ts.NodeFlags.DecoratorContext,
  awaitContext: ts.NodeFlags.AwaitContext,
  disallowConditionalTypes: ts.NodeFlags.DisallowConditionalTypesContext,
  inWithStatement: ts.NodeFlags.InWithStatement,
  possiblyContainsDynamicImport: ts.NodeFlags.PossiblyContainsDynamicImport,
  possiblyContainsImportMeta: ts.NodeFlags.PossiblyContainsImportMeta,
})

export function projectFlags(node, view) {
  const flags = {}
  let expected = 0
  for (const [name, bit] of flagBits) {
    flags[name] = Boolean(node.flags & bit)
    if (flags[name]) expected |= bit
  }
  if (!ts.isSourceFile(node)) {
    assert.ok(!flags.possiblyContainsDynamicImport && !flags.possiblyContainsImportMeta)
  }
  if (ts.isIdentifier(node) && view.raw(node).includes('\\u{')) {
    expected |= ts.NodeFlags.IdentifierHasExtendedUnicodeEscape
  }
  assert.equal(node.flags, expected, `${projectKind(node.kind)} flags`)
  return flags
}

export function projectFull(file, schema, root = file) {
  assert.equal(file.kind, ts.SyntaxKind.SourceFile)
  assert.equal(file.parseDiagnostics.length, 0, 'Cannot project a recovered tree')
  const view = sourceView(file)
  const checkLiteral = literalChecker(file)

  function visit(node) {
    const kind = projectKind(node.kind)
    const entry = schema.get(kind)
    assert.ok(entry, `Unsupported syntax kind ${kind}`)
    const [keys, layout] = entry
    assert.deepEqual(syntaxKeys(file, node), keys, `${kind} fields`)
    const children = []
    ts.forEachChild(node, child => { children.push(child) })
    let index = 0

    function child(value) {
      assert.ok(value && value.parent === node, `Invalid child of ${kind}`)
      assert.equal(value, children[index++], `${kind} child order`)
      return visit(value)
    }

    function field(name, role) {
      const value = node[name]
      if (value === undefined && (role === 'optional' || role === 'optionalMany')) return null
      if (role === 'child' || role === 'optional') return child(value)
      if (role === 'many' || role === 'optionalMany') {
        assert.ok(Array.isArray(value) && value.pos <= value.end, `${kind}.${name} list`)
        assert.deepEqual(Object.keys(value), [
          ...Array.from(value.keys(), String), 'pos', 'end', 'hasTrailingComma', 'transformFlags',
        ])
        assert.equal(typeof value.hasTrailingComma, 'boolean')
        assert.ok(Number.isInteger(value.transformFlags), `${kind}.${name} transform flags`)
        const span = [view.offset(value.pos), view.offset(value.end)]
        return { span, values: Array.from(value, child), trailingComma: value.hasTrailingComma }
      }
      if (role === 'flag') {
        assert.equal(typeof value, 'boolean', `${kind}.${name} flag`)
        return value
      }
      if (role === 'token') return tokenName(value)
      if (role === 'absent') {
        assert.equal(value, undefined, `${kind}.${name} must be absent`)
        return null
      }
      if (role === 'numericFlags') {
        assert.ok(ts.isNumericLiteral(node) && name === 'numericLiteralFlags' && Number.isInteger(value))
        return value
      }
      const raw = view.raw(node)
      if (role === 'identifier') {
        assert.equal(name, 'escapedText')
        identifierToken(node, raw)
        const decoded = identifierValue(raw)
        assert.equal(node.text, decoded, 'Identifier value')
        assert.equal(value, ts.escapeLeadingUnderscores(decoded), 'Identifier escapedText')
        return [raw, decoded]
      }
      if (literalKinds.has(role)) {
        assert.equal(kind, literalKinds.get(role))
        assert.equal(name, 'text')
        checkLiteral(node, kind, raw)
        if (role !== 'string') return raw
        const units = Array.from({ length: value.length }, (_, i) => value.charCodeAt(i))
        return [raw, units]
      }
      assert.equal(role, 'spelling', `${kind}.${name} role`)
      assert.equal(name, 'text')
      assert.equal(node.text, raw, `${kind} spelling`)
      return raw
    }

    const fields = layout.map(([name, role]) => [name, field(name, role)])
    assert.equal(index, children.length, `${kind} child count`)
    return { kind, span: view.span(node), flags: projectFlags(node, view), fields }
  }

  return visit(root)
}
