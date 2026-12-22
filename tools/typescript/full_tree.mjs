import assert from 'node:assert/strict'
import { projectKind } from './kinds.mjs'
import { ts } from './oracle.mjs'
import { identifierToken, tokenName } from './scanner.mjs'
import { sourceView } from './source.mjs'
import { scanTemplate } from './template.mjs'
import { identifierValue, literalChecker, syntaxKeys } from './tree.mjs'

const literalKinds = new Map([
  ['number', 'NumericLiteral'], ['bigint', 'BigIntLiteral'], ['string', 'StringLiteral'],
])

function utf16Units(value) {
  return Array.from({ length: value.length }, (_, i) => value.charCodeAt(i))
}

function checkJsxLiteral(file, node, raw) {
  const s = ts.createScanner(file.languageVersion, true, file.languageVariant, file.text)
  s.setScriptKind(file.scriptKind)
  s.setOnError(({ code }) => assert.fail(`Unexpected JSX diagnostic TS${code}`))
  s.setTextPos(node.pos)
  if (ts.isStringLiteral(node)) {
    assert.equal(s.scanJsxAttributeValue(), node.kind)
    assert.equal(s.getTokenStart(), node.getStart(file, false))
    assert.equal(node.hasExtendedUnicodeEscape, Boolean(s.getTokenFlags() & ts.TokenFlags.ExtendedUnicodeEscape))
  } else {
    const kind = node.containsOnlyTriviaWhiteSpaces ? ts.SyntaxKind.JsxTextAllWhiteSpaces : ts.SyntaxKind.JsxText
    assert.equal(s.scanJsxToken(), kind)
    assert.equal(s.getTokenStart(), node.pos)
  }
  assert.equal(s.getTokenEnd(), node.end)
  assert.equal(s.getTokenText(), raw)
  assert.equal(s.getTokenValue(), node.text)
}

function checkTemplate(file, view, node) {
  const k = ts.SyntaxKind
  const f = ts.TokenFlags
  const continuation = node.kind === k.TemplateMiddle || node.kind === k.TemplateTail
  const template = continuation ? node.parent.parent : node.kind === k.TemplateHead ? node.parent : node
  const tagged = ts.isTaggedTemplateExpression(template.parent) && template.parent.template === template
  const literalType = node.kind === k.NoSubstitutionTemplateLiteral && ts.isLiteralTypeNode(node.parent)
  const token = scanTemplate(file, view.offset(node.pos), tagged || literalType)
  assert.deepEqual(token.errors, [])
  assert.equal(token.kind, node.kind)
  assert.deepEqual([token.start, token.stop], view.span(node))
  const last = node.kind === k.NoSubstitutionTemplateLiteral || node.kind === k.TemplateTail
  assert.equal(node.rawText, token.raw.slice(1, last ? -1 : -2))
  assert.equal(node.text, token.value)
  assert.equal(node.templateFlags, token.flags & f.TemplateLiteralLikeFlags)
  const extended = Boolean(token.flags & f.ExtendedUnicodeEscape)
  assert.equal(Object.hasOwn(node, 'hasExtendedUnicodeEscape'), extended)
  assert.equal(node.hasExtendedUnicodeEscape, extended ? true : undefined)
}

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
  namespaceKeyword: ts.NodeFlags.Namespace,
  nestedNamespace: ts.NodeFlags.NestedNamespace,
  globalAugmentation: ts.NodeFlags.GlobalAugmentation,
})

const declarationKinds = new Map([
  [ts.NodeFlags.None, 'var'], [ts.NodeFlags.Let, 'let'], [ts.NodeFlags.Const, 'const'],
  [ts.NodeFlags.Using, 'using'], [ts.NodeFlags.AwaitUsing, 'awaitUsing'],
])

export function projectFlags(node, view) {
  const flags = { declarationKind: null, missingDeclarations: false }
  let expected = 0
  for (const [name, bit] of flagBits) {
    flags[name] = Boolean(node.flags & bit)
    if (flags[name]) expected |= bit
  }
  if (!ts.isSourceFile(node)) {
    assert.ok(!flags.possiblyContainsDynamicImport && !flags.possiblyContainsImportMeta)
  }
  if (!ts.isModuleDeclaration(node)) {
    assert.ok(!flags.namespaceKeyword && !flags.nestedNamespace && !flags.globalAugmentation)
  }
  if (ts.isVariableDeclarationList(node)) {
    const bits = node.flags & ts.NodeFlags.BlockScoped
    assert.ok(declarationKinds.has(bits), 'Invalid declaration kind')
    expected |= bits
    flags.declarationKind = declarationKinds.get(bits)
    const { declarations: list, parent } = node
    assert.ok(Array.isArray(list), 'Expected variable declarations')
    flags.missingDeclarations = list.length === 0 && ts.isForOfStatement(parent) && parent.initializer === node
    assert.equal(Object.hasOwn(list, 'isMissingList'), flags.missingDeclarations)
    if (flags.missingDeclarations) {
      assert.ok(ts.isIdentifier(parent.expression), 'Expected contextual of before identifier')
      assert.deepEqual([list.isMissingList, list.pos, list.end, list.hasTrailingComma],
        [true, node.end, node.end, false], 'Invalid missing declaration list')
    }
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
    const template = ts.isTemplateLiteralKind(node.kind)
    if (template) checkTemplate(file, view, node)
    const expectedKeys = template && !node.hasExtendedUnicodeEscape ? keys.slice(0, -1) : keys
    assert.deepEqual(syntaxKeys(file, node), expectedKeys, `${kind} fields`)
    const flags = projectFlags(node, view)
    if (ts.isParameter(node) && node.name === undefined) {
      assert.ok(node.parent && ts.isJSDocFunctionType(node.parent), 'Missing ordinary parameter name')
    }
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
      if (template) {
        if (role === 'templateText' && name === 'text') return [view.raw(node), utf16Units(value)]
        if (role === 'templateRaw' && name === 'rawText') return value
        if (role === 'templateFlags' && name === 'templateFlags') return value
        if (role === 'templateExtended' && name === 'hasExtendedUnicodeEscape') return value ?? null
        assert.fail(`Unexpected ${kind} field ${name} with role ${role}`)
      }
      if (value === undefined && (role === 'optional' || role === 'optionalMany')) return null
      if (role === 'child' || role === 'optional') return child(value)
      if (role === 'many' || role === 'optionalMany') {
        assert.ok(Array.isArray(value) && value.pos <= value.end, `${kind}.${name} list`)
        assert.deepEqual(Object.keys(value), [
          ...Array.from(value.keys(), String), 'pos', 'end', 'hasTrailingComma', 'transformFlags',
          ...(flags.missingDeclarations ? ['isMissingList'] : []),
        ])
        assert.equal(typeof value.hasTrailingComma, 'boolean')
        assert.ok(Number.isInteger(value.transformFlags), `${kind}.${name} transform flags`)
        const span = [view.offset(value.pos), view.offset(value.end)]
        return { span, values: Array.from(value, child), trailingComma: value.hasTrailingComma }
      }
      if (role === 'flag') {
        if (ts.isExportAssignment(node) && name === 'isExportEquals') {
          assert.ok(value === true || value === undefined, 'Invalid export assignment flag')
          return value ?? null
        }
        assert.equal(typeof value, 'boolean', `${kind}.${name} flag`)
        return value
      }
      if (role === 'token') return tokenName(value)
      if (role === 'optionalToken') {
        assert.ok(ts.isImportClause(node) && name === 'phaseModifier')
        assert.ok([undefined, ts.SyntaxKind.TypeKeyword, ts.SyntaxKind.DeferKeyword].includes(value))
        assert.equal(node.isTypeOnly, value === ts.SyntaxKind.TypeKeyword)
        return value === undefined ? null : tokenName(value)
      }
      if (role === 'attributesAlias') {
        assert.ok(ts.isImportDeclaration(node) || ts.isExportDeclaration(node))
        assert.equal(name, 'assertClause')
        assert.equal(value, node.attributes, 'Expected one attributes child')
        return 'attributes'
      }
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
        if (raw === '') {
          assert.ok(ts.isIdentifier(node) && ts.isThrowStatement(node.parent) && node.parent.expression === node)
          const keyword = node.parent.getFirstToken(file)
          assert.deepEqual([keyword.kind, keyword.end, node.pos], [ts.SyntaxKind.ThrowKeyword, node.end, node.end])
          assert.match(file.text.slice(node.end, ts.skipTrivia(file.text, node.end)), /[\r\n\u2028\u2029]/u)
        }
        identifierToken(node, raw)
        const decoded = identifierValue(raw)
        assert.equal(node.text, decoded, 'Identifier value')
        assert.equal(value, ts.escapeLeadingUnderscores(decoded), 'Identifier escapedText')
        return [raw, decoded]
      }
      if (literalKinds.has(role)) {
        assert.equal(kind, literalKinds.get(role))
        assert.equal(name, 'text')
        if (role === 'string' && ts.isJsxAttribute(node.parent)) checkJsxLiteral(file, node, raw)
        else checkLiteral(node, kind, raw)
        if (role !== 'string') return raw
        return [raw, utf16Units(value)]
      }
      assert.equal(role, 'spelling', `${kind}.${name} role`)
      assert.equal(name, 'text')
      if (ts.isJsxText(node)) checkJsxLiteral(file, node, raw)
      assert.equal(node.text, raw, `${kind} spelling`)
      return raw
    }

    const fields = layout.map(([name, role]) => [name, field(name, role)])
    assert.equal(index, children.length, `${kind} child count`)
    const span = view.span(node)
    if (ts.isJSDocNullableType(node) || ts.isJSDocNonNullableType(node) ||
        ts.isJSDocAllType(node) || ts.isJSDocUnknownType(node) || ts.isJSDocFunctionType(node) ||
        ts.isJSDocOptionalType(node) || ts.isJSDocVariadicType(node) || ts.isJSDocNamepathType(node)) {
      span[0] = view.offset(ts.skipTrivia(file.text, node.pos))
      if (node.postfix || ts.isJSDocOptionalType(node)) {
        assert.equal(span[0], fields[0][1].span[0], `${kind} operand start`)
      }
    }
    return { kind, span, flags, fields }
  }

  return visit(root)
}
