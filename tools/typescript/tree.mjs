import assert from 'node:assert/strict'
import { projectKind } from './kinds.mjs'
import { ts } from './oracle.mjs'
import { sourceView } from './source.mjs'

const schema = {
  SourceFile: 'statements endOfFileToken',
  EndOfFileToken: '',
  VariableStatement: 'modifiers? declarationList',
  VariableDeclarationList: 'declarations',
  VariableDeclaration: 'name exclamationToken? type? initializer',
  ExpressionStatement: 'expression',
  IfStatement: 'expression thenStatement elseStatement?',
  Identifier: 'escapedText',
  NumericLiteral: 'text numericLiteralFlags',
  BigIntLiteral: 'text',
  RegularExpressionLiteral: 'text',
  NumberKeyword: '',
  ThisKeyword: '',
  TypeReference: 'typeName typeArguments?',
  TypeParameter: 'modifiers? name constraint? default? expression?',
  Parameter: 'modifiers? dotDotDotToken? name questionToken? type? initializer?',
  ArrowFunction: 'modifiers? typeParameters parameters type? equalsGreaterThanToken body typeArguments?',
  EqualsGreaterThanToken: '',
  SlashToken: '',
  GreaterThanGreaterThanToken: '',
  ParenthesizedExpression: 'expression',
  BinaryExpression: 'left operatorToken right',
  PropertyAccessExpression: 'expression questionDotToken? name',
  CallExpression: 'expression questionDotToken? typeArguments? arguments',
  JsxSelfClosingElement: 'tagName typeArguments? attributes',
  JsxAttributes: 'properties',
  JsxAttribute: 'name initializer',
  JsxExpression: 'dotDotDotToken? expression',
}

const lists = new Set(['statements', 'declarations', 'modifiers', 'typeArguments', 'typeParameters',
  'parameters', 'arguments', 'properties'])
const metadata = new Set(`pos end kind id flags modifierFlagsCache transformFlags parent original emitNode
  symbol localSymbol jsDoc locals nextContainer flowNode endFlowNode returnFlowNode`.split(/\s+/))
const fileMetadata = new Set(`text fileName path resolvedPath originalFileName languageVersion
  languageVariant scriptKind isDeclarationFile hasNoDefaultLib nodeCount identifierCount symbolCount
  parseDiagnostics bindDiagnostics bindSuggestionDiagnostics lineMap externalModuleIndicator
  setExternalModuleIndicator pragmas checkJsDirective referencedFiles typeReferenceDirectives
  libReferenceDirectives amdDependencies commentDirectives identifiers packageJsonLocations
  packageJsonScope imports moduleAugmentations ambientModuleNames classifiableNames impliedNodeFormat
  jsDocParsingMode`.split(/\s+/))

export function identifierValue(spelling) {
  const value = spelling.replace(/\\u(?:([0-9a-fA-F]{4})|\{([0-9a-fA-F]+)\})/g, (_, fixed, braced) => {
    const cp = Number.parseInt(fixed ?? braced, 16)
    assert.ok(cp <= 0x10ffff && (cp < 0xd800 || cp > 0xdfff), 'Invalid identifier scalar')
    return String.fromCodePoint(cp)
  })
  assert.ok(!value.includes('\\'), 'Invalid identifier escape')
  return value
}

export function projectTree(file) {
  assert.equal(file.kind, ts.SyntaxKind.SourceFile)
  assert.equal(file.parseDiagnostics.length, 0, 'Cannot project a recovered tree')
  const view = sourceView(file)
  const ambient = file.isDeclarationFile ? ts.NodeFlags.Ambient : 0
  const numbers = ts.createScanner(file.languageVersion, false, file.languageVariant, file.text)
  numbers.setScriptKind(file.scriptKind)

  function checkNumber(node, spelling) {
    numbers.setTextPos(node.getStart(file, false))
    assert.equal(numbers.scan(), node.kind, spelling)
    assert.equal(numbers.getTokenText(), spelling)
    assert.equal(numbers.getTokenValue(), node.text, spelling)
    const { WithSpecifier, Scientific, ContainsSeparator } = ts.TokenFlags
    const supported = WithSpecifier | Scientific | ContainsSeparator
    assert.equal(numbers.getTokenFlags() & ~supported, 0, spelling)
    if (node.kind === ts.SyntaxKind.NumericLiteral) {
      assert.equal(node.numericLiteralFlags, numbers.getNumericLiteralFlags(), 'NumericLiteral flags')
    }
  }

  function list(xs) {
    assert.ok(Array.isArray(xs) && xs.pos <= xs.end, 'Invalid syntax list')
    assert.deepEqual(Object.keys(xs).slice(xs.length), ['pos', 'end', 'hasTrailingComma', 'transformFlags'])
    assert.equal(typeof xs.hasTrailingComma, 'boolean')
    const span = [view.offset(xs.pos), view.offset(xs.end)]
    return { span, values: Array.from(xs, visit), trailingComma: xs.hasTrailingComma }
  }

  function visit(node) {
    const kind = projectKind(node.kind)
    assert.ok(Object.hasOwn(schema, kind), `Unsupported syntax kind ${kind}`)
    const decls = kind === 'VariableDeclarationList'
    let flags = ambient | (decls ? ts.NodeFlags.Const : 0)
    const specs = schema[kind] ? schema[kind].split(' ') : []
    const keys = Object.keys(node).filter(k => !metadata.has(k) && (node !== file || !fileMetadata.has(k)))
    assert.deepEqual(keys, specs.map(name => name.replace(/\?$/, '')), `${kind} fields`)
    const fields = decls ? [['keyword', 'const']] : []
    for (const [i, name] of keys.entries()) {
      const value = node[name]
      if (name === 'text' || name === 'escapedText') {
        const spelling = view.raw(node)
        assert.equal(typeof value, 'string')
        fields.push(['spelling', spelling])
        if (kind === 'Identifier') {
          assert.equal(node.text, identifierValue(spelling), 'Identifier value')
          fields.push(['value', node.text])
          if (spelling.includes('\\u{')) flags |= ts.NodeFlags.IdentifierHasExtendedUnicodeEscape
        } else if (kind === 'NumericLiteral' || kind === 'BigIntLiteral') {
          checkNumber(node, spelling)
        } else assert.equal(node.text, spelling)
      } else if (name === 'numericLiteralFlags') {
        fields.push([name, value])
      } else if (value === undefined) {
        assert.ok(specs[i].endsWith('?'), `Missing ${kind}.${name}`)
        fields.push([name, null])
      } else {
        fields.push([name, lists.has(name) ? list(value) : visit(value)])
      }
    }
    assert.equal(node.flags, flags, `${kind} flags`)
    return { kind, span: view.span(node), fields }
  }

  return visit(file)
}
