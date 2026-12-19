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
  RegularExpressionLiteral: 'text',
  NumberKeyword: '',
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

export function projectTree(file) {
  assert.equal(file.kind, ts.SyntaxKind.SourceFile)
  assert.equal(file.parseDiagnostics.length, 0, 'Cannot project a recovered tree')
  const view = sourceView(file)
  const ambient = file.isDeclarationFile ? ts.NodeFlags.Ambient : 0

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
    assert.equal(node.flags, ambient | (decls ? ts.NodeFlags.Const : 0), `${kind} flags`)
    const specs = schema[kind] ? schema[kind].split(' ') : []
    const keys = Object.keys(node).filter(k => !metadata.has(k) && (node !== file || !fileMetadata.has(k)))
    assert.deepEqual(keys, specs.map(name => name.replace(/\?$/, '')), `${kind} fields`)
    const fields = decls ? [['keyword', 'const']] : []
    for (const [i, name] of keys.entries()) {
      const value = node[name]
      if (name === 'text' || name === 'escapedText') {
        const spelling = view.raw(node)
        assert.equal(typeof value, 'string')
        if (kind !== 'NumericLiteral') assert.equal(node.text, spelling)
        fields.push(['spelling', spelling])
      } else if (name === 'numericLiteralFlags') {
        assert.equal(value, 0)
        fields.push([name, value])
      } else if (value === undefined) {
        assert.ok(specs[i].endsWith('?'), `Missing ${kind}.${name}`)
        fields.push([name, null])
      } else {
        fields.push([name, lists.has(name) ? list(value) : visit(value)])
      }
    }
    return { kind, span: view.span(node), fields }
  }

  return visit(file)
}
