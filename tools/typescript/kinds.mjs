import assert from 'node:assert/strict'
import { ts } from './oracle.mjs'

const kinds = []
const audited = new Set()

function record(role, entries, reason) {
  for (const entry of entries.trim().split(/\s+/)) {
    const names = entry.split('=')
    const name = names[0]
    for (const key of names) {
      assert.equal(ts.SyntaxKind[key], kinds.length, key)
      assert.ok(!audited.has(key), key)
      audited.add(key)
    }
    kinds.push(Object.freeze({ name, role, reason }))
  }
}

record('diagnostic', 'Unknown=FirstToken',
  'Invalid character or a fragment of an opaque module namepath')
record('token', 'EndOfFileToken')
record('trivia', `
  SingleLineCommentTrivia=FirstTriviaToken MultiLineCommentTrivia NewLineTrivia WhitespaceTrivia
  ShebangTrivia
`)
record('diagnostic', 'ConflictMarkerTrivia=LastTriviaToken', 'Conflict markers cause a parse error')
record('diagnostic', 'NonTextFileMarkerTrivia', 'Non-text input causes a parse error')
record('token', 'NumericLiteral=FirstLiteralToken BigIntLiteral StringLiteral JsxText')
record('token', 'JsxTextAllWhiteSpaces', 'The tree stores the whitespace flag on JsxText')
record('token', `
  RegularExpressionLiteral NoSubstitutionTemplateLiteral=LastLiteralToken=FirstTemplateToken
  TemplateHead TemplateMiddle TemplateTail=LastTemplateToken
`)
record('punctuation', `
  OpenBraceToken=FirstPunctuation CloseBraceToken OpenParenToken CloseParenToken OpenBracketToken
  CloseBracketToken DotToken DotDotDotToken SemicolonToken CommaToken QuestionDotToken
  LessThanToken=FirstBinaryOperator LessThanSlashToken GreaterThanToken LessThanEqualsToken
  GreaterThanEqualsToken EqualsEqualsToken ExclamationEqualsToken EqualsEqualsEqualsToken
  ExclamationEqualsEqualsToken EqualsGreaterThanToken PlusToken MinusToken AsteriskToken
  AsteriskAsteriskToken SlashToken PercentToken PlusPlusToken MinusMinusToken LessThanLessThanToken
  GreaterThanGreaterThanToken GreaterThanGreaterThanGreaterThanToken AmpersandToken BarToken
  CaretToken ExclamationToken TildeToken AmpersandAmpersandToken BarBarToken QuestionToken
  ColonToken AtToken QuestionQuestionToken
`)
record('punctuation', 'BacktickToken HashToken', 'Also scanned inside an opaque module namepath')
record('punctuation', `
  EqualsToken=FirstAssignment PlusEqualsToken=FirstCompoundAssignment MinusEqualsToken
  AsteriskEqualsToken AsteriskAsteriskEqualsToken SlashEqualsToken PercentEqualsToken
  LessThanLessThanEqualsToken GreaterThanGreaterThanEqualsToken
  GreaterThanGreaterThanGreaterThanEqualsToken AmpersandEqualsToken BarEqualsToken
  BarBarEqualsToken AmpersandAmpersandEqualsToken QuestionQuestionEqualsToken
  CaretEqualsToken=LastAssignment=LastCompoundAssignment=LastPunctuation=LastBinaryOperator
`)
record('token', 'Identifier PrivateIdentifier')
record('excluded', 'JSDocCommentTextToken', 'Comment text requires the JSDoc comment parser')
record('keyword', `
  BreakKeyword=FirstReservedWord=FirstKeyword CaseKeyword CatchKeyword ClassKeyword ConstKeyword
  ContinueKeyword DebuggerKeyword DefaultKeyword DeleteKeyword DoKeyword ElseKeyword EnumKeyword
  ExportKeyword ExtendsKeyword FalseKeyword FinallyKeyword ForKeyword FunctionKeyword IfKeyword
  ImportKeyword InKeyword InstanceOfKeyword NewKeyword NullKeyword ReturnKeyword SuperKeyword
  SwitchKeyword ThisKeyword ThrowKeyword TrueKeyword TryKeyword TypeOfKeyword VarKeyword
  VoidKeyword WhileKeyword WithKeyword=LastReservedWord
`)
record('keyword', `
  ImplementsKeyword=FirstFutureReservedWord InterfaceKeyword LetKeyword PackageKeyword
  PrivateKeyword ProtectedKeyword PublicKeyword StaticKeyword YieldKeyword=LastFutureReservedWord
`)
record('keyword', `
  AbstractKeyword=FirstContextualKeyword AccessorKeyword AsKeyword AssertsKeyword AssertKeyword
  AnyKeyword AsyncKeyword AwaitKeyword BooleanKeyword ConstructorKeyword DeclareKeyword GetKeyword
  InferKeyword IntrinsicKeyword IsKeyword KeyOfKeyword ModuleKeyword NamespaceKeyword NeverKeyword
  OutKeyword ReadonlyKeyword RequireKeyword NumberKeyword ObjectKeyword SatisfiesKeyword SetKeyword
  StringKeyword SymbolKeyword TypeKeyword UndefinedKeyword UniqueKeyword UnknownKeyword
  UsingKeyword FromKeyword GlobalKeyword BigIntKeyword OverrideKeyword OfKeyword
  DeferKeyword=LastKeyword=LastToken=LastContextualKeyword
`)
record('node', `
  QualifiedName=FirstNode ComputedPropertyName TypeParameter Parameter Decorator PropertySignature
  PropertyDeclaration MethodSignature MethodDeclaration ClassStaticBlockDeclaration Constructor
  GetAccessor SetAccessor CallSignature ConstructSignature IndexSignature
`)
record('node', `
  TypePredicate=FirstTypeNode TypeReference FunctionType ConstructorType TypeQuery TypeLiteral
  ArrayType TupleType OptionalType RestType UnionType IntersectionType ConditionalType InferType
  ParenthesizedType ThisType TypeOperator IndexedAccessType MappedType LiteralType NamedTupleMember
  TemplateLiteralType TemplateLiteralTypeSpan ImportType=LastTypeNode
`)
record('node', 'ObjectBindingPattern ArrayBindingPattern BindingElement')
record('node', `
  ArrayLiteralExpression ObjectLiteralExpression PropertyAccessExpression ElementAccessExpression
  CallExpression NewExpression TaggedTemplateExpression TypeAssertionExpression
  ParenthesizedExpression FunctionExpression ArrowFunction DeleteExpression TypeOfExpression
  VoidExpression AwaitExpression PrefixUnaryExpression PostfixUnaryExpression BinaryExpression
  ConditionalExpression TemplateExpression YieldExpression SpreadElement ClassExpression
  OmittedExpression ExpressionWithTypeArguments AsExpression NonNullExpression MetaProperty
`)
record('excluded', 'SyntheticExpression', 'Synthetic checker expression')
record('node', 'SatisfiesExpression TemplateSpan SemicolonClassElement')
record('node', `
  Block EmptyStatement VariableStatement=FirstStatement ExpressionStatement IfStatement DoStatement
  WhileStatement ForStatement ForInStatement ForOfStatement ContinueStatement BreakStatement
  ReturnStatement WithStatement SwitchStatement LabeledStatement ThrowStatement TryStatement
  DebuggerStatement=LastStatement VariableDeclaration VariableDeclarationList FunctionDeclaration
  ClassDeclaration InterfaceDeclaration TypeAliasDeclaration EnumDeclaration ModuleDeclaration
  ModuleBlock CaseBlock
`)
record('node', `
  NamespaceExportDeclaration ImportEqualsDeclaration ImportDeclaration ImportClause NamespaceImport
  NamedImports ImportSpecifier ExportAssignment ExportDeclaration NamedExports NamespaceExport
  ExportSpecifier
`)
record('excluded', 'MissingDeclaration', 'Recovery after a missing declaration')
record('node', 'ExternalModuleReference')
record('node', `
  JsxElement JsxSelfClosingElement JsxOpeningElement JsxClosingElement JsxFragment
  JsxOpeningFragment JsxClosingFragment JsxAttribute JsxAttributes JsxSpreadAttribute JsxExpression
  JsxNamespacedName
`)
record('node', `
  CaseClause DefaultClause HeritageClause CatchClause ImportAttributes=AssertClause
  ImportAttribute=AssertEntry
`)
record('excluded', 'ImportTypeAssertionContainer',
  'Deprecated factory wrapper, import types store ImportAttributes directly')
record('node', 'PropertyAssignment ShorthandPropertyAssignment SpreadAssignment EnumMember SourceFile')
record('excluded', 'Bundle', 'Emit bundle, never a single source file')
record('excluded', 'JSDocTypeExpression=FirstJSDocNode JSDocNameReference JSDocMemberName',
  'Only produced by the JSDoc comment parser')
record('node', `
  JSDocAllType JSDocUnknownType JSDocNullableType JSDocNonNullableType JSDocOptionalType
  JSDocFunctionType JSDocVariadicType JSDocNamepathType
`, 'Reachable in ordinary TypeScript type positions')
record('excluded', `
  JSDoc=JSDocComment JSDocText JSDocTypeLiteral JSDocSignature JSDocLink JSDocLinkCode
  JSDocLinkPlain JSDocTag=FirstJSDocTagNode JSDocAugmentsTag JSDocImplementsTag JSDocAuthorTag
  JSDocDeprecatedTag JSDocClassTag JSDocPublicTag JSDocPrivateTag JSDocProtectedTag
  JSDocReadonlyTag JSDocOverrideTag JSDocCallbackTag JSDocOverloadTag JSDocEnumTag
  JSDocParameterTag JSDocReturnTag JSDocThisTag JSDocTypeTag JSDocTemplateTag JSDocTypedefTag
  JSDocSeeTag JSDocPropertyTag JSDocThrowsTag JSDocSatisfiesTag
  JSDocImportTag=LastJSDocNode=LastJSDocTagNode
`, 'Only produced by the JSDoc comment parser')
record('excluded', 'SyntaxList', 'Synthetic list wrapper from getChildren')
record('excluded', `
  NotEmittedStatement NotEmittedTypeElement PartiallyEmittedExpression CommaListExpression
  SyntheticReferenceExpression
`, 'Transformation and emit helpers')

assert.equal(kinds.length, ts.SyntaxKind.Count)
for (const [key, value] of Object.entries(ts.SyntaxKind)) {
  if (Number.isInteger(value) && key !== 'Count') assert.ok(audited.has(key), key)
}

export function kindInfo(kind) {
  if (!Number.isInteger(kind) || !kinds[kind]) throw new RangeError(`Unknown SyntaxKind ${kind}`)
  return kinds[kind]
}

export function projectKind(kind) {
  const { name, role, reason } = kindInfo(kind)
  if (role === 'excluded' || role === 'diagnostic') throw new TypeError(`${name} — ${reason}`)
  return kind === ts.SyntaxKind.JsxTextAllWhiteSpaces ? 'JsxText' : name
}
