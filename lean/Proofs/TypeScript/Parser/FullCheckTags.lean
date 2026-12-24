import Proofs.TypeScript.Parser.FullCheckView
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript

def Tag.view : Tag → Full.Kind
  | .SourceFile => .sourceFile
  | .EndOfFileToken => .endOfFileToken
  | .ExpressionStatement => .expressionStatement
  | .Block => .block
  | .EmptyStatement => .emptyStatement
  | .ModuleBlock => .moduleBlock
  | .ModuleDeclaration => .moduleDeclaration
  | .EnumDeclaration => .enumDeclaration
  | .EnumMember => .enumMember
  | .VariableStatement => .variableStatement
  | .VariableDeclarationList => .variableDeclarationList
  | .VariableDeclaration => .variableDeclaration
  | .IfStatement => .ifStatement
  | .LabeledStatement => .labeledStatement
  | .BreakStatement => .breakStatement
  | .ContinueStatement => .continueStatement
  | .ReturnStatement => .returnStatement
  | .ThrowStatement => .throwStatement
  | .WithStatement => .withStatement
  | .DebuggerStatement => .debuggerStatement
  | .WhileStatement => .whileStatement
  | .DoStatement => .doStatement
  | .ForStatement => .forStatement
  | .ForInStatement => .forInStatement
  | .ForOfStatement => .forOfStatement
  | .AwaitKeyword => .awaitKeyword
  | .SwitchStatement => .switchStatement
  | .CaseBlock => .caseBlock
  | .CaseClause => .caseClause
  | .DefaultClause => .defaultClause
  | .TryStatement => .tryStatement
  | .CatchClause => .catchClause
  | .ImportSpecifier => .importSpecifier
  | .ExportSpecifier => .exportSpecifier
  | .NamedImports => .namedImports
  | .NamedExports => .namedExports
  | .NamespaceImport => .namespaceImport
  | .NamespaceExport => .namespaceExport
  | .ImportClause => .importClause
  | .ImportDeclaration => .importDeclaration
  | .ImportEqualsDeclaration => .importEqualsDeclaration
  | .ExternalModuleReference => .externalModuleReference
  | .ExportDeclaration => .exportDeclaration
  | .NamespaceExportDeclaration => .namespaceExportDeclaration
  | .ExportAssignment => .exportAssignment
  | .Identifier => .identifier
  | .PrivateIdentifier => .privateIdentifier
  | .QuestionDotToken => .questionDotToken
  | .QuestionToken => .questionToken
  | .StringKeyword => .stringKeyword
  | .VoidKeyword => .voidKeyword
  | .DeclareKeyword => .declareKeyword
  | .AbstractKeyword => .abstractKeyword
  | .AccessorKeyword => .accessorKeyword
  | .AsyncKeyword => .asyncKeyword
  | .ConstKeyword => .constKeyword
  | .DefaultKeyword => .defaultKeyword
  | .ExportKeyword => .exportKeyword
  | .OutKeyword => .outKeyword
  | .OverrideKeyword => .overrideKeyword
  | .PrivateKeyword => .privateKeyword
  | .ProtectedKeyword => .protectedKeyword
  | .PublicKeyword => .publicKeyword
  | .ReadonlyKeyword => .readonlyKeyword
  | .StaticKeyword => .staticKeyword
  | .NullKeyword => .nullKeyword
  | .TrueKeyword => .trueKeyword
  | .FalseKeyword => .falseKeyword
  | .ThisKeyword => .thisKeyword
  | .SuperKeyword => .superKeyword
  | .ImportKeyword => .importKeyword
  | .MetaProperty => .metaProperty
  | .NumericLiteral => .numericLiteral
  | .BigIntLiteral => .bigIntLiteral
  | .StringLiteral => .stringLiteral
  | .RegularExpressionLiteral => .regularExpressionLiteral
  | .NoSubstitutionTemplateLiteral => .noSubstitutionTemplateLiteral
  | .TemplateHead => .templateHead
  | .TemplateMiddle => .templateMiddle
  | .TemplateTail => .templateTail
  | .TemplateExpression => .templateExpression
  | .TemplateSpan => .templateSpan
  | .TaggedTemplateExpression => .taggedTemplateExpression
  | .TemplateLiteralType => .templateLiteralType
  | .TemplateLiteralTypeSpan => .templateLiteralTypeSpan
  | .ElementAccessExpression => .elementAccessExpression
  | .CallExpression => .callExpression
  | .NewExpression => .newExpression
  | .ExpressionWithTypeArguments => .expressionWithTypeArguments
  | .PropertyAccessExpression => .propertyAccessExpression
  | .NonNullExpression => .nonNullExpression
  | .ArrayLiteralExpression => .arrayLiteralExpression
  | .OmittedExpression => .omittedExpression
  | .TypeAliasDeclaration => .typeAliasDeclaration
  | .TupleType => .tupleType
  | .NamedTupleMember => .namedTupleMember
  | .OptionalType => .optionalType
  | .RestType => .restType
  | .IntrinsicKeyword => .intrinsicKeyword
  | .InterfaceDeclaration => .interfaceDeclaration
  | .HeritageClause => .heritageClause
  | .ClassDeclaration => .classDeclaration
  | .ClassExpression => .classExpression
  | .ClassStaticBlockDeclaration => .classStaticBlockDeclaration
  | .SemicolonClassElement => .semicolonClassElement
  | .Constructor => .«constructor»
  | .PropertyDeclaration => .propertyDeclaration
  | .AnyKeyword => .anyKeyword
  | .UnknownKeyword => .unknownKeyword
  | .NumberKeyword => .numberKeyword
  | .BigIntKeyword => .bigIntKeyword
  | .SymbolKeyword => .symbolKeyword
  | .BooleanKeyword => .booleanKeyword
  | .UndefinedKeyword => .undefinedKeyword
  | .NeverKeyword => .neverKeyword
  | .ObjectKeyword => .objectKeyword
  | .ThisType => .thisType
  | .LiteralType => .literalType
  | .ParenthesizedType => .parenthesizedType
  | .TypePredicate => .typePredicate
  | .AssertsKeyword => .assertsKeyword
  | .TypeReference => .typeReference
  | .QualifiedName => .qualifiedName
  | .TypeQuery => .typeQuery
  | .ImportType => .importType
  | .ImportAttribute => .importAttribute
  | .ImportAttributes => .importAttributes
  | .UnionType => .unionType
  | .IntersectionType => .intersectionType
  | .ConditionalType => .conditionalType
  | .InferType => .inferType
  | .TypeParameter => .typeParameter
  | .FunctionType => .functionType
  | .ConstructorType => .constructorType
  | .ArrayType => .arrayType
  | .IndexedAccessType => .indexedAccessType
  | .TypeOperator => .typeOperator
  | .JSDocNullableType => .jSDocNullableType
  | .JSDocNonNullableType => .jSDocNonNullableType
  | .JSDocAllType => .jSDocAllType
  | .JSDocUnknownType => .jSDocUnknownType
  | .JSDocOptionalType => .jSDocOptionalType
  | .JSDocVariadicType => .jSDocVariadicType
  | .JSDocFunctionType => .jSDocFunctionType
  | .JSDocNamepathType => .jSDocNamepathType
  | .FunctionDeclaration => .functionDeclaration
  | .FunctionExpression => .functionExpression
  | .MethodDeclaration => .methodDeclaration
  | .ArrowFunction => .arrowFunction
  | .EqualsGreaterThanToken => .equalsGreaterThanToken
  | .Parameter => .parameter
  | .Decorator => .decorator
  | .CallSignature => .callSignature
  | .ConstructSignature => .constructSignature
  | .PropertySignature => .propertySignature
  | .MethodSignature => .methodSignature
  | .IndexSignature => .indexSignature
  | .GetAccessor => .getAccessor
  | .SetAccessor => .setAccessor
  | .TypeLiteral => .typeLiteral
  | .MappedType => .mappedType
  | .JsxElement => .jsxElement
  | .JsxSelfClosingElement => .jsxSelfClosingElement
  | .JsxOpeningElement => .jsxOpeningElement
  | .JsxClosingElement => .jsxClosingElement
  | .JsxAttributes => .jsxAttributes
  | .JsxText => .jsxText
  | .JsxNamespacedName => .jsxNamespacedName
  | .JsxAttribute => .jsxAttribute
  | .JsxSpreadAttribute => .jsxSpreadAttribute
  | .JsxExpression => .jsxExpression
  | .JsxFragment => .jsxFragment
  | .JsxOpeningFragment => .jsxOpeningFragment
  | .JsxClosingFragment => .jsxClosingFragment
  | .ParenthesizedExpression => .parenthesizedExpression
  | .BinaryExpression => .binaryExpression
  | .ConditionalExpression => .conditionalExpression
  | .ColonToken => .colonToken
  | .PrefixUnaryExpression => .prefixUnaryExpression
  | .PostfixUnaryExpression => .postfixUnaryExpression
  | .TypeAssertionExpression => .typeAssertionExpression
  | .AsExpression => .asExpression
  | .SatisfiesExpression => .satisfiesExpression
  | .DeleteExpression => .deleteExpression
  | .TypeOfExpression => .typeOfExpression
  | .VoidExpression => .voidExpression
  | .AwaitExpression => .awaitExpression
  | .YieldExpression => .yieldExpression
  | .SpreadElement => .spreadElement
  | .ObjectLiteralExpression => .objectLiteralExpression
  | .ComputedPropertyName => .computedPropertyName
  | .PropertyAssignment => .propertyAssignment
  | .ShorthandPropertyAssignment => .shorthandPropertyAssignment
  | .SpreadAssignment => .spreadAssignment
  | .ExclamationToken => .exclamationToken
  | .ArrayBindingPattern => .arrayBindingPattern
  | .ObjectBindingPattern => .objectBindingPattern
  | .BindingElement => .bindingElement
  | .DotDotDotToken => .dotDotDotToken
  | .AsteriskAsteriskToken => .asteriskAsteriskToken
  | .AsteriskToken => .asteriskToken
  | .SlashToken => .slashToken
  | .PercentToken => .percentToken
  | .PlusToken => .plusToken
  | .MinusToken => .minusToken
  | .LessThanLessThanToken => .lessThanLessThanToken
  | .GreaterThanGreaterThanToken => .greaterThanGreaterThanToken
  | .GreaterThanGreaterThanGreaterThanToken => .greaterThanGreaterThanGreaterThanToken
  | .LessThanToken => .lessThanToken
  | .GreaterThanToken => .greaterThanToken
  | .LessThanEqualsToken => .lessThanEqualsToken
  | .GreaterThanEqualsToken => .greaterThanEqualsToken
  | .InstanceOfKeyword => .instanceOfKeyword
  | .InKeyword => .inKeyword
  | .EqualsEqualsToken => .equalsEqualsToken
  | .ExclamationEqualsToken => .exclamationEqualsToken
  | .EqualsEqualsEqualsToken => .equalsEqualsEqualsToken
  | .ExclamationEqualsEqualsToken => .exclamationEqualsEqualsToken
  | .AmpersandToken => .ampersandToken
  | .CaretToken => .caretToken
  | .BarToken => .barToken
  | .AmpersandAmpersandToken => .ampersandAmpersandToken
  | .BarBarToken => .barBarToken
  | .QuestionQuestionToken => .questionQuestionToken
  | .CommaToken => .commaToken
  | .EqualsToken => .equalsToken
  | .PlusEqualsToken => .plusEqualsToken
  | .MinusEqualsToken => .minusEqualsToken
  | .AsteriskEqualsToken => .asteriskEqualsToken
  | .AsteriskAsteriskEqualsToken => .asteriskAsteriskEqualsToken
  | .SlashEqualsToken => .slashEqualsToken
  | .PercentEqualsToken => .percentEqualsToken
  | .LessThanLessThanEqualsToken => .lessThanLessThanEqualsToken
  | .GreaterThanGreaterThanEqualsToken => .greaterThanGreaterThanEqualsToken
  | .GreaterThanGreaterThanGreaterThanEqualsToken => .greaterThanGreaterThanGreaterThanEqualsToken
  | .AmpersandEqualsToken => .ampersandEqualsToken
  | .BarEqualsToken => .barEqualsToken
  | .CaretEqualsToken => .caretEqualsToken
  | .AmpersandAmpersandEqualsToken => .ampersandAmpersandEqualsToken
  | .BarBarEqualsToken => .barBarEqualsToken
  | .QuestionQuestionEqualsToken => .questionQuestionEqualsToken

def Tag.ofKind : Full.Kind → Tag
  | .sourceFile => .SourceFile
  | .endOfFileToken => .EndOfFileToken
  | .expressionStatement => .ExpressionStatement
  | .block => .Block
  | .emptyStatement => .EmptyStatement
  | .moduleBlock => .ModuleBlock
  | .moduleDeclaration => .ModuleDeclaration
  | .enumDeclaration => .EnumDeclaration
  | .enumMember => .EnumMember
  | .variableStatement => .VariableStatement
  | .variableDeclarationList => .VariableDeclarationList
  | .variableDeclaration => .VariableDeclaration
  | .ifStatement => .IfStatement
  | .labeledStatement => .LabeledStatement
  | .breakStatement => .BreakStatement
  | .continueStatement => .ContinueStatement
  | .returnStatement => .ReturnStatement
  | .throwStatement => .ThrowStatement
  | .withStatement => .WithStatement
  | .debuggerStatement => .DebuggerStatement
  | .whileStatement => .WhileStatement
  | .doStatement => .DoStatement
  | .forStatement => .ForStatement
  | .forInStatement => .ForInStatement
  | .forOfStatement => .ForOfStatement
  | .awaitKeyword => .AwaitKeyword
  | .switchStatement => .SwitchStatement
  | .caseBlock => .CaseBlock
  | .caseClause => .CaseClause
  | .defaultClause => .DefaultClause
  | .tryStatement => .TryStatement
  | .catchClause => .CatchClause
  | .importSpecifier => .ImportSpecifier
  | .exportSpecifier => .ExportSpecifier
  | .namedImports => .NamedImports
  | .namedExports => .NamedExports
  | .namespaceImport => .NamespaceImport
  | .namespaceExport => .NamespaceExport
  | .importClause => .ImportClause
  | .importDeclaration => .ImportDeclaration
  | .importEqualsDeclaration => .ImportEqualsDeclaration
  | .externalModuleReference => .ExternalModuleReference
  | .exportDeclaration => .ExportDeclaration
  | .namespaceExportDeclaration => .NamespaceExportDeclaration
  | .exportAssignment => .ExportAssignment
  | .identifier => .Identifier
  | .privateIdentifier => .PrivateIdentifier
  | .questionDotToken => .QuestionDotToken
  | .questionToken => .QuestionToken
  | .stringKeyword => .StringKeyword
  | .voidKeyword => .VoidKeyword
  | .declareKeyword => .DeclareKeyword
  | .abstractKeyword => .AbstractKeyword
  | .accessorKeyword => .AccessorKeyword
  | .asyncKeyword => .AsyncKeyword
  | .constKeyword => .ConstKeyword
  | .defaultKeyword => .DefaultKeyword
  | .exportKeyword => .ExportKeyword
  | .outKeyword => .OutKeyword
  | .overrideKeyword => .OverrideKeyword
  | .privateKeyword => .PrivateKeyword
  | .protectedKeyword => .ProtectedKeyword
  | .publicKeyword => .PublicKeyword
  | .readonlyKeyword => .ReadonlyKeyword
  | .staticKeyword => .StaticKeyword
  | .nullKeyword => .NullKeyword
  | .trueKeyword => .TrueKeyword
  | .falseKeyword => .FalseKeyword
  | .thisKeyword => .ThisKeyword
  | .superKeyword => .SuperKeyword
  | .importKeyword => .ImportKeyword
  | .metaProperty => .MetaProperty
  | .numericLiteral => .NumericLiteral
  | .bigIntLiteral => .BigIntLiteral
  | .stringLiteral => .StringLiteral
  | .regularExpressionLiteral => .RegularExpressionLiteral
  | .noSubstitutionTemplateLiteral => .NoSubstitutionTemplateLiteral
  | .templateHead => .TemplateHead
  | .templateMiddle => .TemplateMiddle
  | .templateTail => .TemplateTail
  | .templateExpression => .TemplateExpression
  | .templateSpan => .TemplateSpan
  | .taggedTemplateExpression => .TaggedTemplateExpression
  | .templateLiteralType => .TemplateLiteralType
  | .templateLiteralTypeSpan => .TemplateLiteralTypeSpan
  | .elementAccessExpression => .ElementAccessExpression
  | .callExpression => .CallExpression
  | .newExpression => .NewExpression
  | .expressionWithTypeArguments => .ExpressionWithTypeArguments
  | .propertyAccessExpression => .PropertyAccessExpression
  | .nonNullExpression => .NonNullExpression
  | .arrayLiteralExpression => .ArrayLiteralExpression
  | .omittedExpression => .OmittedExpression
  | .typeAliasDeclaration => .TypeAliasDeclaration
  | .tupleType => .TupleType
  | .namedTupleMember => .NamedTupleMember
  | .optionalType => .OptionalType
  | .restType => .RestType
  | .intrinsicKeyword => .IntrinsicKeyword
  | .interfaceDeclaration => .InterfaceDeclaration
  | .heritageClause => .HeritageClause
  | .classDeclaration => .ClassDeclaration
  | .classExpression => .ClassExpression
  | .classStaticBlockDeclaration => .ClassStaticBlockDeclaration
  | .semicolonClassElement => .SemicolonClassElement
  | .«constructor» => .Constructor
  | .propertyDeclaration => .PropertyDeclaration
  | .anyKeyword => .AnyKeyword
  | .unknownKeyword => .UnknownKeyword
  | .numberKeyword => .NumberKeyword
  | .bigIntKeyword => .BigIntKeyword
  | .symbolKeyword => .SymbolKeyword
  | .booleanKeyword => .BooleanKeyword
  | .undefinedKeyword => .UndefinedKeyword
  | .neverKeyword => .NeverKeyword
  | .objectKeyword => .ObjectKeyword
  | .thisType => .ThisType
  | .literalType => .LiteralType
  | .parenthesizedType => .ParenthesizedType
  | .typePredicate => .TypePredicate
  | .assertsKeyword => .AssertsKeyword
  | .typeReference => .TypeReference
  | .qualifiedName => .QualifiedName
  | .typeQuery => .TypeQuery
  | .importType => .ImportType
  | .importAttribute => .ImportAttribute
  | .importAttributes => .ImportAttributes
  | .unionType => .UnionType
  | .intersectionType => .IntersectionType
  | .conditionalType => .ConditionalType
  | .inferType => .InferType
  | .typeParameter => .TypeParameter
  | .functionType => .FunctionType
  | .constructorType => .ConstructorType
  | .arrayType => .ArrayType
  | .indexedAccessType => .IndexedAccessType
  | .typeOperator => .TypeOperator
  | .jSDocNullableType => .JSDocNullableType
  | .jSDocNonNullableType => .JSDocNonNullableType
  | .jSDocAllType => .JSDocAllType
  | .jSDocUnknownType => .JSDocUnknownType
  | .jSDocOptionalType => .JSDocOptionalType
  | .jSDocVariadicType => .JSDocVariadicType
  | .jSDocFunctionType => .JSDocFunctionType
  | .jSDocNamepathType => .JSDocNamepathType
  | .functionDeclaration => .FunctionDeclaration
  | .functionExpression => .FunctionExpression
  | .methodDeclaration => .MethodDeclaration
  | .arrowFunction => .ArrowFunction
  | .equalsGreaterThanToken => .EqualsGreaterThanToken
  | .parameter => .Parameter
  | .decorator => .Decorator
  | .callSignature => .CallSignature
  | .constructSignature => .ConstructSignature
  | .propertySignature => .PropertySignature
  | .methodSignature => .MethodSignature
  | .indexSignature => .IndexSignature
  | .getAccessor => .GetAccessor
  | .setAccessor => .SetAccessor
  | .typeLiteral => .TypeLiteral
  | .mappedType => .MappedType
  | .jsxElement => .JsxElement
  | .jsxSelfClosingElement => .JsxSelfClosingElement
  | .jsxOpeningElement => .JsxOpeningElement
  | .jsxClosingElement => .JsxClosingElement
  | .jsxAttributes => .JsxAttributes
  | .jsxText => .JsxText
  | .jsxNamespacedName => .JsxNamespacedName
  | .jsxAttribute => .JsxAttribute
  | .jsxSpreadAttribute => .JsxSpreadAttribute
  | .jsxExpression => .JsxExpression
  | .jsxFragment => .JsxFragment
  | .jsxOpeningFragment => .JsxOpeningFragment
  | .jsxClosingFragment => .JsxClosingFragment
  | .parenthesizedExpression => .ParenthesizedExpression
  | .binaryExpression => .BinaryExpression
  | .conditionalExpression => .ConditionalExpression
  | .colonToken => .ColonToken
  | .prefixUnaryExpression => .PrefixUnaryExpression
  | .postfixUnaryExpression => .PostfixUnaryExpression
  | .typeAssertionExpression => .TypeAssertionExpression
  | .asExpression => .AsExpression
  | .satisfiesExpression => .SatisfiesExpression
  | .deleteExpression => .DeleteExpression
  | .typeOfExpression => .TypeOfExpression
  | .voidExpression => .VoidExpression
  | .awaitExpression => .AwaitExpression
  | .yieldExpression => .YieldExpression
  | .spreadElement => .SpreadElement
  | .objectLiteralExpression => .ObjectLiteralExpression
  | .computedPropertyName => .ComputedPropertyName
  | .propertyAssignment => .PropertyAssignment
  | .shorthandPropertyAssignment => .ShorthandPropertyAssignment
  | .spreadAssignment => .SpreadAssignment
  | .exclamationToken => .ExclamationToken
  | .arrayBindingPattern => .ArrayBindingPattern
  | .objectBindingPattern => .ObjectBindingPattern
  | .bindingElement => .BindingElement
  | .dotDotDotToken => .DotDotDotToken
  | .asteriskAsteriskToken => .AsteriskAsteriskToken
  | .asteriskToken => .AsteriskToken
  | .slashToken => .SlashToken
  | .percentToken => .PercentToken
  | .plusToken => .PlusToken
  | .minusToken => .MinusToken
  | .lessThanLessThanToken => .LessThanLessThanToken
  | .greaterThanGreaterThanToken => .GreaterThanGreaterThanToken
  | .greaterThanGreaterThanGreaterThanToken => .GreaterThanGreaterThanGreaterThanToken
  | .lessThanToken => .LessThanToken
  | .greaterThanToken => .GreaterThanToken
  | .lessThanEqualsToken => .LessThanEqualsToken
  | .greaterThanEqualsToken => .GreaterThanEqualsToken
  | .instanceOfKeyword => .InstanceOfKeyword
  | .inKeyword => .InKeyword
  | .equalsEqualsToken => .EqualsEqualsToken
  | .exclamationEqualsToken => .ExclamationEqualsToken
  | .equalsEqualsEqualsToken => .EqualsEqualsEqualsToken
  | .exclamationEqualsEqualsToken => .ExclamationEqualsEqualsToken
  | .ampersandToken => .AmpersandToken
  | .caretToken => .CaretToken
  | .barToken => .BarToken
  | .ampersandAmpersandToken => .AmpersandAmpersandToken
  | .barBarToken => .BarBarToken
  | .questionQuestionToken => .QuestionQuestionToken
  | .commaToken => .CommaToken
  | .equalsToken => .EqualsToken
  | .plusEqualsToken => .PlusEqualsToken
  | .minusEqualsToken => .MinusEqualsToken
  | .asteriskEqualsToken => .AsteriskEqualsToken
  | .asteriskAsteriskEqualsToken => .AsteriskAsteriskEqualsToken
  | .slashEqualsToken => .SlashEqualsToken
  | .percentEqualsToken => .PercentEqualsToken
  | .lessThanLessThanEqualsToken => .LessThanLessThanEqualsToken
  | .greaterThanGreaterThanEqualsToken => .GreaterThanGreaterThanEqualsToken
  | .greaterThanGreaterThanGreaterThanEqualsToken => .GreaterThanGreaterThanGreaterThanEqualsToken
  | .ampersandEqualsToken => .AmpersandEqualsToken
  | .barEqualsToken => .BarEqualsToken
  | .caretEqualsToken => .CaretEqualsToken
  | .ampersandAmpersandEqualsToken => .AmpersandAmpersandEqualsToken
  | .barBarEqualsToken => .BarBarEqualsToken
  | .questionQuestionEqualsToken => .QuestionQuestionEqualsToken

theorem Tag.ofKind_view (tag : Tag) : Tag.ofKind tag.view = tag := by cases tag <;> rfl

theorem Tag.view_ofKind (k : Full.Kind) : (Tag.ofKind k).view = k := by cases k <;> rfl

theorem Tag.view_iff (a b : Tag) : a = b ↔ a.view = b.view :=
  ⟨congrArg Tag.view, fun h => a.ofKind_view.symm.trans ((congrArg Tag.ofKind h).trans b.ofKind_view)⟩

theorem Tag.source_file_iff (tag : Tag) :
    tag = .SourceFile ↔ tag.view = .sourceFile := Tag.view_iff tag .SourceFile

theorem Tag.end_of_file_token_iff (tag : Tag) :
    tag = .EndOfFileToken ↔ tag.view = .endOfFileToken := Tag.view_iff tag .EndOfFileToken

theorem Tag.expression_statement_iff (tag : Tag) :
    tag = .ExpressionStatement ↔ tag.view = .expressionStatement := Tag.view_iff tag .ExpressionStatement

theorem Tag.block_iff (tag : Tag) :
    tag = .Block ↔ tag.view = .block := Tag.view_iff tag .Block

theorem Tag.empty_statement_iff (tag : Tag) :
    tag = .EmptyStatement ↔ tag.view = .emptyStatement := Tag.view_iff tag .EmptyStatement

theorem Tag.module_block_iff (tag : Tag) :
    tag = .ModuleBlock ↔ tag.view = .moduleBlock := Tag.view_iff tag .ModuleBlock

theorem Tag.module_declaration_iff (tag : Tag) :
    tag = .ModuleDeclaration ↔ tag.view = .moduleDeclaration := Tag.view_iff tag .ModuleDeclaration

theorem Tag.enum_declaration_iff (tag : Tag) :
    tag = .EnumDeclaration ↔ tag.view = .enumDeclaration := Tag.view_iff tag .EnumDeclaration

theorem Tag.enum_member_iff (tag : Tag) :
    tag = .EnumMember ↔ tag.view = .enumMember := Tag.view_iff tag .EnumMember

theorem Tag.variable_statement_iff (tag : Tag) :
    tag = .VariableStatement ↔ tag.view = .variableStatement := Tag.view_iff tag .VariableStatement

theorem Tag.variable_declaration_list_iff (tag : Tag) :
    tag = .VariableDeclarationList ↔ tag.view = .variableDeclarationList := Tag.view_iff tag .VariableDeclarationList

theorem Tag.variable_declaration_iff (tag : Tag) :
    tag = .VariableDeclaration ↔ tag.view = .variableDeclaration := Tag.view_iff tag .VariableDeclaration

theorem Tag.if_statement_iff (tag : Tag) :
    tag = .IfStatement ↔ tag.view = .ifStatement := Tag.view_iff tag .IfStatement

theorem Tag.labeled_statement_iff (tag : Tag) :
    tag = .LabeledStatement ↔ tag.view = .labeledStatement := Tag.view_iff tag .LabeledStatement

theorem Tag.break_statement_iff (tag : Tag) :
    tag = .BreakStatement ↔ tag.view = .breakStatement := Tag.view_iff tag .BreakStatement

theorem Tag.continue_statement_iff (tag : Tag) :
    tag = .ContinueStatement ↔ tag.view = .continueStatement := Tag.view_iff tag .ContinueStatement

theorem Tag.return_statement_iff (tag : Tag) :
    tag = .ReturnStatement ↔ tag.view = .returnStatement := Tag.view_iff tag .ReturnStatement

theorem Tag.throw_statement_iff (tag : Tag) :
    tag = .ThrowStatement ↔ tag.view = .throwStatement := Tag.view_iff tag .ThrowStatement

theorem Tag.with_statement_iff (tag : Tag) :
    tag = .WithStatement ↔ tag.view = .withStatement := Tag.view_iff tag .WithStatement

theorem Tag.debugger_statement_iff (tag : Tag) :
    tag = .DebuggerStatement ↔ tag.view = .debuggerStatement := Tag.view_iff tag .DebuggerStatement

theorem Tag.while_statement_iff (tag : Tag) :
    tag = .WhileStatement ↔ tag.view = .whileStatement := Tag.view_iff tag .WhileStatement

theorem Tag.do_statement_iff (tag : Tag) :
    tag = .DoStatement ↔ tag.view = .doStatement := Tag.view_iff tag .DoStatement

theorem Tag.for_statement_iff (tag : Tag) :
    tag = .ForStatement ↔ tag.view = .forStatement := Tag.view_iff tag .ForStatement

theorem Tag.for_in_statement_iff (tag : Tag) :
    tag = .ForInStatement ↔ tag.view = .forInStatement := Tag.view_iff tag .ForInStatement

theorem Tag.for_of_statement_iff (tag : Tag) :
    tag = .ForOfStatement ↔ tag.view = .forOfStatement := Tag.view_iff tag .ForOfStatement

theorem Tag.await_keyword_iff (tag : Tag) :
    tag = .AwaitKeyword ↔ tag.view = .awaitKeyword := Tag.view_iff tag .AwaitKeyword

theorem Tag.switch_statement_iff (tag : Tag) :
    tag = .SwitchStatement ↔ tag.view = .switchStatement := Tag.view_iff tag .SwitchStatement

theorem Tag.case_block_iff (tag : Tag) :
    tag = .CaseBlock ↔ tag.view = .caseBlock := Tag.view_iff tag .CaseBlock

theorem Tag.case_clause_iff (tag : Tag) :
    tag = .CaseClause ↔ tag.view = .caseClause := Tag.view_iff tag .CaseClause

theorem Tag.default_clause_iff (tag : Tag) :
    tag = .DefaultClause ↔ tag.view = .defaultClause := Tag.view_iff tag .DefaultClause

theorem Tag.try_statement_iff (tag : Tag) :
    tag = .TryStatement ↔ tag.view = .tryStatement := Tag.view_iff tag .TryStatement

theorem Tag.catch_clause_iff (tag : Tag) :
    tag = .CatchClause ↔ tag.view = .catchClause := Tag.view_iff tag .CatchClause

theorem Tag.import_specifier_iff (tag : Tag) :
    tag = .ImportSpecifier ↔ tag.view = .importSpecifier := Tag.view_iff tag .ImportSpecifier

theorem Tag.export_specifier_iff (tag : Tag) :
    tag = .ExportSpecifier ↔ tag.view = .exportSpecifier := Tag.view_iff tag .ExportSpecifier

theorem Tag.named_imports_iff (tag : Tag) :
    tag = .NamedImports ↔ tag.view = .namedImports := Tag.view_iff tag .NamedImports

theorem Tag.named_exports_iff (tag : Tag) :
    tag = .NamedExports ↔ tag.view = .namedExports := Tag.view_iff tag .NamedExports

theorem Tag.namespace_import_iff (tag : Tag) :
    tag = .NamespaceImport ↔ tag.view = .namespaceImport := Tag.view_iff tag .NamespaceImport

theorem Tag.namespace_export_iff (tag : Tag) :
    tag = .NamespaceExport ↔ tag.view = .namespaceExport := Tag.view_iff tag .NamespaceExport

theorem Tag.import_clause_iff (tag : Tag) :
    tag = .ImportClause ↔ tag.view = .importClause := Tag.view_iff tag .ImportClause

theorem Tag.import_declaration_iff (tag : Tag) :
    tag = .ImportDeclaration ↔ tag.view = .importDeclaration := Tag.view_iff tag .ImportDeclaration

theorem Tag.import_equals_declaration_iff (tag : Tag) :
    tag = .ImportEqualsDeclaration ↔ tag.view = .importEqualsDeclaration := Tag.view_iff tag .ImportEqualsDeclaration

theorem Tag.external_module_reference_iff (tag : Tag) :
    tag = .ExternalModuleReference ↔ tag.view = .externalModuleReference := Tag.view_iff tag .ExternalModuleReference

theorem Tag.export_declaration_iff (tag : Tag) :
    tag = .ExportDeclaration ↔ tag.view = .exportDeclaration := Tag.view_iff tag .ExportDeclaration

theorem Tag.namespace_export_declaration_iff (tag : Tag) :
    tag = .NamespaceExportDeclaration ↔ tag.view = .namespaceExportDeclaration := Tag.view_iff tag .NamespaceExportDeclaration

theorem Tag.export_assignment_iff (tag : Tag) :
    tag = .ExportAssignment ↔ tag.view = .exportAssignment := Tag.view_iff tag .ExportAssignment

theorem Tag.identifier_iff (tag : Tag) :
    tag = .Identifier ↔ tag.view = .identifier := Tag.view_iff tag .Identifier

theorem Tag.private_identifier_iff (tag : Tag) :
    tag = .PrivateIdentifier ↔ tag.view = .privateIdentifier := Tag.view_iff tag .PrivateIdentifier

theorem Tag.question_dot_token_iff (tag : Tag) :
    tag = .QuestionDotToken ↔ tag.view = .questionDotToken := Tag.view_iff tag .QuestionDotToken

theorem Tag.question_token_iff (tag : Tag) :
    tag = .QuestionToken ↔ tag.view = .questionToken := Tag.view_iff tag .QuestionToken

theorem Tag.string_keyword_iff (tag : Tag) :
    tag = .StringKeyword ↔ tag.view = .stringKeyword := Tag.view_iff tag .StringKeyword

theorem Tag.void_keyword_iff (tag : Tag) :
    tag = .VoidKeyword ↔ tag.view = .voidKeyword := Tag.view_iff tag .VoidKeyword

theorem Tag.declare_keyword_iff (tag : Tag) :
    tag = .DeclareKeyword ↔ tag.view = .declareKeyword := Tag.view_iff tag .DeclareKeyword

theorem Tag.abstract_keyword_iff (tag : Tag) :
    tag = .AbstractKeyword ↔ tag.view = .abstractKeyword := Tag.view_iff tag .AbstractKeyword

theorem Tag.accessor_keyword_iff (tag : Tag) :
    tag = .AccessorKeyword ↔ tag.view = .accessorKeyword := Tag.view_iff tag .AccessorKeyword

theorem Tag.async_keyword_iff (tag : Tag) :
    tag = .AsyncKeyword ↔ tag.view = .asyncKeyword := Tag.view_iff tag .AsyncKeyword

theorem Tag.const_keyword_iff (tag : Tag) :
    tag = .ConstKeyword ↔ tag.view = .constKeyword := Tag.view_iff tag .ConstKeyword

theorem Tag.default_keyword_iff (tag : Tag) :
    tag = .DefaultKeyword ↔ tag.view = .defaultKeyword := Tag.view_iff tag .DefaultKeyword

theorem Tag.export_keyword_iff (tag : Tag) :
    tag = .ExportKeyword ↔ tag.view = .exportKeyword := Tag.view_iff tag .ExportKeyword

theorem Tag.out_keyword_iff (tag : Tag) :
    tag = .OutKeyword ↔ tag.view = .outKeyword := Tag.view_iff tag .OutKeyword

theorem Tag.override_keyword_iff (tag : Tag) :
    tag = .OverrideKeyword ↔ tag.view = .overrideKeyword := Tag.view_iff tag .OverrideKeyword

theorem Tag.private_keyword_iff (tag : Tag) :
    tag = .PrivateKeyword ↔ tag.view = .privateKeyword := Tag.view_iff tag .PrivateKeyword

theorem Tag.protected_keyword_iff (tag : Tag) :
    tag = .ProtectedKeyword ↔ tag.view = .protectedKeyword := Tag.view_iff tag .ProtectedKeyword

theorem Tag.public_keyword_iff (tag : Tag) :
    tag = .PublicKeyword ↔ tag.view = .publicKeyword := Tag.view_iff tag .PublicKeyword

theorem Tag.readonly_keyword_iff (tag : Tag) :
    tag = .ReadonlyKeyword ↔ tag.view = .readonlyKeyword := Tag.view_iff tag .ReadonlyKeyword

theorem Tag.static_keyword_iff (tag : Tag) :
    tag = .StaticKeyword ↔ tag.view = .staticKeyword := Tag.view_iff tag .StaticKeyword

theorem Tag.null_keyword_iff (tag : Tag) :
    tag = .NullKeyword ↔ tag.view = .nullKeyword := Tag.view_iff tag .NullKeyword

theorem Tag.true_keyword_iff (tag : Tag) :
    tag = .TrueKeyword ↔ tag.view = .trueKeyword := Tag.view_iff tag .TrueKeyword

theorem Tag.false_keyword_iff (tag : Tag) :
    tag = .FalseKeyword ↔ tag.view = .falseKeyword := Tag.view_iff tag .FalseKeyword

theorem Tag.this_keyword_iff (tag : Tag) :
    tag = .ThisKeyword ↔ tag.view = .thisKeyword := Tag.view_iff tag .ThisKeyword

theorem Tag.super_keyword_iff (tag : Tag) :
    tag = .SuperKeyword ↔ tag.view = .superKeyword := Tag.view_iff tag .SuperKeyword

theorem Tag.import_keyword_iff (tag : Tag) :
    tag = .ImportKeyword ↔ tag.view = .importKeyword := Tag.view_iff tag .ImportKeyword

theorem Tag.meta_property_iff (tag : Tag) :
    tag = .MetaProperty ↔ tag.view = .metaProperty := Tag.view_iff tag .MetaProperty

theorem Tag.numeric_literal_iff (tag : Tag) :
    tag = .NumericLiteral ↔ tag.view = .numericLiteral := Tag.view_iff tag .NumericLiteral

theorem Tag.big_int_literal_iff (tag : Tag) :
    tag = .BigIntLiteral ↔ tag.view = .bigIntLiteral := Tag.view_iff tag .BigIntLiteral

theorem Tag.string_literal_iff (tag : Tag) :
    tag = .StringLiteral ↔ tag.view = .stringLiteral := Tag.view_iff tag .StringLiteral

theorem Tag.regular_expression_literal_iff (tag : Tag) :
    tag = .RegularExpressionLiteral ↔ tag.view = .regularExpressionLiteral := Tag.view_iff tag .RegularExpressionLiteral

theorem Tag.no_substitution_template_literal_iff (tag : Tag) :
    tag = .NoSubstitutionTemplateLiteral ↔ tag.view = .noSubstitutionTemplateLiteral := Tag.view_iff tag .NoSubstitutionTemplateLiteral

theorem Tag.template_head_iff (tag : Tag) :
    tag = .TemplateHead ↔ tag.view = .templateHead := Tag.view_iff tag .TemplateHead

theorem Tag.template_middle_iff (tag : Tag) :
    tag = .TemplateMiddle ↔ tag.view = .templateMiddle := Tag.view_iff tag .TemplateMiddle

theorem Tag.template_tail_iff (tag : Tag) :
    tag = .TemplateTail ↔ tag.view = .templateTail := Tag.view_iff tag .TemplateTail

theorem Tag.template_expression_iff (tag : Tag) :
    tag = .TemplateExpression ↔ tag.view = .templateExpression := Tag.view_iff tag .TemplateExpression

theorem Tag.template_span_iff (tag : Tag) :
    tag = .TemplateSpan ↔ tag.view = .templateSpan := Tag.view_iff tag .TemplateSpan

theorem Tag.tagged_template_expression_iff (tag : Tag) :
    tag = .TaggedTemplateExpression ↔ tag.view = .taggedTemplateExpression := Tag.view_iff tag .TaggedTemplateExpression

theorem Tag.template_literal_type_iff (tag : Tag) :
    tag = .TemplateLiteralType ↔ tag.view = .templateLiteralType := Tag.view_iff tag .TemplateLiteralType

theorem Tag.template_literal_type_span_iff (tag : Tag) :
    tag = .TemplateLiteralTypeSpan ↔ tag.view = .templateLiteralTypeSpan := Tag.view_iff tag .TemplateLiteralTypeSpan

theorem Tag.element_access_expression_iff (tag : Tag) :
    tag = .ElementAccessExpression ↔ tag.view = .elementAccessExpression := Tag.view_iff tag .ElementAccessExpression

theorem Tag.call_expression_iff (tag : Tag) :
    tag = .CallExpression ↔ tag.view = .callExpression := Tag.view_iff tag .CallExpression

theorem Tag.new_expression_iff (tag : Tag) :
    tag = .NewExpression ↔ tag.view = .newExpression := Tag.view_iff tag .NewExpression

theorem Tag.expression_with_type_arguments_iff (tag : Tag) :
    tag = .ExpressionWithTypeArguments ↔ tag.view = .expressionWithTypeArguments := Tag.view_iff tag .ExpressionWithTypeArguments

theorem Tag.property_access_expression_iff (tag : Tag) :
    tag = .PropertyAccessExpression ↔ tag.view = .propertyAccessExpression := Tag.view_iff tag .PropertyAccessExpression

theorem Tag.non_null_expression_iff (tag : Tag) :
    tag = .NonNullExpression ↔ tag.view = .nonNullExpression := Tag.view_iff tag .NonNullExpression

theorem Tag.array_literal_expression_iff (tag : Tag) :
    tag = .ArrayLiteralExpression ↔ tag.view = .arrayLiteralExpression := Tag.view_iff tag .ArrayLiteralExpression

theorem Tag.omitted_expression_iff (tag : Tag) :
    tag = .OmittedExpression ↔ tag.view = .omittedExpression := Tag.view_iff tag .OmittedExpression

theorem Tag.type_alias_declaration_iff (tag : Tag) :
    tag = .TypeAliasDeclaration ↔ tag.view = .typeAliasDeclaration := Tag.view_iff tag .TypeAliasDeclaration

theorem Tag.tuple_type_iff (tag : Tag) :
    tag = .TupleType ↔ tag.view = .tupleType := Tag.view_iff tag .TupleType

theorem Tag.named_tuple_member_iff (tag : Tag) :
    tag = .NamedTupleMember ↔ tag.view = .namedTupleMember := Tag.view_iff tag .NamedTupleMember

theorem Tag.optional_type_iff (tag : Tag) :
    tag = .OptionalType ↔ tag.view = .optionalType := Tag.view_iff tag .OptionalType

theorem Tag.rest_type_iff (tag : Tag) :
    tag = .RestType ↔ tag.view = .restType := Tag.view_iff tag .RestType

theorem Tag.intrinsic_keyword_iff (tag : Tag) :
    tag = .IntrinsicKeyword ↔ tag.view = .intrinsicKeyword := Tag.view_iff tag .IntrinsicKeyword

theorem Tag.interface_declaration_iff (tag : Tag) :
    tag = .InterfaceDeclaration ↔ tag.view = .interfaceDeclaration := Tag.view_iff tag .InterfaceDeclaration

theorem Tag.heritage_clause_iff (tag : Tag) :
    tag = .HeritageClause ↔ tag.view = .heritageClause := Tag.view_iff tag .HeritageClause

theorem Tag.class_declaration_iff (tag : Tag) :
    tag = .ClassDeclaration ↔ tag.view = .classDeclaration := Tag.view_iff tag .ClassDeclaration

theorem Tag.class_expression_iff (tag : Tag) :
    tag = .ClassExpression ↔ tag.view = .classExpression := Tag.view_iff tag .ClassExpression

theorem Tag.class_static_block_declaration_iff (tag : Tag) :
    tag = .ClassStaticBlockDeclaration ↔ tag.view = .classStaticBlockDeclaration := Tag.view_iff tag .ClassStaticBlockDeclaration

theorem Tag.semicolon_class_element_iff (tag : Tag) :
    tag = .SemicolonClassElement ↔ tag.view = .semicolonClassElement := Tag.view_iff tag .SemicolonClassElement

theorem Tag.constructor_iff (tag : Tag) :
    tag = .Constructor ↔ tag.view = .«constructor» := Tag.view_iff tag .Constructor

theorem Tag.property_declaration_iff (tag : Tag) :
    tag = .PropertyDeclaration ↔ tag.view = .propertyDeclaration := Tag.view_iff tag .PropertyDeclaration

theorem Tag.any_keyword_iff (tag : Tag) :
    tag = .AnyKeyword ↔ tag.view = .anyKeyword := Tag.view_iff tag .AnyKeyword

theorem Tag.unknown_keyword_iff (tag : Tag) :
    tag = .UnknownKeyword ↔ tag.view = .unknownKeyword := Tag.view_iff tag .UnknownKeyword

theorem Tag.number_keyword_iff (tag : Tag) :
    tag = .NumberKeyword ↔ tag.view = .numberKeyword := Tag.view_iff tag .NumberKeyword

theorem Tag.big_int_keyword_iff (tag : Tag) :
    tag = .BigIntKeyword ↔ tag.view = .bigIntKeyword := Tag.view_iff tag .BigIntKeyword

theorem Tag.symbol_keyword_iff (tag : Tag) :
    tag = .SymbolKeyword ↔ tag.view = .symbolKeyword := Tag.view_iff tag .SymbolKeyword

theorem Tag.boolean_keyword_iff (tag : Tag) :
    tag = .BooleanKeyword ↔ tag.view = .booleanKeyword := Tag.view_iff tag .BooleanKeyword

theorem Tag.undefined_keyword_iff (tag : Tag) :
    tag = .UndefinedKeyword ↔ tag.view = .undefinedKeyword := Tag.view_iff tag .UndefinedKeyword

theorem Tag.never_keyword_iff (tag : Tag) :
    tag = .NeverKeyword ↔ tag.view = .neverKeyword := Tag.view_iff tag .NeverKeyword

theorem Tag.object_keyword_iff (tag : Tag) :
    tag = .ObjectKeyword ↔ tag.view = .objectKeyword := Tag.view_iff tag .ObjectKeyword

theorem Tag.this_type_iff (tag : Tag) :
    tag = .ThisType ↔ tag.view = .thisType := Tag.view_iff tag .ThisType

theorem Tag.literal_type_iff (tag : Tag) :
    tag = .LiteralType ↔ tag.view = .literalType := Tag.view_iff tag .LiteralType

theorem Tag.parenthesized_type_iff (tag : Tag) :
    tag = .ParenthesizedType ↔ tag.view = .parenthesizedType := Tag.view_iff tag .ParenthesizedType

theorem Tag.type_predicate_iff (tag : Tag) :
    tag = .TypePredicate ↔ tag.view = .typePredicate := Tag.view_iff tag .TypePredicate

theorem Tag.asserts_keyword_iff (tag : Tag) :
    tag = .AssertsKeyword ↔ tag.view = .assertsKeyword := Tag.view_iff tag .AssertsKeyword

theorem Tag.type_reference_iff (tag : Tag) :
    tag = .TypeReference ↔ tag.view = .typeReference := Tag.view_iff tag .TypeReference

theorem Tag.qualified_name_iff (tag : Tag) :
    tag = .QualifiedName ↔ tag.view = .qualifiedName := Tag.view_iff tag .QualifiedName

theorem Tag.type_query_iff (tag : Tag) :
    tag = .TypeQuery ↔ tag.view = .typeQuery := Tag.view_iff tag .TypeQuery

theorem Tag.import_type_iff (tag : Tag) :
    tag = .ImportType ↔ tag.view = .importType := Tag.view_iff tag .ImportType

theorem Tag.import_attribute_iff (tag : Tag) :
    tag = .ImportAttribute ↔ tag.view = .importAttribute := Tag.view_iff tag .ImportAttribute

theorem Tag.import_attributes_iff (tag : Tag) :
    tag = .ImportAttributes ↔ tag.view = .importAttributes := Tag.view_iff tag .ImportAttributes

theorem Tag.union_type_iff (tag : Tag) :
    tag = .UnionType ↔ tag.view = .unionType := Tag.view_iff tag .UnionType

theorem Tag.intersection_type_iff (tag : Tag) :
    tag = .IntersectionType ↔ tag.view = .intersectionType := Tag.view_iff tag .IntersectionType

theorem Tag.conditional_type_iff (tag : Tag) :
    tag = .ConditionalType ↔ tag.view = .conditionalType := Tag.view_iff tag .ConditionalType

theorem Tag.infer_type_iff (tag : Tag) :
    tag = .InferType ↔ tag.view = .inferType := Tag.view_iff tag .InferType

theorem Tag.type_parameter_iff (tag : Tag) :
    tag = .TypeParameter ↔ tag.view = .typeParameter := Tag.view_iff tag .TypeParameter

theorem Tag.function_type_iff (tag : Tag) :
    tag = .FunctionType ↔ tag.view = .functionType := Tag.view_iff tag .FunctionType

theorem Tag.constructor_type_iff (tag : Tag) :
    tag = .ConstructorType ↔ tag.view = .constructorType := Tag.view_iff tag .ConstructorType

theorem Tag.array_type_iff (tag : Tag) :
    tag = .ArrayType ↔ tag.view = .arrayType := Tag.view_iff tag .ArrayType

theorem Tag.indexed_access_type_iff (tag : Tag) :
    tag = .IndexedAccessType ↔ tag.view = .indexedAccessType := Tag.view_iff tag .IndexedAccessType

theorem Tag.type_operator_iff (tag : Tag) :
    tag = .TypeOperator ↔ tag.view = .typeOperator := Tag.view_iff tag .TypeOperator

theorem Tag.jsdoc_nullable_type_iff (tag : Tag) :
    tag = .JSDocNullableType ↔ tag.view = .jSDocNullableType := Tag.view_iff tag .JSDocNullableType

theorem Tag.jsdoc_non_nullable_type_iff (tag : Tag) :
    tag = .JSDocNonNullableType ↔ tag.view = .jSDocNonNullableType := Tag.view_iff tag .JSDocNonNullableType

theorem Tag.jsdoc_all_type_iff (tag : Tag) :
    tag = .JSDocAllType ↔ tag.view = .jSDocAllType := Tag.view_iff tag .JSDocAllType

theorem Tag.jsdoc_unknown_type_iff (tag : Tag) :
    tag = .JSDocUnknownType ↔ tag.view = .jSDocUnknownType := Tag.view_iff tag .JSDocUnknownType

theorem Tag.jsdoc_optional_type_iff (tag : Tag) :
    tag = .JSDocOptionalType ↔ tag.view = .jSDocOptionalType := Tag.view_iff tag .JSDocOptionalType

theorem Tag.jsdoc_variadic_type_iff (tag : Tag) :
    tag = .JSDocVariadicType ↔ tag.view = .jSDocVariadicType := Tag.view_iff tag .JSDocVariadicType

theorem Tag.jsdoc_function_type_iff (tag : Tag) :
    tag = .JSDocFunctionType ↔ tag.view = .jSDocFunctionType := Tag.view_iff tag .JSDocFunctionType

theorem Tag.jsdoc_namepath_type_iff (tag : Tag) :
    tag = .JSDocNamepathType ↔ tag.view = .jSDocNamepathType := Tag.view_iff tag .JSDocNamepathType

theorem Tag.function_declaration_iff (tag : Tag) :
    tag = .FunctionDeclaration ↔ tag.view = .functionDeclaration := Tag.view_iff tag .FunctionDeclaration

theorem Tag.function_expression_iff (tag : Tag) :
    tag = .FunctionExpression ↔ tag.view = .functionExpression := Tag.view_iff tag .FunctionExpression

theorem Tag.method_declaration_iff (tag : Tag) :
    tag = .MethodDeclaration ↔ tag.view = .methodDeclaration := Tag.view_iff tag .MethodDeclaration

theorem Tag.arrow_function_iff (tag : Tag) :
    tag = .ArrowFunction ↔ tag.view = .arrowFunction := Tag.view_iff tag .ArrowFunction

theorem Tag.equals_greater_than_token_iff (tag : Tag) :
    tag = .EqualsGreaterThanToken ↔ tag.view = .equalsGreaterThanToken := Tag.view_iff tag .EqualsGreaterThanToken

theorem Tag.parameter_iff (tag : Tag) :
    tag = .Parameter ↔ tag.view = .parameter := Tag.view_iff tag .Parameter

theorem Tag.decorator_iff (tag : Tag) :
    tag = .Decorator ↔ tag.view = .decorator := Tag.view_iff tag .Decorator

theorem Tag.call_signature_iff (tag : Tag) :
    tag = .CallSignature ↔ tag.view = .callSignature := Tag.view_iff tag .CallSignature

theorem Tag.construct_signature_iff (tag : Tag) :
    tag = .ConstructSignature ↔ tag.view = .constructSignature := Tag.view_iff tag .ConstructSignature

theorem Tag.property_signature_iff (tag : Tag) :
    tag = .PropertySignature ↔ tag.view = .propertySignature := Tag.view_iff tag .PropertySignature

theorem Tag.method_signature_iff (tag : Tag) :
    tag = .MethodSignature ↔ tag.view = .methodSignature := Tag.view_iff tag .MethodSignature

theorem Tag.index_signature_iff (tag : Tag) :
    tag = .IndexSignature ↔ tag.view = .indexSignature := Tag.view_iff tag .IndexSignature

theorem Tag.get_accessor_iff (tag : Tag) :
    tag = .GetAccessor ↔ tag.view = .getAccessor := Tag.view_iff tag .GetAccessor

theorem Tag.set_accessor_iff (tag : Tag) :
    tag = .SetAccessor ↔ tag.view = .setAccessor := Tag.view_iff tag .SetAccessor

theorem Tag.type_literal_iff (tag : Tag) :
    tag = .TypeLiteral ↔ tag.view = .typeLiteral := Tag.view_iff tag .TypeLiteral

theorem Tag.mapped_type_iff (tag : Tag) :
    tag = .MappedType ↔ tag.view = .mappedType := Tag.view_iff tag .MappedType

theorem Tag.jsx_element_iff (tag : Tag) :
    tag = .JsxElement ↔ tag.view = .jsxElement := Tag.view_iff tag .JsxElement

theorem Tag.jsx_self_closing_element_iff (tag : Tag) :
    tag = .JsxSelfClosingElement ↔ tag.view = .jsxSelfClosingElement := Tag.view_iff tag .JsxSelfClosingElement

theorem Tag.jsx_opening_element_iff (tag : Tag) :
    tag = .JsxOpeningElement ↔ tag.view = .jsxOpeningElement := Tag.view_iff tag .JsxOpeningElement

theorem Tag.jsx_closing_element_iff (tag : Tag) :
    tag = .JsxClosingElement ↔ tag.view = .jsxClosingElement := Tag.view_iff tag .JsxClosingElement

theorem Tag.jsx_attributes_iff (tag : Tag) :
    tag = .JsxAttributes ↔ tag.view = .jsxAttributes := Tag.view_iff tag .JsxAttributes

theorem Tag.jsx_text_iff (tag : Tag) :
    tag = .JsxText ↔ tag.view = .jsxText := Tag.view_iff tag .JsxText

theorem Tag.jsx_namespaced_name_iff (tag : Tag) :
    tag = .JsxNamespacedName ↔ tag.view = .jsxNamespacedName := Tag.view_iff tag .JsxNamespacedName

theorem Tag.jsx_attribute_iff (tag : Tag) :
    tag = .JsxAttribute ↔ tag.view = .jsxAttribute := Tag.view_iff tag .JsxAttribute

theorem Tag.jsx_spread_attribute_iff (tag : Tag) :
    tag = .JsxSpreadAttribute ↔ tag.view = .jsxSpreadAttribute := Tag.view_iff tag .JsxSpreadAttribute

theorem Tag.jsx_expression_iff (tag : Tag) :
    tag = .JsxExpression ↔ tag.view = .jsxExpression := Tag.view_iff tag .JsxExpression

theorem Tag.jsx_fragment_iff (tag : Tag) :
    tag = .JsxFragment ↔ tag.view = .jsxFragment := Tag.view_iff tag .JsxFragment

theorem Tag.jsx_opening_fragment_iff (tag : Tag) :
    tag = .JsxOpeningFragment ↔ tag.view = .jsxOpeningFragment := Tag.view_iff tag .JsxOpeningFragment

theorem Tag.jsx_closing_fragment_iff (tag : Tag) :
    tag = .JsxClosingFragment ↔ tag.view = .jsxClosingFragment := Tag.view_iff tag .JsxClosingFragment

theorem Tag.parenthesized_expression_iff (tag : Tag) :
    tag = .ParenthesizedExpression ↔ tag.view = .parenthesizedExpression := Tag.view_iff tag .ParenthesizedExpression

theorem Tag.binary_expression_iff (tag : Tag) :
    tag = .BinaryExpression ↔ tag.view = .binaryExpression := Tag.view_iff tag .BinaryExpression

theorem Tag.conditional_expression_iff (tag : Tag) :
    tag = .ConditionalExpression ↔ tag.view = .conditionalExpression := Tag.view_iff tag .ConditionalExpression

theorem Tag.colon_token_iff (tag : Tag) :
    tag = .ColonToken ↔ tag.view = .colonToken := Tag.view_iff tag .ColonToken

theorem Tag.prefix_unary_expression_iff (tag : Tag) :
    tag = .PrefixUnaryExpression ↔ tag.view = .prefixUnaryExpression := Tag.view_iff tag .PrefixUnaryExpression

theorem Tag.postfix_unary_expression_iff (tag : Tag) :
    tag = .PostfixUnaryExpression ↔ tag.view = .postfixUnaryExpression := Tag.view_iff tag .PostfixUnaryExpression

theorem Tag.type_assertion_expression_iff (tag : Tag) :
    tag = .TypeAssertionExpression ↔ tag.view = .typeAssertionExpression := Tag.view_iff tag .TypeAssertionExpression

theorem Tag.as_expression_iff (tag : Tag) :
    tag = .AsExpression ↔ tag.view = .asExpression := Tag.view_iff tag .AsExpression

theorem Tag.satisfies_expression_iff (tag : Tag) :
    tag = .SatisfiesExpression ↔ tag.view = .satisfiesExpression := Tag.view_iff tag .SatisfiesExpression

theorem Tag.delete_expression_iff (tag : Tag) :
    tag = .DeleteExpression ↔ tag.view = .deleteExpression := Tag.view_iff tag .DeleteExpression

theorem Tag.type_of_expression_iff (tag : Tag) :
    tag = .TypeOfExpression ↔ tag.view = .typeOfExpression := Tag.view_iff tag .TypeOfExpression

theorem Tag.void_expression_iff (tag : Tag) :
    tag = .VoidExpression ↔ tag.view = .voidExpression := Tag.view_iff tag .VoidExpression

theorem Tag.await_expression_iff (tag : Tag) :
    tag = .AwaitExpression ↔ tag.view = .awaitExpression := Tag.view_iff tag .AwaitExpression

theorem Tag.yield_expression_iff (tag : Tag) :
    tag = .YieldExpression ↔ tag.view = .yieldExpression := Tag.view_iff tag .YieldExpression

theorem Tag.spread_element_iff (tag : Tag) :
    tag = .SpreadElement ↔ tag.view = .spreadElement := Tag.view_iff tag .SpreadElement

theorem Tag.object_literal_expression_iff (tag : Tag) :
    tag = .ObjectLiteralExpression ↔ tag.view = .objectLiteralExpression := Tag.view_iff tag .ObjectLiteralExpression

theorem Tag.computed_property_name_iff (tag : Tag) :
    tag = .ComputedPropertyName ↔ tag.view = .computedPropertyName := Tag.view_iff tag .ComputedPropertyName

theorem Tag.property_assignment_iff (tag : Tag) :
    tag = .PropertyAssignment ↔ tag.view = .propertyAssignment := Tag.view_iff tag .PropertyAssignment

theorem Tag.shorthand_property_assignment_iff (tag : Tag) :
    tag = .ShorthandPropertyAssignment ↔ tag.view = .shorthandPropertyAssignment := Tag.view_iff tag .ShorthandPropertyAssignment

theorem Tag.spread_assignment_iff (tag : Tag) :
    tag = .SpreadAssignment ↔ tag.view = .spreadAssignment := Tag.view_iff tag .SpreadAssignment

theorem Tag.exclamation_token_iff (tag : Tag) :
    tag = .ExclamationToken ↔ tag.view = .exclamationToken := Tag.view_iff tag .ExclamationToken

theorem Tag.array_binding_pattern_iff (tag : Tag) :
    tag = .ArrayBindingPattern ↔ tag.view = .arrayBindingPattern := Tag.view_iff tag .ArrayBindingPattern

theorem Tag.object_binding_pattern_iff (tag : Tag) :
    tag = .ObjectBindingPattern ↔ tag.view = .objectBindingPattern := Tag.view_iff tag .ObjectBindingPattern

theorem Tag.binding_element_iff (tag : Tag) :
    tag = .BindingElement ↔ tag.view = .bindingElement := Tag.view_iff tag .BindingElement

theorem Tag.dot_dot_dot_token_iff (tag : Tag) :
    tag = .DotDotDotToken ↔ tag.view = .dotDotDotToken := Tag.view_iff tag .DotDotDotToken

theorem Tag.asterisk_asterisk_token_iff (tag : Tag) :
    tag = .AsteriskAsteriskToken ↔ tag.view = .asteriskAsteriskToken := Tag.view_iff tag .AsteriskAsteriskToken

theorem Tag.asterisk_token_iff (tag : Tag) :
    tag = .AsteriskToken ↔ tag.view = .asteriskToken := Tag.view_iff tag .AsteriskToken

theorem Tag.slash_token_iff (tag : Tag) :
    tag = .SlashToken ↔ tag.view = .slashToken := Tag.view_iff tag .SlashToken

theorem Tag.percent_token_iff (tag : Tag) :
    tag = .PercentToken ↔ tag.view = .percentToken := Tag.view_iff tag .PercentToken

theorem Tag.plus_token_iff (tag : Tag) :
    tag = .PlusToken ↔ tag.view = .plusToken := Tag.view_iff tag .PlusToken

theorem Tag.minus_token_iff (tag : Tag) :
    tag = .MinusToken ↔ tag.view = .minusToken := Tag.view_iff tag .MinusToken

theorem Tag.less_than_less_than_token_iff (tag : Tag) :
    tag = .LessThanLessThanToken ↔ tag.view = .lessThanLessThanToken := Tag.view_iff tag .LessThanLessThanToken

theorem Tag.greater_than_greater_than_token_iff (tag : Tag) :
    tag = .GreaterThanGreaterThanToken ↔ tag.view = .greaterThanGreaterThanToken := Tag.view_iff tag .GreaterThanGreaterThanToken

theorem Tag.greater_than_greater_than_greater_than_token_iff (tag : Tag) :
    tag = .GreaterThanGreaterThanGreaterThanToken ↔ tag.view = .greaterThanGreaterThanGreaterThanToken := Tag.view_iff tag .GreaterThanGreaterThanGreaterThanToken

theorem Tag.less_than_token_iff (tag : Tag) :
    tag = .LessThanToken ↔ tag.view = .lessThanToken := Tag.view_iff tag .LessThanToken

theorem Tag.greater_than_token_iff (tag : Tag) :
    tag = .GreaterThanToken ↔ tag.view = .greaterThanToken := Tag.view_iff tag .GreaterThanToken

theorem Tag.less_than_equals_token_iff (tag : Tag) :
    tag = .LessThanEqualsToken ↔ tag.view = .lessThanEqualsToken := Tag.view_iff tag .LessThanEqualsToken

theorem Tag.greater_than_equals_token_iff (tag : Tag) :
    tag = .GreaterThanEqualsToken ↔ tag.view = .greaterThanEqualsToken := Tag.view_iff tag .GreaterThanEqualsToken

theorem Tag.instance_of_keyword_iff (tag : Tag) :
    tag = .InstanceOfKeyword ↔ tag.view = .instanceOfKeyword := Tag.view_iff tag .InstanceOfKeyword

theorem Tag.in_keyword_iff (tag : Tag) :
    tag = .InKeyword ↔ tag.view = .inKeyword := Tag.view_iff tag .InKeyword

theorem Tag.equals_equals_token_iff (tag : Tag) :
    tag = .EqualsEqualsToken ↔ tag.view = .equalsEqualsToken := Tag.view_iff tag .EqualsEqualsToken

theorem Tag.exclamation_equals_token_iff (tag : Tag) :
    tag = .ExclamationEqualsToken ↔ tag.view = .exclamationEqualsToken := Tag.view_iff tag .ExclamationEqualsToken

theorem Tag.equals_equals_equals_token_iff (tag : Tag) :
    tag = .EqualsEqualsEqualsToken ↔ tag.view = .equalsEqualsEqualsToken := Tag.view_iff tag .EqualsEqualsEqualsToken

theorem Tag.exclamation_equals_equals_token_iff (tag : Tag) :
    tag = .ExclamationEqualsEqualsToken ↔ tag.view = .exclamationEqualsEqualsToken := Tag.view_iff tag .ExclamationEqualsEqualsToken

theorem Tag.ampersand_token_iff (tag : Tag) :
    tag = .AmpersandToken ↔ tag.view = .ampersandToken := Tag.view_iff tag .AmpersandToken

theorem Tag.caret_token_iff (tag : Tag) :
    tag = .CaretToken ↔ tag.view = .caretToken := Tag.view_iff tag .CaretToken

theorem Tag.bar_token_iff (tag : Tag) :
    tag = .BarToken ↔ tag.view = .barToken := Tag.view_iff tag .BarToken

theorem Tag.ampersand_ampersand_token_iff (tag : Tag) :
    tag = .AmpersandAmpersandToken ↔ tag.view = .ampersandAmpersandToken := Tag.view_iff tag .AmpersandAmpersandToken

theorem Tag.bar_bar_token_iff (tag : Tag) :
    tag = .BarBarToken ↔ tag.view = .barBarToken := Tag.view_iff tag .BarBarToken

theorem Tag.question_question_token_iff (tag : Tag) :
    tag = .QuestionQuestionToken ↔ tag.view = .questionQuestionToken := Tag.view_iff tag .QuestionQuestionToken

theorem Tag.comma_token_iff (tag : Tag) :
    tag = .CommaToken ↔ tag.view = .commaToken := Tag.view_iff tag .CommaToken

theorem Tag.equals_token_iff (tag : Tag) :
    tag = .EqualsToken ↔ tag.view = .equalsToken := Tag.view_iff tag .EqualsToken

theorem Tag.plus_equals_token_iff (tag : Tag) :
    tag = .PlusEqualsToken ↔ tag.view = .plusEqualsToken := Tag.view_iff tag .PlusEqualsToken

theorem Tag.minus_equals_token_iff (tag : Tag) :
    tag = .MinusEqualsToken ↔ tag.view = .minusEqualsToken := Tag.view_iff tag .MinusEqualsToken

theorem Tag.asterisk_equals_token_iff (tag : Tag) :
    tag = .AsteriskEqualsToken ↔ tag.view = .asteriskEqualsToken := Tag.view_iff tag .AsteriskEqualsToken

theorem Tag.asterisk_asterisk_equals_token_iff (tag : Tag) :
    tag = .AsteriskAsteriskEqualsToken ↔ tag.view = .asteriskAsteriskEqualsToken := Tag.view_iff tag .AsteriskAsteriskEqualsToken

theorem Tag.slash_equals_token_iff (tag : Tag) :
    tag = .SlashEqualsToken ↔ tag.view = .slashEqualsToken := Tag.view_iff tag .SlashEqualsToken

theorem Tag.percent_equals_token_iff (tag : Tag) :
    tag = .PercentEqualsToken ↔ tag.view = .percentEqualsToken := Tag.view_iff tag .PercentEqualsToken

theorem Tag.less_than_less_than_equals_token_iff (tag : Tag) :
    tag = .LessThanLessThanEqualsToken ↔ tag.view = .lessThanLessThanEqualsToken := Tag.view_iff tag .LessThanLessThanEqualsToken

theorem Tag.greater_than_greater_than_equals_token_iff (tag : Tag) :
    tag = .GreaterThanGreaterThanEqualsToken ↔ tag.view = .greaterThanGreaterThanEqualsToken := Tag.view_iff tag .GreaterThanGreaterThanEqualsToken

theorem Tag.greater_than_greater_than_greater_than_equals_token_iff (tag : Tag) :
    tag = .GreaterThanGreaterThanGreaterThanEqualsToken ↔ tag.view = .greaterThanGreaterThanGreaterThanEqualsToken := Tag.view_iff tag .GreaterThanGreaterThanGreaterThanEqualsToken

theorem Tag.ampersand_equals_token_iff (tag : Tag) :
    tag = .AmpersandEqualsToken ↔ tag.view = .ampersandEqualsToken := Tag.view_iff tag .AmpersandEqualsToken

theorem Tag.bar_equals_token_iff (tag : Tag) :
    tag = .BarEqualsToken ↔ tag.view = .barEqualsToken := Tag.view_iff tag .BarEqualsToken

theorem Tag.caret_equals_token_iff (tag : Tag) :
    tag = .CaretEqualsToken ↔ tag.view = .caretEqualsToken := Tag.view_iff tag .CaretEqualsToken

theorem Tag.ampersand_ampersand_equals_token_iff (tag : Tag) :
    tag = .AmpersandAmpersandEqualsToken ↔ tag.view = .ampersandAmpersandEqualsToken := Tag.view_iff tag .AmpersandAmpersandEqualsToken

theorem Tag.bar_bar_equals_token_iff (tag : Tag) :
    tag = .BarBarEqualsToken ↔ tag.view = .barBarEqualsToken := Tag.view_iff tag .BarBarEqualsToken

theorem Tag.question_question_equals_token_iff (tag : Tag) :
    tag = .QuestionQuestionEqualsToken ↔ tag.view = .questionQuestionEqualsToken := Tag.view_iff tag .QuestionQuestionEqualsToken

end seedbed_typescript.parser.full.check_view
