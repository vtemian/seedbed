import Spec.TypeScript.Tree

namespace Spec.TypeScript.Full

open Initial (Items)

inductive Derived where
  | identifier | spelling | number | numericFlags | bigint | string | absent
  | templateText | templateRaw | templateFlags | templateExtended
  | attributesAlias
  deriving DecidableEq, Repr

inductive Slot where
  | child (name : String)
  | optional (name : String)
  | many (name : String)
  | optionalMany (name : String)
  | token (name : String) (choices : List TokenKind)
  | optionalToken (name : String) (choices : List TokenKind)
  | flag (name : String)
  | derived (name : String) (value : Derived)
  deriving DecidableEq, Repr

inductive Fields (α : Type) : List Slot → Type where
  | nil : Fields α []
  | child {name tail} (v : α) (rest : Fields α tail) : Fields α (.child name :: tail)
  | optional {name tail} (v : Option α) (rest : Fields α tail) : Fields α (.optional name :: tail)
  | many {name tail} (v : Items α) (rest : Fields α tail) : Fields α (.many name :: tail)
  | optionalMany {name tail} (v : Option (Items α)) (rest : Fields α tail) :
      Fields α (.optionalMany name :: tail)
  | token {name choices tail} (v : TokenKind) (h : v ∈ choices) (rest : Fields α tail) :
      Fields α (.token name choices :: tail)
  | optionalToken {name choices tail} (v : Option TokenKind) (h : ∀ t ∈ v, t ∈ choices)
      (rest : Fields α tail) : Fields α (.optionalToken name choices :: tail)
  | flag {name tail} (v : Bool) (rest : Fields α tail) : Fields α (.flag name :: tail)
  | derived {name value tail} (rest : Fields α tail) : Fields α (.derived name value :: tail)

inductive Kind where
  | sourceFile | endOfFileToken | expressionStatement
  | block | emptyStatement | moduleBlock | moduleDeclaration | enumDeclaration | enumMember
  | variableStatement | variableDeclarationList | variableDeclaration
  | ifStatement | labeledStatement | breakStatement | continueStatement | returnStatement
  | throwStatement | withStatement | debuggerStatement | whileStatement | doStatement
  | forStatement | forInStatement | forOfStatement | awaitKeyword
  | switchStatement | caseBlock | caseClause | defaultClause | tryStatement | catchClause
  | importSpecifier | exportSpecifier | namedImports | namedExports | namespaceImport | namespaceExport
  | importClause | importDeclaration | importEqualsDeclaration | externalModuleReference
  | exportDeclaration | namespaceExportDeclaration | exportAssignment
  | identifier | privateIdentifier
  | questionDotToken | questionToken | stringKeyword | voidKeyword | declareKeyword
  | abstractKeyword | accessorKeyword | asyncKeyword | constKeyword | defaultKeyword | exportKeyword
  | outKeyword | overrideKeyword | privateKeyword | protectedKeyword | publicKeyword
  | readonlyKeyword | staticKeyword
  | nullKeyword | trueKeyword | falseKeyword
  | thisKeyword | superKeyword | importKeyword | metaProperty
  | numericLiteral | bigIntLiteral | stringLiteral | regularExpressionLiteral
  | noSubstitutionTemplateLiteral | templateHead | templateMiddle | templateTail
  | templateExpression | templateSpan | taggedTemplateExpression
  | templateLiteralType | templateLiteralTypeSpan
  | elementAccessExpression | callExpression | newExpression | expressionWithTypeArguments
  | propertyAccessExpression | nonNullExpression | arrayLiteralExpression | omittedExpression
  | typeAliasDeclaration | tupleType | namedTupleMember | optionalType | restType
  | intrinsicKeyword | interfaceDeclaration | heritageClause
  | classDeclaration | classExpression | classStaticBlockDeclaration | semicolonClassElement
  | «constructor» | propertyDeclaration
  | anyKeyword | unknownKeyword | numberKeyword | bigIntKeyword | symbolKeyword
  | booleanKeyword | undefinedKeyword | neverKeyword | objectKeyword
  | thisType | literalType | parenthesizedType | typePredicate | assertsKeyword
  | typeReference | qualifiedName | typeQuery
  | importType | importAttribute | importAttributes
  | unionType | intersectionType
  | conditionalType | inferType | typeParameter | functionType | constructorType
  | arrayType | indexedAccessType | typeOperator
  | jSDocNullableType | jSDocNonNullableType | jSDocAllType | jSDocUnknownType
  | jSDocOptionalType | jSDocVariadicType | jSDocFunctionType | jSDocNamepathType
  | functionDeclaration | functionExpression | methodDeclaration | arrowFunction | equalsGreaterThanToken
  | parameter | decorator | callSignature | constructSignature
  | propertySignature | methodSignature | indexSignature
  | getAccessor | setAccessor | typeLiteral | mappedType
  | jsxElement | jsxSelfClosingElement | jsxOpeningElement | jsxClosingElement | jsxAttributes | jsxText
  | jsxNamespacedName | jsxAttribute | jsxSpreadAttribute | jsxExpression
  | jsxFragment | jsxOpeningFragment | jsxClosingFragment
  | parenthesizedExpression | binaryExpression | conditionalExpression | colonToken
  | prefixUnaryExpression | postfixUnaryExpression | typeAssertionExpression
  | asExpression | satisfiesExpression
  | deleteExpression | typeOfExpression | voidExpression | awaitExpression
  | yieldExpression | spreadElement
  | objectLiteralExpression | computedPropertyName | propertyAssignment
  | shorthandPropertyAssignment | spreadAssignment | exclamationToken
  | arrayBindingPattern | objectBindingPattern | bindingElement | dotDotDotToken
  | asteriskAsteriskToken | asteriskToken | slashToken | percentToken | plusToken | minusToken
  | lessThanLessThanToken | greaterThanGreaterThanToken | greaterThanGreaterThanGreaterThanToken
  | lessThanToken | greaterThanToken | lessThanEqualsToken | greaterThanEqualsToken
  | instanceOfKeyword | inKeyword | equalsEqualsToken | exclamationEqualsToken
  | equalsEqualsEqualsToken | exclamationEqualsEqualsToken
  | ampersandToken | caretToken | barToken
  | ampersandAmpersandToken | barBarToken | questionQuestionToken | commaToken
  | equalsToken | plusEqualsToken | minusEqualsToken | asteriskEqualsToken
  | asteriskAsteriskEqualsToken | slashEqualsToken | percentEqualsToken
  | lessThanLessThanEqualsToken | greaterThanGreaterThanEqualsToken
  | greaterThanGreaterThanGreaterThanEqualsToken
  | ampersandEqualsToken | barEqualsToken | caretEqualsToken
  | ampersandAmpersandEqualsToken | barBarEqualsToken | questionQuestionEqualsToken
  deriving DecidableEq, Repr

def Kind.layout : Kind → List Slot
  | .sourceFile => [.many "statements", .child "endOfFileToken"]
  | .block => [.many "statements", .flag "multiLine"]
  | .emptyStatement | .debuggerStatement | .awaitKeyword => []
  | .variableStatement => [.optionalMany "modifiers", .child "declarationList"]
  | .variableDeclarationList => [.many "declarations"]
  | .variableDeclaration =>
    [.child "name", .optional "exclamationToken", .optional "type", .optional "initializer"]
  | .ifStatement => [.child "expression", .child "thenStatement", .optional "elseStatement"]
  | .labeledStatement => [.child "label", .child "statement"]
  | .breakStatement | .continueStatement => [.optional "label"]
  | .returnStatement => [.optional "expression"]
  | .throwStatement => [.child "expression"]
  | .withStatement | .whileStatement => [.child "expression", .child "statement"]
  | .doStatement => [.child "statement", .child "expression"]
  | .forStatement =>
    [.optional "initializer", .optional "condition", .optional "incrementor", .child "statement"]
  | .forInStatement => [.child "initializer", .child "expression", .child "statement"]
  | .forOfStatement =>
    [.optional "awaitModifier", .child "initializer", .child "expression", .child "statement"]
  | .switchStatement => [.child "expression", .child "caseBlock", .flag "possiblyExhaustive"]
  | .caseBlock => [.many "clauses"]
  | .caseClause => [.child "expression", .many "statements"]
  | .defaultClause => [.many "statements"]
  | .tryStatement => [.child "tryBlock", .optional "catchClause", .optional "finallyBlock"]
  | .catchClause => [.optional "variableDeclaration", .child "block"]
  | .moduleBlock => [.many "statements"]
  | .moduleDeclaration => [.optionalMany "modifiers", .child "name", .optional "body"]
  | .enumDeclaration => [.optionalMany "modifiers", .child "name", .many "members"]
  | .enumMember => [.child "name", .optional "initializer"]
  | .importSpecifier | .exportSpecifier =>
    [.flag "isTypeOnly", .optional "propertyName", .child "name"]
  | .namedImports | .namedExports => [.many "elements"]
  | .namespaceImport | .namespaceExport => [.child "name"]
  | .importClause =>
    [.flag "isTypeOnly", .optionalToken "phaseModifier" [.kwType, .kwDefer],
     .optional "name", .optional "namedBindings"]
  | .importDeclaration =>
    [.optionalMany "modifiers", .optional "importClause", .child "moduleSpecifier",
     .derived "assertClause" .attributesAlias, .optional "attributes"]
  | .importEqualsDeclaration =>
    [.optionalMany "modifiers", .child "name", .flag "isTypeOnly", .child "moduleReference"]
  | .externalModuleReference => [.child "expression"]
  | .exportDeclaration =>
    [.optionalMany "modifiers", .flag "isTypeOnly", .optional "exportClause", .optional "moduleSpecifier",
     .derived "assertClause" .attributesAlias, .optional "attributes"]
  | .namespaceExportDeclaration => [.optionalMany "modifiers", .child "name"]
  | .exportAssignment => [.optionalMany "modifiers", .flag "isExportEquals", .child "expression"]
  | .expressionStatement | .nonNullExpression | .parenthesizedExpression | .spreadElement
  | .computedPropertyName | .spreadAssignment | .decorator
  | .deleteExpression | .typeOfExpression | .voidExpression | .awaitExpression => [.child "expression"]
  | .yieldExpression => [.optional "asteriskToken", .optional "expression"]
  | .typeAssertionExpression => [.child "type", .child "expression"]
  | .asExpression | .satisfiesExpression => [.child "expression", .child "type"]
  | .binaryExpression => [.child "left", .child "operatorToken", .child "right"]
  | .prefixUnaryExpression =>
    [.token "operator" [.increment, .decrement, .plus, .minus, .tilde, .bang], .child "operand"]
  | .postfixUnaryExpression => [.token "operator" [.increment, .decrement], .child "operand"]
  | .conditionalExpression =>
    [.child "condition", .child "questionToken", .child "whenTrue", .child "colonToken",
     .child "whenFalse", .derived "flowNodeWhenFalse" .absent, .derived "flowNodeWhenTrue" .absent]
  | .identifier | .privateIdentifier => [.derived "escapedText" .identifier]
  | .colonToken
  | .asteriskAsteriskToken | .asteriskToken | .slashToken | .percentToken | .plusToken | .minusToken
  | .lessThanLessThanToken | .greaterThanGreaterThanToken | .greaterThanGreaterThanGreaterThanToken
  | .lessThanToken | .greaterThanToken | .lessThanEqualsToken | .greaterThanEqualsToken
  | .instanceOfKeyword | .inKeyword | .equalsEqualsToken | .exclamationEqualsToken
  | .equalsEqualsEqualsToken | .exclamationEqualsEqualsToken
  | .ampersandToken | .caretToken | .barToken
  | .ampersandAmpersandToken | .barBarToken | .questionQuestionToken | .commaToken
  | .equalsToken | .plusEqualsToken | .minusEqualsToken | .asteriskEqualsToken
  | .asteriskAsteriskEqualsToken | .slashEqualsToken | .percentEqualsToken
  | .lessThanLessThanEqualsToken | .greaterThanGreaterThanEqualsToken
  | .greaterThanGreaterThanGreaterThanEqualsToken
  | .ampersandEqualsToken | .barEqualsToken | .caretEqualsToken
  | .ampersandAmpersandEqualsToken | .barBarEqualsToken | .questionQuestionEqualsToken => []
  | .endOfFileToken | .questionDotToken | .questionToken | .stringKeyword | .voidKeyword
  | .abstractKeyword | .accessorKeyword | .asyncKeyword | .constKeyword | .defaultKeyword | .exportKeyword
  | .outKeyword | .overrideKeyword | .privateKeyword | .protectedKeyword | .publicKeyword
  | .readonlyKeyword | .staticKeyword
  | .anyKeyword | .unknownKeyword | .numberKeyword | .bigIntKeyword | .symbolKeyword
  | .booleanKeyword | .undefinedKeyword | .neverKeyword | .objectKeyword | .thisType
  | .jSDocAllType | .jSDocUnknownType | .assertsKeyword | .intrinsicKeyword
  | .nullKeyword | .trueKeyword | .falseKeyword
  | .thisKeyword | .superKeyword | .importKeyword
  | .declareKeyword | .omittedExpression | .exclamationToken | .dotDotDotToken => []
  | .literalType => [.child "literal"]
  | .parenthesizedType | .optionalType | .restType => [.child "type"]
  | .typeReference => [.child "typeName", .optionalMany "typeArguments"]
  | .typeQuery => [.child "exprName", .optionalMany "typeArguments"]
  | .importType =>
    [.child "argument", .optional "attributes", .optional "qualifier",
     .optionalMany "typeArguments", .flag "isTypeOf"]
  | .typePredicate => [.optional "assertsModifier", .child "parameterName", .optional "type"]
  | .unionType | .intersectionType => [.many "types"]
  | .conditionalType => [.child "checkType", .child "extendsType", .child "trueType", .child "falseType"]
  | .inferType => [.child "typeParameter"]
  | .typeParameter =>
    [.optionalMany "modifiers", .child "name", .optional "constraint", .optional "default", .optional "expression"]
  | .functionType =>
    [.optionalMany "typeParameters", .many "parameters", .child "type",
     .derived "modifiers" .absent, .derived "typeArguments" .absent]
  | .constructorType =>
    [.optionalMany "modifiers", .optionalMany "typeParameters", .many "parameters",
     .child "type", .derived "typeArguments" .absent]
  | .callSignature | .constructSignature =>
    [.optionalMany "typeParameters", .many "parameters", .optional "type", .derived "typeArguments" .absent]
  | .typeLiteral => [.many "members"]
  | .mappedType =>
    [.optional "readonlyToken", .child "typeParameter", .optional "nameType",
     .optional "questionToken", .optional "type", .many "members"]
  | .indexSignature =>
    [.optionalMany "modifiers", .many "parameters", .optional "type", .derived "typeArguments" .absent]
  | .getAccessor | .setAccessor =>
    [.optionalMany "modifiers", .child "name", .optionalMany "typeParameters", .many "parameters",
     .optional "type", .optional "body", .derived "typeArguments" .absent]
  | .propertySignature =>
    [.optionalMany "modifiers", .child "name", .optional "questionToken", .optional "type",
     .optional "initializer"]
  | .methodSignature =>
    [.optionalMany "modifiers", .child "name", .optional "questionToken", .optionalMany "typeParameters",
     .many "parameters", .optional "type", .derived "typeArguments" .absent]
  | .arrayType => [.child "elementType"]
  | .indexedAccessType => [.child "objectType", .child "indexType"]
  | .jSDocNullableType | .jSDocNonNullableType => [.child "type", .flag "postfix"]
  | .jSDocOptionalType | .jSDocVariadicType => [.child "type"]
  | .jSDocNamepathType => [.derived "type" .absent]
  | .jSDocFunctionType =>
    [.many "parameters", .optional "type", .derived "typeArguments" .absent]
  | .typeOperator => [.token "operator" [.kwKeyof, .kwUnique, .kwReadonly], .child "type"]
  | .qualifiedName => [.child "left", .child "right"]
  | .metaProperty => [.token "keywordToken" [.kwNew, .kwImport], .child "name"]
  | .numericLiteral => [.derived "text" .number, .derived "numericLiteralFlags" .numericFlags]
  | .bigIntLiteral => [.derived "text" .bigint]
  | .stringLiteral =>
    [.derived "text" .string, .derived "singleQuote" .absent, .flag "hasExtendedUnicodeEscape"]
  | .regularExpressionLiteral => [.derived "text" .spelling]
  | .noSubstitutionTemplateLiteral | .templateHead | .templateMiddle | .templateTail =>
    [.derived "text" .templateText, .derived "rawText" .templateRaw,
     .derived "templateFlags" .templateFlags, .derived "hasExtendedUnicodeEscape" .templateExtended]
  | .templateExpression | .templateLiteralType => [.child "head", .many "templateSpans"]
  | .templateSpan => [.child "expression", .child "literal"]
  | .templateLiteralTypeSpan => [.child "type", .child "literal"]
  | .taggedTemplateExpression =>
    [.child "tag", .optional "questionDotToken", .optionalMany "typeArguments", .child "template"]
  | .propertyAccessExpression => [.child "expression", .optional "questionDotToken", .child "name"]
  | .elementAccessExpression =>
    [.child "expression", .optional "questionDotToken", .child "argumentExpression"]
  | .callExpression =>
    [.child "expression", .optional "questionDotToken", .optionalMany "typeArguments", .many "arguments"]
  | .newExpression =>
    [.child "expression", .optionalMany "typeArguments", .optionalMany "arguments"]
  | .expressionWithTypeArguments => [.child "expression", .optionalMany "typeArguments"]
  | .arrayLiteralExpression => [.many "elements", .flag "multiLine"]
  | .objectLiteralExpression => [.many "properties", .flag "multiLine"]
  | .importAttribute => [.child "name", .child "value"]
  | .importAttributes => [.token "token" [.kwWith, .kwAssert], .many "elements", .flag "multiLine"]
  | .propertyAssignment =>
    [.optionalMany "modifiers", .child "name", .optional "questionToken", .optional "exclamationToken",
     .child "initializer"]
  | .shorthandPropertyAssignment =>
    [.optionalMany "modifiers", .child "name", .optional "questionToken", .optional "exclamationToken",
     .optional "equalsToken", .optional "objectAssignmentInitializer"]
  | .typeAliasDeclaration =>
    [.optionalMany "modifiers", .child "name", .optionalMany "typeParameters", .child "type"]
  | .classDeclaration | .classExpression =>
    [.optionalMany "modifiers", .optional "name", .optionalMany "typeParameters",
     .optionalMany "heritageClauses", .many "members"]
  | .classStaticBlockDeclaration => [.optionalMany "modifiers", .child "body"]
  | .semicolonClassElement => []
  | .«constructor» =>
    [.optionalMany "modifiers", .optionalMany "typeParameters", .many "parameters", .optional "type",
     .optional "body", .derived "typeArguments" .absent]
  | .propertyDeclaration =>
    [.optionalMany "modifiers", .child "name", .optional "questionToken", .optional "exclamationToken",
     .optional "type", .optional "initializer"]
  | .interfaceDeclaration =>
    [.optionalMany "modifiers", .child "name", .optionalMany "typeParameters",
     .optionalMany "heritageClauses", .many "members"]
  | .heritageClause => [.token "token" [.kwExtends, .kwImplements], .many "types"]
  | .tupleType | .arrayBindingPattern | .objectBindingPattern => [.many "elements"]
  | .bindingElement =>
    [.optional "dotDotDotToken", .optional "propertyName", .child "name", .optional "initializer"]
  | .namedTupleMember =>
    [.optional "dotDotDotToken", .child "name", .optional "questionToken", .child "type"]
  | .functionDeclaration =>
    [.optionalMany "modifiers", .optional "asteriskToken", .optional "name",
     .optionalMany "typeParameters", .many "parameters", .optional "type", .optional "body",
     .optionalMany "typeArguments"]
  | .functionExpression =>
    [.optionalMany "modifiers", .optional "asteriskToken", .optional "name",
     .optionalMany "typeParameters", .many "parameters", .optional "type", .child "body",
     .derived "typeArguments" .absent]
  | .methodDeclaration =>
    [.optionalMany "modifiers", .optional "asteriskToken", .child "name", .optional "questionToken",
     .optional "exclamationToken", .optionalMany "typeParameters", .many "parameters", .optional "type",
     .optional "body", .derived "typeArguments" .absent]
  | .arrowFunction =>
    [.optionalMany "modifiers", .optionalMany "typeParameters", .many "parameters", .optional "type",
     .child "equalsGreaterThanToken", .child "body", .derived "typeArguments" .absent]
  | .equalsGreaterThanToken => []
  | .parameter =>
    [.optionalMany "modifiers", .optional "dotDotDotToken", .optional "name",
     .optional "questionToken", .optional "type", .optional "initializer"]
  | .jsxElement => [.child "openingElement", .many "children", .child "closingElement"]
  | .jsxSelfClosingElement | .jsxOpeningElement =>
    [.child "tagName", .optionalMany "typeArguments", .child "attributes"]
  | .jsxClosingElement => [.child "tagName"]
  | .jsxNamespacedName => [.child "namespace", .child "name"]
  | .jsxAttribute => [.child "name", .optional "initializer"]
  | .jsxSpreadAttribute => [.child "expression"]
  | .jsxExpression => [.optional "dotDotDotToken", .optional "expression"]
  | .jsxFragment => [.child "openingFragment", .many "children", .child "closingFragment"]
  | .jsxOpeningFragment | .jsxClosingFragment => []
  | .jsxAttributes => [.many "properties"]
  | .jsxText => [.derived "text" .spelling, .flag "containsOnlyTriviaWhiteSpaces"]

inductive DeclarationKind where
  | var | letBinding | const | usingResource | awaitUsing
  deriving DecidableEq, Repr

structure Flags where
  ambient : Bool := false
  optionalChain : Bool := false
  disallowIn : Bool := false
  yieldContext : Bool := false
  decorator : Bool := false
  awaitContext : Bool := false
  disallowConditionalTypes : Bool := false
  inWithStatement : Bool := false
  possiblyContainsDynamicImport : Bool := false
  possiblyContainsImportMeta : Bool := false
  namespaceKeyword : Bool := false
  nestedNamespace : Bool := false
  globalAugmentation : Bool := false
  declarationKind : Option DeclarationKind := none
  missingDeclarations : Bool := false
  deriving DecidableEq, Repr

def Flags.ofContext (ctx : Initial.Context) : Flags :=
  { ambient := ctx.flags.ambient
    disallowIn := !ctx.flags.allowIn
    yieldContext := ctx.flags.yieldContext
    decorator := ctx.flags.decorator
    awaitContext := ctx.flags.awaitContext
    disallowConditionalTypes := !ctx.flags.allowConditionalType
    inWithStatement := ctx.flags.inWithStatement }

theorem Flags.ofContext_file (kind : FileKind) (externalModule : Bool) :
    ofContext (.forFile kind externalModule) = { ambient := kind.ambient } := rfl

theorem Flags.ofContext_type (ctx : Initial.Context) :
    ofContext (ctx.enter .type) =
      { ofContext ctx with yieldContext := false, awaitContext := false } := rfl

theorem Flags.ofContext_strict (ctx : Initial.Context) :
    ofContext (ctx.enter .strict) = ofContext ctx := rfl

theorem Flags.ofContext_withStatement (ctx : Initial.Context) :
    ofContext (ctx.enter .withStatement) = { ofContext ctx with inWithStatement := true } := rfl

inductive Node where
  | mk (span : Span) (kind : Kind) (fields : Fields Node kind.layout) (flags : Flags)

def Node.inContext (ctx : Initial.Context) (span : Span) (kind : Kind)
    (fields : Fields Node kind.layout) : Node :=
  .mk span kind fields (.ofContext ctx)

def Node.span : Node → Span
  | .mk s _ _ _ => s

def Node.kind : Node → Kind
  | .mk _ k _ _ => k

def Node.flags : Node → Flags
  | .mk _ _ _ f => f

def Slot.name : Slot → String
  | .child n | .optional n | .many n | .optionalMany n | .token n _ | .optionalToken n _
  | .flag n | .derived n _ => n

theorem Kind.distinct (k : Kind) : (k.layout.map Slot.name).Nodup := by
  cases k <;> decide +kernel

def Kind.fieldKeys : Kind → List String
  | .classStaticBlockDeclaration => ["body", "modifiers"]
  | .«constructor» => ["modifiers", "parameters", "body", "typeParameters", "type", "typeArguments"]
  | .namespaceExportDeclaration => ["name", "modifiers"]
  | .yieldExpression => ["expression", "asteriskToken"]
  | .typeAssertionExpression => ["expression", "type"]
  | .taggedTemplateExpression => ["tag", "typeArguments", "template", "questionDotToken"]
  | .propertyAssignment => ["name", "initializer", "modifiers", "questionToken", "exclamationToken"]
  | .propertySignature => ["modifiers", "name", "type", "questionToken", "initializer"]
  | .getAccessor => ["modifiers", "name", "parameters", "type", "body", "typeArguments", "typeParameters"]
  | .setAccessor => ["modifiers", "name", "parameters", "body", "typeArguments", "typeParameters", "type"]
  | .shorthandPropertyAssignment =>
    ["name", "objectAssignmentInitializer", "equalsToken", "modifiers", "questionToken", "exclamationToken"]
  | k => k.layout.map Slot.name

theorem Kind.fieldKeys_perm (k : Kind) : k.fieldKeys.Perm (k.layout.map Slot.name) := by
  cases k <;> first | exact .refl _ | decide +kernel

open Lean in
private def names : Nat × List String := by
  run_tac
    let info ← getConstInfoInduct ``Kind
    Elab.Tactic.closeMainGoal `names (toExpr (info.ctors.length, info.ctors.map (·.getString!.capitalize)))

private theorem names_length : names.2.length = names.1 := by decide +kernel

private theorem Kind.index_lt (k : Kind) : k.ctorIdx < names.1 := by cases k <;> decide

def Kind.name (k : Kind) : String :=
  names.2[k.ctorIdx]'(by rw [names_length]; exact k.index_lt)

def kinds : List Kind := (List.range names.1).map Kind.ofNat

theorem kinds_complete (k : Kind) : k ∈ kinds :=
  List.mem_map.mpr ⟨k.ctorIdx, List.mem_range.mpr k.index_lt, Kind.ofNat_ctorIdx k⟩

theorem kinds_distinct : (kinds.map Kind.name).Nodup := by decide +kernel

end Spec.TypeScript.Full
