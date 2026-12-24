import Spec.TypeScript.Full.CheckSlots

namespace Spec.TypeScript.Full.CheckView

def roleNames : List String :=
  ["statements",
    "endOfFileToken",
    "modifiers",
    "dotDotDotToken",
    "name",
    "questionToken",
    "type",
    "initializer",
    "members",
    "escapedText",
    "expression",
    "questionDotToken",
    "typeArguments",
    "arguments",
    "tag",
    "template",
    "argumentExpression",
    "typeName",
    "isTypeOf",
    "typeParameters",
    "parameters",
    "body",
    "equalsGreaterThanToken",
    "asteriskToken",
    "exclamationToken",
    "equalsToken",
    "objectAssignmentInitializer",
    "awaitModifier",
    "statement",
    "multiLine",
    "declarationList",
    "declarations",
    "thenStatement",
    "elseStatement",
    "label",
    "condition",
    "incrementor",
    "caseBlock",
    "possiblyExhaustive",
    "clauses",
    "tryBlock",
    "catchClause",
    "finallyBlock",
    "variableDeclaration",
    "block",
    "isTypeOnly",
    "propertyName",
    "elements",
    "phaseModifier",
    "namedBindings",
    "importClause",
    "moduleSpecifier",
    "assertClause",
    "attributes",
    "moduleReference",
    "exportClause",
    "isExportEquals",
    "keywordToken",
    "text",
    "numericLiteralFlags",
    "singleQuote",
    "hasExtendedUnicodeEscape",
    "rawText",
    "templateFlags",
    "head",
    "templateSpans",
    "literal",
    "heritageClauses",
    "token",
    "types",
    "assertsModifier",
    "parameterName",
    "left",
    "right",
    "exprName",
    "argument",
    "qualifier",
    "value",
    "checkType",
    "extendsType",
    "trueType",
    "falseType",
    "typeParameter",
    "constraint",
    "default",
    "elementType",
    "objectType",
    "indexType",
    "operator",
    "postfix",
    "readonlyToken",
    "nameType",
    "openingElement",
    "children",
    "closingElement",
    "tagName",
    "properties",
    "containsOnlyTriviaWhiteSpaces",
    "namespace",
    "openingFragment",
    "closingFragment",
    "operatorToken",
    "whenTrue",
    "colonToken",
    "whenFalse",
    "flowNodeWhenFalse",
    "flowNodeWhenTrue",
    "operand"]

def roleKey (k : Nat) : Option String := roleNames[k]?

def roleIds : Kind → List Nat
  | .sourceFile => [0, 1]
  | .endOfFileToken => []
  | .expressionStatement => [10]
  | .block => [0, 29]
  | .emptyStatement => []
  | .moduleBlock => [0]
  | .moduleDeclaration => [2, 4, 21]
  | .enumDeclaration => [2, 4, 8]
  | .enumMember => [4, 7]
  | .variableStatement => [2, 30]
  | .variableDeclarationList => [31]
  | .variableDeclaration => [4, 24, 6, 7]
  | .ifStatement => [10, 32, 33]
  | .labeledStatement => [34, 28]
  | .breakStatement => [34]
  | .continueStatement => [34]
  | .returnStatement => [10]
  | .throwStatement => [10]
  | .withStatement => [10, 28]
  | .debuggerStatement => []
  | .whileStatement => [10, 28]
  | .doStatement => [28, 10]
  | .forStatement => [7, 35, 36, 28]
  | .forInStatement => [7, 10, 28]
  | .forOfStatement => [27, 7, 10, 28]
  | .awaitKeyword => []
  | .switchStatement => [10, 37, 38]
  | .caseBlock => [39]
  | .caseClause => [10, 0]
  | .defaultClause => [0]
  | .tryStatement => [40, 41, 42]
  | .catchClause => [43, 44]
  | .importSpecifier => [45, 46, 4]
  | .exportSpecifier => [45, 46, 4]
  | .namedImports => [47]
  | .namedExports => [47]
  | .namespaceImport => [4]
  | .namespaceExport => [4]
  | .importClause => [45, 48, 4, 49]
  | .importDeclaration => [2, 50, 51, 52, 53]
  | .importEqualsDeclaration => [2, 4, 45, 54]
  | .externalModuleReference => [10]
  | .exportDeclaration => [2, 45, 55, 51, 52, 53]
  | .namespaceExportDeclaration => [2, 4]
  | .exportAssignment => [2, 56, 10]
  | .identifier => [9]
  | .privateIdentifier => [9]
  | .questionDotToken => []
  | .questionToken => []
  | .stringKeyword => []
  | .voidKeyword => []
  | .declareKeyword => []
  | .abstractKeyword => []
  | .accessorKeyword => []
  | .asyncKeyword => []
  | .constKeyword => []
  | .defaultKeyword => []
  | .exportKeyword => []
  | .outKeyword => []
  | .overrideKeyword => []
  | .privateKeyword => []
  | .protectedKeyword => []
  | .publicKeyword => []
  | .readonlyKeyword => []
  | .staticKeyword => []
  | .nullKeyword => []
  | .trueKeyword => []
  | .falseKeyword => []
  | .thisKeyword => []
  | .superKeyword => []
  | .importKeyword => []
  | .metaProperty => [57, 4]
  | .numericLiteral => [58, 59]
  | .bigIntLiteral => [58]
  | .stringLiteral => [58, 60, 61]
  | .regularExpressionLiteral => [58]
  | .noSubstitutionTemplateLiteral => [58, 62, 63, 61]
  | .templateHead => [58, 62, 63, 61]
  | .templateMiddle => [58, 62, 63, 61]
  | .templateTail => [58, 62, 63, 61]
  | .templateExpression => [64, 65]
  | .templateSpan => [10, 66]
  | .taggedTemplateExpression => [14, 11, 12, 15]
  | .templateLiteralType => [64, 65]
  | .templateLiteralTypeSpan => [6, 66]
  | .elementAccessExpression => [10, 11, 16]
  | .callExpression => [10, 11, 12, 13]
  | .newExpression => [10, 12, 13]
  | .expressionWithTypeArguments => [10, 12]
  | .propertyAccessExpression => [10, 11, 4]
  | .nonNullExpression => [10]
  | .arrayLiteralExpression => [47, 29]
  | .omittedExpression => []
  | .typeAliasDeclaration => [2, 4, 19, 6]
  | .tupleType => [47]
  | .namedTupleMember => [3, 4, 5, 6]
  | .optionalType => [6]
  | .restType => [6]
  | .intrinsicKeyword => []
  | .interfaceDeclaration => [2, 4, 19, 67, 8]
  | .heritageClause => [68, 69]
  | .classDeclaration => [2, 4, 19, 67, 8]
  | .classExpression => [2, 4, 19, 67, 8]
  | .classStaticBlockDeclaration => [2, 21]
  | .semicolonClassElement => []
  | .«constructor» => [2, 19, 20, 6, 21, 12]
  | .propertyDeclaration => [2, 4, 5, 24, 6, 7]
  | .anyKeyword => []
  | .unknownKeyword => []
  | .numberKeyword => []
  | .bigIntKeyword => []
  | .symbolKeyword => []
  | .booleanKeyword => []
  | .undefinedKeyword => []
  | .neverKeyword => []
  | .objectKeyword => []
  | .thisType => []
  | .literalType => [66]
  | .parenthesizedType => [6]
  | .typePredicate => [70, 71, 6]
  | .assertsKeyword => []
  | .typeReference => [17, 12]
  | .qualifiedName => [72, 73]
  | .typeQuery => [74, 12]
  | .importType => [75, 53, 76, 12, 18]
  | .importAttribute => [4, 77]
  | .importAttributes => [68, 47, 29]
  | .unionType => [69]
  | .intersectionType => [69]
  | .conditionalType => [78, 79, 80, 81]
  | .inferType => [82]
  | .typeParameter => [2, 4, 83, 84, 10]
  | .functionType => [19, 20, 6, 2, 12]
  | .constructorType => [2, 19, 20, 6, 12]
  | .arrayType => [85]
  | .indexedAccessType => [86, 87]
  | .typeOperator => [88, 6]
  | .jSDocNullableType => [6, 89]
  | .jSDocNonNullableType => [6, 89]
  | .jSDocAllType => []
  | .jSDocUnknownType => []
  | .jSDocOptionalType => [6]
  | .jSDocVariadicType => [6]
  | .jSDocFunctionType => [20, 6, 12]
  | .jSDocNamepathType => [6]
  | .functionDeclaration => [2, 23, 4, 19, 20, 6, 21, 12]
  | .functionExpression => [2, 23, 4, 19, 20, 6, 21, 12]
  | .methodDeclaration => [2, 23, 4, 5, 24, 19, 20, 6, 21, 12]
  | .arrowFunction => [2, 19, 20, 6, 22, 21, 12]
  | .equalsGreaterThanToken => []
  | .parameter => [2, 3, 4, 5, 6, 7]
  | .decorator => [10]
  | .callSignature => [19, 20, 6, 12]
  | .constructSignature => [19, 20, 6, 12]
  | .propertySignature => [2, 4, 5, 6, 7]
  | .methodSignature => [2, 4, 5, 19, 20, 6, 12]
  | .indexSignature => [2, 20, 6, 12]
  | .getAccessor => [2, 4, 19, 20, 6, 21, 12]
  | .setAccessor => [2, 4, 19, 20, 6, 21, 12]
  | .typeLiteral => [8]
  | .mappedType => [90, 82, 91, 5, 6, 8]
  | .jsxElement => [92, 93, 94]
  | .jsxSelfClosingElement => [95, 12, 53]
  | .jsxOpeningElement => [95, 12, 53]
  | .jsxClosingElement => [95]
  | .jsxAttributes => [96]
  | .jsxText => [58, 97]
  | .jsxNamespacedName => [98, 4]
  | .jsxAttribute => [4, 7]
  | .jsxSpreadAttribute => [10]
  | .jsxExpression => [3, 10]
  | .jsxFragment => [99, 93, 100]
  | .jsxOpeningFragment => []
  | .jsxClosingFragment => []
  | .parenthesizedExpression => [10]
  | .binaryExpression => [72, 101, 73]
  | .conditionalExpression => [35, 5, 102, 103, 104, 105, 106]
  | .colonToken => []
  | .prefixUnaryExpression => [88, 107]
  | .postfixUnaryExpression => [88, 107]
  | .typeAssertionExpression => [6, 10]
  | .asExpression => [10, 6]
  | .satisfiesExpression => [10, 6]
  | .deleteExpression => [10]
  | .typeOfExpression => [10]
  | .voidExpression => [10]
  | .awaitExpression => [10]
  | .yieldExpression => [23, 10]
  | .spreadElement => [10]
  | .objectLiteralExpression => [96, 29]
  | .computedPropertyName => [10]
  | .propertyAssignment => [2, 4, 5, 24, 7]
  | .shorthandPropertyAssignment => [2, 4, 5, 24, 25, 26]
  | .spreadAssignment => [10]
  | .exclamationToken => []
  | .arrayBindingPattern => [47]
  | .objectBindingPattern => [47]
  | .bindingElement => [3, 46, 4, 7]
  | .dotDotDotToken => []
  | .asteriskAsteriskToken => []
  | .asteriskToken => []
  | .slashToken => []
  | .percentToken => []
  | .plusToken => []
  | .minusToken => []
  | .lessThanLessThanToken => []
  | .greaterThanGreaterThanToken => []
  | .greaterThanGreaterThanGreaterThanToken => []
  | .lessThanToken => []
  | .greaterThanToken => []
  | .lessThanEqualsToken => []
  | .greaterThanEqualsToken => []
  | .instanceOfKeyword => []
  | .inKeyword => []
  | .equalsEqualsToken => []
  | .exclamationEqualsToken => []
  | .equalsEqualsEqualsToken => []
  | .exclamationEqualsEqualsToken => []
  | .ampersandToken => []
  | .caretToken => []
  | .barToken => []
  | .ampersandAmpersandToken => []
  | .barBarToken => []
  | .questionQuestionToken => []
  | .commaToken => []
  | .equalsToken => []
  | .plusEqualsToken => []
  | .minusEqualsToken => []
  | .asteriskEqualsToken => []
  | .asteriskAsteriskEqualsToken => []
  | .slashEqualsToken => []
  | .percentEqualsToken => []
  | .lessThanLessThanEqualsToken => []
  | .greaterThanGreaterThanEqualsToken => []
  | .greaterThanGreaterThanGreaterThanEqualsToken => []
  | .ampersandEqualsToken => []
  | .barEqualsToken => []
  | .caretEqualsToken => []
  | .ampersandAmpersandEqualsToken => []
  | .barBarEqualsToken => []
  | .questionQuestionEqualsToken => []

theorem unique_roles : roleNames.Nodup := by decide +kernel

theorem layout_roles (k : Kind) :
    (roleIds k).mapM roleKey = some (k.layout.map Slot.name) := by
  cases k <;> rfl

end Spec.TypeScript.Full.CheckView
