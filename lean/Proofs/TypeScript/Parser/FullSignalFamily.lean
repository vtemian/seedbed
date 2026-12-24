import Proofs.TypeScript.Parser.FullSignalFacts
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_module

open Spec.TypeScript
open Spec.TypeScript.Full.FileSignal hiding Flow Row Tag inspect select

inductive Family where
  | leaf | plain | typed | unusual | statement | function | call | binding | modified

def family : full.Kind → Family
  | .Identifier | .PrivateIdentifier | .ThisKeyword | .IntrinsicKeyword |
    .ThisType | .AssertsKeyword | .MissingTypeReference |
    .JsDocFunctionReference | .AsyncKeyword | .KeywordType .. | .Modifier .. |
    .SuperKeyword | .NullKeyword | .TrueKeyword | .FalseKeyword |
    .NoSubstitutionTemplateLiteral | .TemplateHead | .TemplateMiddle |
    .TemplateTail | .NumericLiteral | .BigIntLiteral | .StringLiteral .. |
    .RegularExpressionLiteral | .EmptyStatement | .DebuggerStatement |
    .EqualsGreaterThanToken | .SemicolonClassElement | .OmittedExpression |
    .DotDotDotToken | .ExclamationToken | .QuestionToken | .ColonToken |
    .ReadonlyKeyword | .PlusToken | .MinusToken | .JsDocAllType |
    .JsDocUnknownType | .JsDocNamepathType | .Operator .. | .ImportKeyword |
    .JsxOpeningFragment | .JsxClosingFragment | .QuestionDotToken |
    .JsxText .. => .leaf
  | .ImportType .. | .MappedType .. | .TypePredicate .. |
    .JsDocVariadicType .. | .JsDocOptionalType .. |
    .JsDocFunctionType .. | .TypeReference .. | .TypeQuery .. |
    .TypeOperator .. | .TemplateLiteralType .. | .TemplateLiteralTypeSpan .. |
    .LiteralType .. | .ArrayType .. | .IndexedAccessType .. |
    .JsDocNullableType .. | .OptionalType .. | .RestType .. |
    .NamedTupleMember .. | .JsDocNonNullableType .. | .InferType .. |
    .ConditionalType .. | .IndexSignature .. | .CallSignature .. |
    .ConstructSignature .. | .FunctionType .. | .ConstructorType .. |
    .TupleType .. | .IntersectionType .. | .UnionType .. | .TypeLiteral .. |
    .MethodSignature .. | .PropertySignature .. | .ParenthesizedType .. |
    .ImportSpecifier .. | .ExportSpecifier .. | .NamedImports .. |
    .NamedExports .. | .ImportClause .. | .NamespaceImport .. |
    .NamespaceExport .. | .NamespaceExportDeclaration .. | .TypeParameter .. => .typed
  | .TypeOfImport .. | .PrefixUnaryExpression .. | .PostfixUnaryExpression .. |
    .LoopDeclarations .. | .MetaProperty .. | .ImportEqualsDeclaration .. => .unusual
  | .EnumDeclaration .. | .IfStatement .. | .ForStatement .. |
    .ForInStatement .. | .ForOfStatement .. | .TryStatement .. |
    .BinaryExpression .. | .ConditionalExpression .. |
    .TypeAliasDeclaration .. | .VariableStatement .. | .VariableDeclaration .. |
    .BindingElement .. | .InterfaceDeclaration .. | .ClassDeclaration .. |
    .ClassExpression .. | .ExportAssignment .. | .ExportDeclaration .. |
    .ExternalModuleReference .. | .ImportDeclaration .. | .JsxElement .. |
    .JsxFragment .. | .JsxOpeningElement .. | .JsxSelfClosingElement .. |
    .ModuleDeclaration .. | .PropertyDeclaration .. => .statement
  | .SimpleArrow .. | .ParenArrow .. | .GetAccessor .. | .SetAccessor .. |
    .FunctionDeclaration .. | .FunctionExpression .. | .PropertyAssignment .. |
    .ShorthandPropertyAssignment .. | .ValueGetter .. | .ValueSetter .. |
    .MethodDeclaration .. | .Constructor .. => .function
  | .Optional .. | .CallExpression .. | .TaggedTemplateExpression .. |
    .NewExpression .. => .call
  | .SingleParameter .. | .ThisParameter .. | .JsDocParameter .. | .Parameter .. |
    .ModifiedParameter .. => .binding
  | .ModifiedTypeMember .. | .ModifiedClassMember .. | .ModifiedDeclaration .. => .modified
  | _ => .plain

theorem row_method (a : Bool) (out : full.Table) (x : Flow) (k : Tag) (b p : Bool) :
    (pureRow (if b then x else freeze x) a k p b false).view out =
      ⟨{ x.view out with possible := b && (x.view out).possible },
        .empty, k.view, a, p, b, false⟩ := by
  cases b <;> rfl

theorem row_body (a : Bool) (x : Flow) (k : Tag) (b : Bool) :
    { pureRow (if b then x else freeze x) a .Plain true b false with
      tag := k, passes := false } = pureRow (if b then x else freeze x) a k false b false := rfl

theorem row_constructor (a : Bool) (x : Flow) (b : Bool) :
    { pureRow (if b then x else freeze x) a .Plain true b false with
      passes := false } = pureRow (if b then x else freeze x) a .Plain false b false := rfl

end seedbed_typescript.parser.full.file_module
