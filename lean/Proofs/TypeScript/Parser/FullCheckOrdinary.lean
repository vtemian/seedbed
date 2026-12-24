import Proofs.TypeScript.Parser.FullCheckOrdinary00
import Proofs.TypeScript.Parser.FullCheckOrdinary01
import Proofs.TypeScript.Parser.FullCheckOrdinary02
import Proofs.TypeScript.Parser.FullCheckOrdinary03
import Proofs.TypeScript.Parser.FullCheckOrdinary04
import Proofs.TypeScript.Parser.FullCheckOrdinary05
import Proofs.TypeScript.Parser.FullCheckOrdinary06
import Proofs.TypeScript.Parser.FullCheckOrdinary07
import Proofs.TypeScript.Parser.FullCheckOrdinary08
import Proofs.TypeScript.Parser.FullCheckOrdinary09
import Proofs.TypeScript.Parser.FullCheckOrdinary10
import Proofs.TypeScript.Parser.FullCheckOrdinary11
import Proofs.TypeScript.Parser.FullCheckOrdinary12
import Proofs.TypeScript.Parser.FullCheckOrdinary13
import Proofs.TypeScript.Parser.FullCheckOrdinary14
import Proofs.TypeScript.Parser.FullCheckOrdinary15
import Proofs.TypeScript.Parser.FullCheckOrdinary16
import Proofs.TypeScript.Parser.FullCheckOrdinary17
import Proofs.TypeScript.Parser.FullCheckOrdinary18
import Proofs.TypeScript.Parser.FullCheckOrdinary19
import Proofs.TypeScript.Parser.FullCheckOrdinary20
import Proofs.TypeScript.Parser.FullCheckOrdinary21
import Proofs.TypeScript.Parser.FullCheckOrdinary22
import Proofs.TypeScript.Parser.FullCheckOrdinary23
import Proofs.TypeScript.Parser.FullCheckOrdinary24
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript

open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}

def Ordinary : Kind → Prop
  | .Identifier => True
  | .PrivateIdentifier => True
  | .ThisKeyword => True
  | .IntrinsicKeyword => True
  | .ThisType => True
  | .AssertsKeyword => True
  | .ImportAttribute .. => True
  | .ImportAttributes .. => True
  | .ImportType .. => True
  | .TypeOfImport .. => False
  | .MappedType .. => True
  | .TypePredicate .. => True
  | .MissingTypeReference => False
  | .JsDocFunctionReference => False
  | .JsDocFunctionType .. => True
  | .JsDocParameter .. => True
  | .JsDocVariadicType .. => True
  | .JsDocOptionalType .. => True
  | .ModuleDeclaration .. => True
  | .ModuleBlock .. => True
  | .EnumDeclaration .. => True
  | .EnumMember .. => True
  | .TypeReference .. => True
  | .TypeQuery .. => True
  | .AsyncKeyword => True
  | .KeywordType .. => True
  | .TypeOperator .. => True
  | .Modifier .. => True
  | .SuperKeyword => True
  | .NullKeyword => True
  | .TrueKeyword => True
  | .FalseKeyword => True
  | .NoSubstitutionTemplateLiteral => True
  | .TemplateHead => True
  | .TemplateMiddle => True
  | .TemplateTail => True
  | .TemplateExpression .. => True
  | .TemplateSpan .. => True
  | .TemplateLiteralType .. => True
  | .TemplateLiteralTypeSpan .. => True
  | .LiteralType .. => True
  | .ArrayType .. => True
  | .IndexedAccessType .. => True
  | .JsDocNullableType .. => True
  | .OptionalType .. => True
  | .RestType .. => True
  | .NamedTupleMember .. => True
  | .JsDocNonNullableType .. => True
  | .InferType .. => True
  | .TypeAssertionExpression .. => True
  | .PrefixUnaryExpression .. => True
  | .PostfixUnaryExpression .. => True
  | .AwaitExpression .. => True
  | .DeleteExpression .. => True
  | .TypeOfExpression .. => True
  | .VoidExpression .. => True
  | .NumericLiteral => True
  | .BigIntLiteral => True
  | .StringLiteral .. => True
  | .RegularExpressionLiteral => True
  | .EmptyStatement => True
  | .ReturnStatement .. => True
  | .ThrowStatement .. => True
  | .ExpressionStatement .. => True
  | .IfStatement .. => True
  | .WithStatement .. => True
  | .LabeledStatement .. => True
  | .WhileStatement .. => True
  | .DoStatement .. => True
  | .ForStatement .. => True
  | .ForInStatement .. => True
  | .ForOfStatement .. => False
  | .SwitchStatement .. => True
  | .CaseBlock .. => True
  | .CaseClause .. => True
  | .DefaultClause .. => True
  | .TryStatement .. => True
  | .CatchClause .. => True
  | .BreakStatement .. => True
  | .ContinueStatement .. => True
  | .DebuggerStatement => True
  | .YieldExpression .. => True
  | .BinaryExpression .. => True
  | .AsExpression .. => True
  | .SatisfiesExpression .. => True
  | .ConditionalExpression .. => True
  | .ConditionalType .. => True
  | .SimpleArrow .. => False
  | .ParenArrow .. => False
  | .EqualsGreaterThanToken => True
  | .IndexSignature .. => True
  | .CallSignature .. => True
  | .ConstructSignature .. => True
  | .GetAccessor .. => True
  | .SetAccessor .. => True
  | .TypeAliasDeclaration .. => True
  | .FunctionDeclaration .. => False
  | .FunctionExpression .. => False
  | .FunctionType .. => True
  | .ConstructorType .. => False
  | .SemicolonClassElement => True
  | .OmittedExpression => True
  | .SpreadElement .. => True
  | .SpreadAssignment .. => True
  | .PropertyAssignment .. => False
  | .ShorthandPropertyAssignment .. => False
  | .ValueGetter .. => False
  | .ValueSetter .. => False
  | .MethodDeclaration .. => False
  | .Block .. => True
  | .ArrayLiteralExpression .. => True
  | .ObjectLiteralExpression .. => True
  | .TupleType .. => True
  | .IntersectionType .. => True
  | .UnionType .. => True
  | .TypeLiteral .. => True
  | .MethodSignature .. => True
  | .PropertySignature .. => True
  | .ArrayBindingPattern .. => True
  | .ObjectBindingPattern .. => True
  | .ComputedPropertyName .. => True
  | .ParenthesizedExpression .. => True
  | .ParenthesizedType .. => True
  | .VariableStatement .. => True
  | .LoopDeclarations .. => False
  | .VariableDeclarationList .. => True
  | .VariableDeclaration .. => True
  | .BindingElement .. => True
  | .DotDotDotToken => True
  | .ExclamationToken => True
  | .QuestionToken => True
  | .ColonToken => True
  | .ReadonlyKeyword => True
  | .PlusToken => True
  | .MinusToken => True
  | .JsDocAllType => True
  | .JsDocUnknownType => True
  | .JsDocNamepathType => True
  | .Operator .. => True
  | .ImportKeyword => True
  | .MetaProperty .. => True
  | .QualifiedName .. => True
  | .JsxOpeningElement .. => True
  | .JsxSelfClosingElement .. => True
  | .JsxElement .. => True
  | .JsxFragment .. => True
  | .JsxExpression .. => True
  | .JsxAttributes .. => True
  | .JsxAttribute .. => True
  | .JsxSpreadAttribute .. => True
  | .JsxText .. => True
  | .JsxOpeningFragment => True
  | .JsxClosingFragment => True
  | .JsxNamespacedName .. => True
  | .PropertyAccessExpression .. => True
  | .ElementAccessExpression .. => True
  | .QuestionDotToken => True
  | .Optional .. => False
  | .NonNullExpression .. => True
  | .ClassDeclaration .. => True
  | .ClassExpression .. => True
  | .InterfaceDeclaration .. => True
  | .HeritageClause .. => True
  | .HeritageBase .. => True
  | .ExpressionWithTypeArguments .. => True
  | .CallExpression .. => False
  | .TaggedTemplateExpression .. => False
  | .NewExpression .. => False
  | .JsxClosingElement .. => True
  | .ImportSpecifier .. => True
  | .ExportSpecifier .. => True
  | .NamedImports .. => True
  | .NamedExports .. => True
  | .ImportClause .. => True
  | .NamespaceImport .. => True
  | .NamespaceExport .. => True
  | .ExportAssignment .. => True
  | .ExternalModuleReference .. => True
  | .ImportEqualsDeclaration .. => True
  | .ImportDeclaration .. => True
  | .ExportDeclaration .. => True
  | .NamespaceExportDeclaration .. => True
  | .SingleParameter .. => True
  | .Decorator .. => True
  | .ThisParameter .. => False
  | .Parameter .. => True
  | .ModifiedClassMember .. => False
  | .ClassStaticBlockDeclaration .. => True
  | .Constructor .. => False
  | .PropertyDeclaration .. => False
  | .ModifiedDeclaration .. => False
  | .ModifiedTypeMember .. => False
  | .ModifiedParameter .. => False
  | .TypeParameter .. => True

theorem ordinary_spec (d : Decoded src x i raw v) (supported : Ordinary raw.kind) :
    (ordinary raw ⦃ r => ∃ info, r = some info ∧ HeaderRel info v ⦄) ∧
      ∀ k : Usize, direct raw i k ⦃ r => Read src x r (fields v)[k.val]? ⦄ := by
  generalize form : raw.kind = tag at supported
  cases tag with
  | Identifier => exact ordinary_identifier d form
  | PrivateIdentifier => exact ordinary_private_identifier d form
  | ThisKeyword => exact ordinary_this_keyword d form
  | IntrinsicKeyword => exact ordinary_intrinsic_keyword d form
  | ThisType => exact ordinary_this_type d form
  | AssertsKeyword => exact ordinary_asserts_keyword d form
  | ImportAttribute => exact ordinary_import_attribute d form
  | ImportAttributes => exact ordinary_import_attributes d form
  | ImportType => exact ordinary_import_type d form
  | TypeOfImport => exact False.elim supported
  | MappedType => exact ordinary_mapped_type d form
  | TypePredicate => exact ordinary_type_predicate d form
  | MissingTypeReference => exact False.elim supported
  | JsDocFunctionReference => exact False.elim supported
  | JsDocFunctionType => exact ordinary_js_doc_function_type d form
  | JsDocParameter => exact ordinary_js_doc_parameter d form
  | JsDocVariadicType => exact ordinary_js_doc_variadic_type d form
  | JsDocOptionalType => exact ordinary_js_doc_optional_type d form
  | ModuleDeclaration => exact ordinary_module_declaration d form
  | ModuleBlock => exact ordinary_module_block d form
  | EnumDeclaration => exact ordinary_enum_declaration d form
  | EnumMember => exact ordinary_enum_member d form
  | TypeReference => exact ordinary_type_reference d form
  | TypeQuery => exact ordinary_type_query d form
  | AsyncKeyword => exact ordinary_async_keyword d form
  | KeywordType => exact ordinary_keyword_type d form
  | TypeOperator => exact ordinary_type_operator d form
  | Modifier => exact ordinary_modifier d form
  | SuperKeyword => exact ordinary_super_keyword d form
  | NullKeyword => exact ordinary_null_keyword d form
  | TrueKeyword => exact ordinary_true_keyword d form
  | FalseKeyword => exact ordinary_false_keyword d form
  | NoSubstitutionTemplateLiteral => exact ordinary_no_substitution_template_literal d form
  | TemplateHead => exact ordinary_template_head d form
  | TemplateMiddle => exact ordinary_template_middle d form
  | TemplateTail => exact ordinary_template_tail d form
  | TemplateExpression => exact ordinary_template_expression d form
  | TemplateSpan => exact ordinary_template_span d form
  | TemplateLiteralType => exact ordinary_template_literal_type d form
  | TemplateLiteralTypeSpan => exact ordinary_template_literal_type_span d form
  | LiteralType => exact ordinary_literal_type d form
  | ArrayType => exact ordinary_array_type d form
  | IndexedAccessType => exact ordinary_indexed_access_type d form
  | JsDocNullableType => exact ordinary_js_doc_nullable_type d form
  | OptionalType => exact ordinary_optional_type d form
  | RestType => exact ordinary_rest_type d form
  | NamedTupleMember => exact ordinary_named_tuple_member d form
  | JsDocNonNullableType => exact ordinary_js_doc_non_nullable_type d form
  | InferType => exact ordinary_infer_type d form
  | TypeAssertionExpression => exact ordinary_type_assertion_expression d form
  | PrefixUnaryExpression => exact ordinary_prefix_unary_expression d form
  | PostfixUnaryExpression => exact ordinary_postfix_unary_expression d form
  | AwaitExpression => exact ordinary_await_expression d form
  | DeleteExpression => exact ordinary_delete_expression d form
  | TypeOfExpression => exact ordinary_type_of_expression d form
  | VoidExpression => exact ordinary_void_expression d form
  | NumericLiteral => exact ordinary_numeric_literal d form
  | BigIntLiteral => exact ordinary_big_int_literal d form
  | StringLiteral => exact ordinary_string_literal d form
  | RegularExpressionLiteral => exact ordinary_regular_expression_literal d form
  | EmptyStatement => exact ordinary_empty_statement d form
  | ReturnStatement => exact ordinary_return_statement d form
  | ThrowStatement => exact ordinary_throw_statement d form
  | ExpressionStatement => exact ordinary_expression_statement d form
  | IfStatement => exact ordinary_if_statement d form
  | WithStatement => exact ordinary_with_statement d form
  | LabeledStatement => exact ordinary_labeled_statement d form
  | WhileStatement => exact ordinary_while_statement d form
  | DoStatement => exact ordinary_do_statement d form
  | ForStatement => exact ordinary_for_statement d form
  | ForInStatement => exact ordinary_for_in_statement d form
  | ForOfStatement => exact False.elim supported
  | SwitchStatement => exact ordinary_switch_statement d form
  | CaseBlock => exact ordinary_case_block d form
  | CaseClause => exact ordinary_case_clause d form
  | DefaultClause => exact ordinary_default_clause d form
  | TryStatement => exact ordinary_try_statement d form
  | CatchClause => exact ordinary_catch_clause d form
  | BreakStatement => exact ordinary_break_statement d form
  | ContinueStatement => exact ordinary_continue_statement d form
  | DebuggerStatement => exact ordinary_debugger_statement d form
  | YieldExpression => exact ordinary_yield_expression d form
  | BinaryExpression => exact ordinary_binary_expression d form
  | AsExpression => exact ordinary_as_expression d form
  | SatisfiesExpression => exact ordinary_satisfies_expression d form
  | ConditionalExpression => exact ordinary_conditional_expression d form
  | ConditionalType => exact ordinary_conditional_type d form
  | SimpleArrow => exact False.elim supported
  | ParenArrow => exact False.elim supported
  | EqualsGreaterThanToken => exact ordinary_equals_greater_than_token d form
  | IndexSignature => exact ordinary_index_signature d form
  | CallSignature => exact ordinary_call_signature d form
  | ConstructSignature => exact ordinary_construct_signature d form
  | GetAccessor => exact ordinary_get_accessor d form
  | SetAccessor => exact ordinary_set_accessor d form
  | TypeAliasDeclaration => exact ordinary_type_alias_declaration d form
  | FunctionDeclaration => exact False.elim supported
  | FunctionExpression => exact False.elim supported
  | FunctionType => exact ordinary_function_type d form
  | ConstructorType => exact False.elim supported
  | SemicolonClassElement => exact ordinary_semicolon_class_element d form
  | OmittedExpression => exact ordinary_omitted_expression d form
  | SpreadElement => exact ordinary_spread_element d form
  | SpreadAssignment => exact ordinary_spread_assignment d form
  | PropertyAssignment => exact False.elim supported
  | ShorthandPropertyAssignment => exact False.elim supported
  | ValueGetter => exact False.elim supported
  | ValueSetter => exact False.elim supported
  | MethodDeclaration => exact False.elim supported
  | Block => exact ordinary_block d form
  | ArrayLiteralExpression => exact ordinary_array_literal_expression d form
  | ObjectLiteralExpression => exact ordinary_object_literal_expression d form
  | TupleType => exact ordinary_tuple_type d form
  | IntersectionType => exact ordinary_intersection_type d form
  | UnionType => exact ordinary_union_type d form
  | TypeLiteral => exact ordinary_type_literal d form
  | MethodSignature => exact ordinary_method_signature d form
  | PropertySignature => exact ordinary_property_signature d form
  | ArrayBindingPattern => exact ordinary_array_binding_pattern d form
  | ObjectBindingPattern => exact ordinary_object_binding_pattern d form
  | ComputedPropertyName => exact ordinary_computed_property_name d form
  | ParenthesizedExpression => exact ordinary_parenthesized_expression d form
  | ParenthesizedType => exact ordinary_parenthesized_type d form
  | VariableStatement => exact ordinary_variable_statement d form
  | LoopDeclarations => exact False.elim supported
  | VariableDeclarationList => exact ordinary_variable_declaration_list d form
  | VariableDeclaration => exact ordinary_variable_declaration d form
  | BindingElement => exact ordinary_binding_element d form
  | DotDotDotToken => exact ordinary_dot_dot_dot_token d form
  | ExclamationToken => exact ordinary_exclamation_token d form
  | QuestionToken => exact ordinary_question_token d form
  | ColonToken => exact ordinary_colon_token d form
  | ReadonlyKeyword => exact ordinary_readonly_keyword d form
  | PlusToken => exact ordinary_plus_token d form
  | MinusToken => exact ordinary_minus_token d form
  | JsDocAllType => exact ordinary_js_doc_all_type d form
  | JsDocUnknownType => exact ordinary_js_doc_unknown_type d form
  | JsDocNamepathType => exact ordinary_js_doc_namepath_type d form
  | Operator => exact ordinary_operator d form
  | ImportKeyword => exact ordinary_import_keyword d form
  | MetaProperty => exact ordinary_meta_property d form
  | QualifiedName => exact ordinary_qualified_name d form
  | JsxOpeningElement => exact ordinary_jsx_opening_element d form
  | JsxSelfClosingElement => exact ordinary_jsx_self_closing_element d form
  | JsxElement => exact ordinary_jsx_element d form
  | JsxFragment => exact ordinary_jsx_fragment d form
  | JsxExpression => exact ordinary_jsx_expression d form
  | JsxAttributes => exact ordinary_jsx_attributes d form
  | JsxAttribute => exact ordinary_jsx_attribute d form
  | JsxSpreadAttribute => exact ordinary_jsx_spread_attribute d form
  | JsxText => exact ordinary_jsx_text d form
  | JsxOpeningFragment => exact ordinary_jsx_opening_fragment d form
  | JsxClosingFragment => exact ordinary_jsx_closing_fragment d form
  | JsxNamespacedName => exact ordinary_jsx_namespaced_name d form
  | PropertyAccessExpression => exact ordinary_property_access_expression d form
  | ElementAccessExpression => exact ordinary_element_access_expression d form
  | QuestionDotToken => exact ordinary_question_dot_token d form
  | Optional => exact False.elim supported
  | NonNullExpression => exact ordinary_non_null_expression d form
  | ClassDeclaration => exact ordinary_class_declaration d form
  | ClassExpression => exact ordinary_class_expression d form
  | InterfaceDeclaration => exact ordinary_interface_declaration d form
  | HeritageClause => exact ordinary_heritage_clause d form
  | HeritageBase => exact ordinary_heritage_base d form
  | ExpressionWithTypeArguments => exact ordinary_expression_with_type_arguments d form
  | CallExpression => exact False.elim supported
  | TaggedTemplateExpression => exact False.elim supported
  | NewExpression => exact False.elim supported
  | JsxClosingElement => exact ordinary_jsx_closing_element d form
  | ImportSpecifier => exact ordinary_import_specifier d form
  | ExportSpecifier => exact ordinary_export_specifier d form
  | NamedImports => exact ordinary_named_imports d form
  | NamedExports => exact ordinary_named_exports d form
  | ImportClause => exact ordinary_import_clause d form
  | NamespaceImport => exact ordinary_namespace_import d form
  | NamespaceExport => exact ordinary_namespace_export d form
  | ExportAssignment => exact ordinary_export_assignment d form
  | ExternalModuleReference => exact ordinary_external_module_reference d form
  | ImportEqualsDeclaration => exact ordinary_import_equals_declaration d form
  | ImportDeclaration => exact ordinary_import_declaration d form
  | ExportDeclaration => exact ordinary_export_declaration d form
  | NamespaceExportDeclaration => exact ordinary_namespace_export_declaration d form
  | SingleParameter => exact ordinary_single_parameter d form
  | Decorator => exact ordinary_decorator d form
  | ThisParameter => exact False.elim supported
  | Parameter => exact ordinary_parameter d form
  | ModifiedClassMember => exact False.elim supported
  | ClassStaticBlockDeclaration => exact ordinary_class_static_block_declaration d form
  | Constructor => exact False.elim supported
  | PropertyDeclaration => exact False.elim supported
  | ModifiedDeclaration => exact False.elim supported
  | ModifiedTypeMember => exact False.elim supported
  | ModifiedParameter => exact False.elim supported
  | TypeParameter => exact ordinary_type_parameter d form

end seedbed_typescript.parser.full.check_view
