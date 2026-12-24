import Proofs.TypeScript.Parser.FullNamesAction
import Proofs.TypeScript.Parser.FullNamesLeaves
import Proofs.TypeScript.Parser.FullNamesFunction
import Proofs.TypeScript.Parser.FullNamesClass
import Proofs.TypeScript.Parser.FullNamesObject
import Proofs.TypeScript.Parser.FullNamesFunctions
import Proofs.TypeScript.Parser.FullCallTarget
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.names

open Spec.TypeScript

private theorem importOf_complete {n : Full.Node}
    {fs : Full.Fields Full.Node Full.Kind.importType.layout} (el : importOfFields n = some fs)
    (span : Span) (flags : Full.Flags) :
    (Full.Node.mk span .importType fs flags).completeNames = n.completeNames := by
  obtain ⟨_, k, fields, _⟩ := n
  cases k <;> try contradiction
  cases fields
  rename_i a xs
  cases xs
  rename_i b ys
  cases ys
  rename_i c zs
  cases zs
  rename_i d ws
  cases ws
  rename_i e rem
  cases rem
  cases el
  erw [Full.Node.completeNames_mk, Full.Node.completeNames_mk]
  rfl

private theorem loopList_complete {n : Full.Node}
    {data : Full.Fields Full.Node Full.Kind.variableDeclarationList.layout × Full.Flags}
    (el : loopList n = some data) (span : Span) (flags : Full.Flags) :
    (Full.Node.mk span .variableDeclarationList data.1 flags).completeNames = n.completeNames := by
  obtain ⟨_, k, _, _⟩ := n
  cases k <;> try contradiction
  cases el
  erw [Full.Node.completeNames_mk, Full.Node.completeNames_mk]
  rfl

private theorem loopAwait_complete (flags : Full.Flags) (aw : Option text.Span) :
    (loopAwait flags aw).toList.all Full.Node.completeNames = true := by
  cases aw <;> simp [loopAwait]
  erw [Full.Node.completeNames_mk]
  rfl

private inductive Family where
  | classes
  | signature
  | statement
  | other

private def family : full.Kind → Family
  | .ModifiedDeclaration .. => .signature
  | .ModuleBlock .. | .JsxAttributes .. => .statement
  | .ClassDeclaration .. | .ClassExpression .. | .ModifiedClassMember .. |
    .ClassStaticBlockDeclaration .. | .Constructor .. | .PropertyDeclaration .. => .classes
  | .ModifiedTypeMember .. | .SimpleArrow .. | .ParenArrow .. | .IndexSignature .. |
    .CallSignature .. | .ConstructSignature .. | .GetAccessor .. | .SetAccessor .. |
    .TypeAliasDeclaration .. | .InterfaceDeclaration .. | .FunctionType .. |
    .PropertyAssignment .. | .ShorthandPropertyAssignment .. | .ValueGetter .. |
    .ValueSetter .. | .MethodDeclaration .. |
    .FunctionDeclaration .. | .FunctionExpression .. |
    .ConstructorType .. | .Parameter .. | .ModifiedParameter .. | .TypeParameter .. |
    .ThisParameter .. | .JsDocParameter .. | .SingleParameter .. | .MethodSignature .. |
    .PropertySignature .. => .signature
  | .LoopDeclarations .. | .VariableStatement .. | .VariableDeclaration .. |
    .BindingElement .. | .ForStatement .. | .ForOfStatement .. | .SwitchStatement .. |
    .TryStatement .. | .CatchClause .. | .BinaryExpression .. | .ForInStatement .. |
    .IfStatement .. | .BreakStatement .. | .ContinueStatement .. | .ReturnStatement .. |
    .VariableDeclarationList .. | .CaseBlock .. | .DefaultClause .. | .NamedImports .. |
    .NamedExports .. | .ArrayBindingPattern .. | .ObjectBindingPattern .. | .Block .. |
    .ArrayLiteralExpression .. | .ObjectLiteralExpression .. | .TupleType .. |
    .TypeLiteral .. | .IntersectionType .. | .UnionType .. | .ImportAttributes .. |
    .HeritageClause .. | .CaseClause .. | .TemplateExpression .. |
    .TemplateLiteralType .. | .ExpressionWithTypeArguments .. => .statement
  | _ => .other

private theorem inspect_classes {src : Source} {t : Table} {table : full.Table} {n : full.Node} {v : Full.Node}
    (h : Valid t table) (hd : decodeNode src table n = some v)
    (group : family n.kind = .classes) :
    inspect t n ⦃ s => Matches t.base.val s v ⦄ := by
  obtain ⟨span, ctx, kind⟩ := n
  unfold decodeNode at hd
  split at hd
  next =>
    cases kind <;> try contradiction
    all_goals simp only [inspect, declaration, object_status, optional_eq, items_eq,
      optional_items_eq, child_eq, join_eq, plain_eq, Std.bind_ok, WP.spec_ok]
    case ModifiedClassMember =>
      obtain ⟨_, ⟨_, kind, fields, _⟩, hm, hi, bare, _, rfl⟩ := resolveModifiedClass_some hd
      cases kind <;> try contradiction
      all_goals
        cases fields with
        | optionalMany mods rest =>
          cases mods <;> try contradiction
          apply matches_plain rfl
          erw [Full.Node.completeNames_mk]
          have names := (h.items hm).combine (h.child hi)
          erw [Full.Node.completeNames_mk] at names
          simpa [Full.Fields.children, classNamed_complete] using! names
    case ClassStaticBlockDeclaration =>
      obtain ⟨_, hb, rfl⟩ := Option.map_eq_some_iff.mp hd
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! h.child hb
    case Constructor =>
      obtain ⟨_, hf, rfl⟩ := Option.map_eq_some_iff.mp hd
      exact h.classConstructor hf
    case PropertyDeclaration =>
      obtain ⟨_, hf, rfl⟩ := Option.map_eq_some_iff.mp hd
      exact h.classField hf
    case ClassDeclaration =>
      obtain ⟨_, hf, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨_, hi, rest⟩ := Option.bind_eq_some_iff.mp hf
      obtain ⟨_, hp, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, hc, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, hm, last⟩ := Option.bind_eq_some_iff.mp rest
      cases last
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.optional hi).combine
        ((h.optionalItems hp).combine ((h.optionalItems hc).combine (h.items hm)))
    case ClassExpression =>
      obtain ⟨_, hf, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨_, front, rest⟩ := Option.bind_eq_some_iff.mp hf
      obtain ⟨_, hi, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, hp, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, hc, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, hm, last⟩ := Option.bind_eq_some_iff.mp rest
      cases last
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.optionalItems front).combine
        ((h.optional hi).combine
        ((h.optionalItems hp).combine ((h.optionalItems hc).combine (h.items hm))))
  next => contradiction

private theorem inspect_signature {src : Source} {t : Table} {table : full.Table} {n : full.Node} {v : Full.Node}
    (h : Valid t table) (hd : decodeNode src table n = some v)
    (group : family n.kind = .signature) :
    inspect t n ⦃ s => Matches t.base.val s v ⦄ := by
  obtain ⟨span, ctx, kind⟩ := n
  unfold decodeNode at hd
  split at hd
  next =>
    cases kind <;> try contradiction
    all_goals simp only [inspect, declaration, parameters, arrow, callable, function_status,
      object_member, object_status,
      signature, name_eq,
      optional_eq, items_eq, optional_items_eq, child_eq, get_eq, join_eq, plain_eq,
      parameter_eq, Std.bind_ok, WP.spec_ok]
    case ModifiedDeclaration mods id amb _ =>
      obtain ⟨ms, n, hm, hi, bare, _, rfl⟩ := resolveModifiedDeclaration_some hd
      have result := Full.declarationModifiers_names (ambient := amb) (mods := ms) bare
      apply matches_plain result.1
      rw [result.2]
      exact (h.items hm).combine (h.child hi)
    case ModifiedTypeMember =>
      obtain ⟨_, ⟨_, kind, fields, _⟩, hm, hi, bare, _, rfl⟩ := resolveModifiedMember_some hd
      cases kind <;> try contradiction
      all_goals
        cases fields with
        | optionalMany mods rest =>
          cases mods <;> try contradiction
          apply matches_plain rfl
          erw [Full.Node.completeNames_mk]
          have names := (h.items hm).combine (h.child hi)
          erw [Full.Node.completeNames_mk] at names
          simpa [Full.Fields.children] using! names
    case SimpleArrow =>
      obtain ⟨_, hf, rfl⟩ := Option.map_eq_some_iff.mp hd
      exact h.simpleArrow hf
    case ParenArrow =>
      obtain ⟨_, hf, rfl⟩ := Option.map_eq_some_iff.mp hd
      exact h.parenArrow hf
    case IndexSignature =>
      obtain ⟨_, hf, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨_, hparams, rest⟩ := Option.bind_eq_some_iff.mp hf
      obtain ⟨_, hresult, last⟩ := Option.bind_eq_some_iff.mp rest
      cases last
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.items hparams).combine (h.optional hresult)
    case CallSignature | ConstructSignature =>
      obtain ⟨_, hf, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨_, htypes, rest⟩ := Option.bind_eq_some_iff.mp hf
      obtain ⟨_, hparams, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, hresult, last⟩ := Option.bind_eq_some_iff.mp rest
      cases last
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using!
        (h.optionalItems htypes).combine ((h.items hparams).combine (h.optional hresult))
    case GetAccessor | SetAccessor =>
      obtain ⟨_, result, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨_, hk, rest⟩ := Option.bind_eq_some_iff.mp result
      obtain ⟨_, ht, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, hp, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, hr, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, hb, last⟩ := Option.bind_eq_some_iff.mp rest
      cases last
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.child hk).combine
        ((h.optionalItems ht).combine ((h.items hp).combine ((h.optional hr).combine (h.optional hb))))
    case TypeAliasDeclaration =>
      obtain ⟨_, hi, rest⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, hp, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, hb, rfl⟩ := Option.map_eq_some_iff.mp rest
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using!
        (h.child hi).combine ((h.optionalItems hp).combine (h.child hb))
    case InterfaceDeclaration =>
      obtain ⟨_, hi, rest⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, hp, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, hc, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, hm, rfl⟩ := Option.map_eq_some_iff.mp rest
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.child hi).combine
        ((h.optionalItems hp).combine ((h.optionalItems hc).combine (h.items hm)))
    case PropertyAssignment =>
      obtain ⟨_, hf, rfl⟩ := Option.map_eq_some_iff.mp hd
      exact h.objectValue hf
    case ShorthandPropertyAssignment =>
      obtain ⟨_, hf, rfl⟩ := Option.map_eq_some_iff.mp hd
      exact h.shortValue hf
    case ValueGetter | ValueSetter =>
      obtain ⟨_, result, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨_, hm, rest⟩ := Option.bind_eq_some_iff.mp result
      obtain ⟨_, hk, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, ht, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, hp, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, hr, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, hb, last⟩ := Option.bind_eq_some_iff.mp rest
      cases last
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.optionalItems hm).combine ((h.child hk).combine
        ((h.optionalItems ht).combine ((h.items hp).combine ((h.optional hr).combine (h.optional hb)))))
    case MethodDeclaration =>
      obtain ⟨_, hf, rfl⟩ := Option.map_eq_some_iff.mp hd
      exact h.objectMethod hf
    case FunctionDeclaration =>
      obtain ⟨_, hf, rfl⟩ := Option.map_eq_some_iff.mp hd
      exact h.functionDeclaration hf
    case FunctionExpression =>
      obtain ⟨_, hf, rfl⟩ := Option.map_eq_some_iff.mp hd
      exact h.functionExpression hf
    case FunctionType =>
      obtain ⟨_, hf, rfl⟩ := Option.map_eq_some_iff.mp hd
      exact h.functionType hf
    case ConstructorType =>
      obtain ⟨_, hf, rfl⟩ := Option.map_eq_some_iff.mp hd
      exact h.constructorType hf
    case Parameter =>
      obtain ⟨_, hf, rfl⟩ := Option.map_eq_some_iff.mp hd
      exact h.parameter hf
    case ModifiedParameter =>
      obtain ⟨_, hf, rfl⟩ := Option.map_eq_some_iff.mp hd
      exact h.modified hf
    case TypeParameter =>
      obtain ⟨_, hf, rfl⟩ := Option.map_eq_some_iff.mp hd
      exact h.typeParameter hf
    case ThisParameter =>
      obtain ⟨_, hf, rfl⟩ := Option.map_eq_some_iff.mp hd
      exact h.thisParameter span.start _ hf
    case JsDocParameter =>
      obtain ⟨_, «name», step⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, ty, rfl⟩ := Option.map_eq_some_iff.mp step
      constructor
      · erw [Full.Node.completeNames_mk]
        simpa [Full.Fields.children] using! (h.optional «name»).combine (h.child ty)
      · rw [Full.Node.parameterBody]
        simpa [Full.Fields.children] using! (h.optional «name»).combine (h.child ty)
    case SingleParameter =>
      obtain ⟨_, hi, rfl⟩ := Option.map_eq_some_iff.mp hd
      constructor
      · erw [Full.Node.completeNames_mk]
        simpa [Full.Fields.children] using! h.child hi
      · rw [Full.Node.parameterBody]
        simpa [Full.Fields.children] using! h.child hi
    case MethodSignature =>
      obtain ⟨_, result, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨_, hk, rest⟩ := Option.bind_eq_some_iff.mp result
      obtain ⟨_, hq, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, ht, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, hp, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, hr, last⟩ := Option.bind_eq_some_iff.mp rest
      cases last
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.child hk).combine
        ((h.optional hq).combine ((h.optionalItems ht).combine ((h.items hp).combine (h.optional hr))))
    case PropertySignature =>
      obtain ⟨_, result, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨_, hk, rest⟩ := Option.bind_eq_some_iff.mp result
      obtain ⟨_, hq, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, ha, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, hi, last⟩ := Option.bind_eq_some_iff.mp rest
      cases last
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.child hk).combine
        ((h.optional hq).combine ((h.optional ha).combine (h.optional hi)))
  next => contradiction

private theorem inspect_statement {src : Source} {t : Table} {table : full.Table} {n : full.Node} {v : Full.Node}
    (h : Valid t table) (hd : decodeNode src table n = some v)
    (group : family n.kind = .statement) :
    inspect t n ⦃ s => Matches t.base.val s v ⦄ := by
  obtain ⟨span, ctx, kind⟩ := n
  unfold decodeNode at hd
  split at hd
  next =>
    cases kind <;> try contradiction
    all_goals simp only [inspect, declaration, statement, compound, optional_eq, items_eq,
      child_eq, join_eq, plain_eq, Std.bind_ok, WP.spec_ok]
    case LoopDeclarations =>
      obtain ⟨v, hi, rest⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨pair, hp, rfl⟩ := Option.map_eq_some_iff.mp rest
      apply matches_plain rfl
      erw [loopList_complete hp]
      exact h.child hi
    case VariableStatement =>
      obtain ⟨_, hi, rfl⟩ := Option.map_eq_some_iff.mp hd
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! h.child hi
    case VariableDeclaration =>
      obtain ⟨_, id, h₁⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, bang, h₂⟩ := Option.bind_eq_some_iff.mp h₁
      obtain ⟨_, ty, h₃⟩ := Option.bind_eq_some_iff.mp h₂
      obtain ⟨_, init, rfl⟩ := Option.map_eq_some_iff.mp h₃
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.child id).combine
        ((h.optional bang).combine ((h.optional ty).combine (h.optional init)))
    case BindingElement =>
      obtain ⟨_, dots, h₁⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, prop, h₂⟩ := Option.bind_eq_some_iff.mp h₁
      obtain ⟨_, id, h₃⟩ := Option.bind_eq_some_iff.mp h₂
      obtain ⟨_, init, rfl⟩ := Option.map_eq_some_iff.mp h₃
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.optional dots).combine
        ((h.optional prop).combine ((h.child id).combine (h.optional init)))
    case ForStatement =>
      obtain ⟨_, a, h₁⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, b, h₂⟩ := Option.bind_eq_some_iff.mp h₁
      obtain ⟨_, c, h₃⟩ := Option.bind_eq_some_iff.mp h₂
      obtain ⟨_, d, rfl⟩ := Option.map_eq_some_iff.mp h₃
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.optional a).combine
        ((h.optional b).combine ((h.optional c).combine (h.child d)))
    case ForOfStatement =>
      obtain ⟨_, a, h₁⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, b, h₂⟩ := Option.bind_eq_some_iff.mp h₁
      obtain ⟨_, c, rfl⟩ := Option.map_eq_some_iff.mp h₂
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children, loopAwait_complete] using!
        (h.child a).combine ((h.child b).combine (h.child c))
    case SwitchStatement =>
      obtain ⟨_, test, h₁⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, body, rfl⟩ := Option.map_eq_some_iff.mp h₁
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.child test).combine (h.child body)
    case TryStatement =>
      obtain ⟨_, body, h₁⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, caught, h₂⟩ := Option.bind_eq_some_iff.mp h₁
      obtain ⟨_, last, rfl⟩ := Option.map_eq_some_iff.mp h₂
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.child body).combine
        ((h.optional caught).combine (h.optional last))
    case CatchClause =>
      obtain ⟨_, decl, h₁⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, body, rfl⟩ := Option.map_eq_some_iff.mp h₁
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.optional decl).combine (h.child body)
    case BinaryExpression | ForInStatement =>
      obtain ⟨_, lhs, h₁⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, op, h₂⟩ := Option.bind_eq_some_iff.mp h₁
      obtain ⟨_, rhs, rfl⟩ := Option.map_eq_some_iff.mp h₂
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.child lhs).combine ((h.child op).combine (h.child rhs))
    case IfStatement =>
      obtain ⟨_, condition, h₁⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, positive, h₂⟩ := Option.bind_eq_some_iff.mp h₁
      obtain ⟨_, negative, rfl⟩ := Option.map_eq_some_iff.mp h₂
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.child condition).combine
        ((h.child positive).combine (h.optional negative))
    case BreakStatement | ContinueStatement | ReturnStatement =>
      obtain ⟨_, hi, rfl⟩ := Option.map_eq_some_iff.mp hd
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! h.optional hi
    case VariableDeclarationList | CaseBlock | DefaultClause |
        NamedImports | NamedExports | ArrayBindingPattern | ObjectBindingPattern |
        ModuleBlock | JsxAttributes |
        Block |
        ArrayLiteralExpression | ObjectLiteralExpression | TupleType | TypeLiteral |
        IntersectionType | UnionType | ImportAttributes | HeritageClause =>
      obtain ⟨_, hi, rfl⟩ := Option.map_eq_some_iff.mp hd
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! h.items hi
    case CaseClause | TemplateExpression | TemplateLiteralType | ExpressionWithTypeArguments =>
      obtain ⟨_, ha, rest⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, hb, rfl⟩ := Option.map_eq_some_iff.mp rest
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.child ha).combine (h.items hb)
  next => contradiction

private theorem inspect_other {src : Source} {t : Table} {table : full.Table} {n : full.Node} {v : Full.Node}
    (h : Valid t table) (hd : decodeNode src table n = some v)
    (group : family n.kind = .other) :
    inspect t n ⦃ s => Matches t.base.val s v ⦄ := by
  obtain ⟨span, ctx, kind⟩ := n
  unfold decodeNode at hd
  split at hd
  next =>
    cases kind <;> try contradiction
    all_goals simp only [inspect, module_status, compound, named, jsx_status, name_eq, action_eq, optional_eq, items_eq,
      optional_items_eq, child_eq, join_eq, plain_eq, Std.bind_ok, WP.spec_ok]
    case Optional =>
      obtain ⟨_, hl, rest⟩ := Option.bind_eq_some_iff.mp hd
      split at rest
      next =>
        obtain ⟨_, hq, tail⟩ := Option.bind_eq_some_iff.mp rest
        obtain ⟨_, ha, rfl⟩ := Option.map_eq_some_iff.mp tail
        exact h.action hl hq ha
      next => contradiction
    case Identifier =>
      cases hd
      exact matches_identifier span.start span.stop _ _
    case JsDocFunctionType =>
      obtain ⟨_, ha, rest⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, hb, rfl⟩ := Option.map_eq_some_iff.mp rest
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.items ha).combine (h.optional hb)
    case MissingTypeReference | JsDocFunctionReference =>
      cases hd
      exact matches_missing span.start span.stop _ _
    case KeywordType => exact matches_primitive hd
    case Modifier => exact matches_modifier hd
    case Operator => exact matches_operator hd
    case PrefixUnaryExpression =>
      obtain ⟨_, hi, hc⟩ := Option.bind_eq_some_iff.mp hd
      unfold decodeUnary at hc
      split at hc <;> cases hc
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! h.child hi
    case PostfixUnaryExpression =>
      obtain ⟨_, hi, hc⟩ := Option.bind_eq_some_iff.mp hd
      unfold decodePostfix at hc
      split at hc <;> cases hc
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! h.child hi
    case MetaProperty =>
      obtain ⟨_, hi, hc⟩ := Option.bind_eq_some_iff.mp hd
      unfold decodeMeta at hc
      split at hc
      · cases hc
        apply matches_plain rfl
        erw [Full.Node.completeNames_mk]
        simpa [Full.Fields.children] using! h.child hi
      · split at hc <;> cases hc
        apply matches_plain rfl
        erw [Full.Node.completeNames_mk]
        simpa [Full.Fields.children] using! h.child hi
    case ConditionalType =>
      obtain ⟨_, a, h₁⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, b, h₂⟩ := Option.bind_eq_some_iff.mp h₁
      obtain ⟨_, c, h₃⟩ := Option.bind_eq_some_iff.mp h₂
      obtain ⟨_, d, rfl⟩ := Option.map_eq_some_iff.mp h₃
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.child a).combine
        ((h.child b).combine ((h.child c).combine (h.child d)))
    case ConditionalExpression =>
      obtain ⟨_, hf, rfl⟩ := Option.map_eq_some_iff.mp hd
      exact h.conditional hf
    case ImportDeclaration =>
      obtain ⟨_, a, h₁⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, b, h₂⟩ := Option.bind_eq_some_iff.mp h₁
      obtain ⟨_, c, rfl⟩ := Option.map_eq_some_iff.mp h₂
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.optional a).combine ((h.child b).combine (h.optional c))
    case ExportDeclaration =>
      obtain ⟨_, a, h₁⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, b, h₂⟩ := Option.bind_eq_some_iff.mp h₁
      obtain ⟨_, c, rfl⟩ := Option.map_eq_some_iff.mp h₂
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.optional a).combine ((h.optional b).combine (h.optional c))
    case ImportType =>
      obtain ⟨_, a, h₁⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, b, h₂⟩ := Option.bind_eq_some_iff.mp h₁
      obtain ⟨_, c, h₃⟩ := Option.bind_eq_some_iff.mp h₂
      obtain ⟨_, d, rfl⟩ := Option.map_eq_some_iff.mp h₃
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.child a).combine
        ((h.optional b).combine ((h.optional c).combine (h.optionalItems d)))
    case TypeOfImport =>
      obtain ⟨_, hi, h₁⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, fields, rfl⟩ := Option.map_eq_some_iff.mp h₁
      apply matches_plain rfl
      erw [importOf_complete fields]
      exact h.child hi
    case NamedTupleMember =>
      obtain ⟨_, dots, h₁⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, label, h₂⟩ := Option.bind_eq_some_iff.mp h₁
      obtain ⟨_, question, h₃⟩ := Option.bind_eq_some_iff.mp h₂
      obtain ⟨_, ty, rfl⟩ := Option.map_eq_some_iff.mp h₃
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.optional dots).combine
        ((h.child label).combine ((h.optional question).combine (h.child ty)))
    case MappedType =>
      obtain ⟨_, fields, rfl⟩ := Option.map_eq_some_iff.mp hd
      unfold resolveMappedType at fields
      obtain ⟨_, ro, h₁⟩ := Option.bind_eq_some_iff.mp fields
      obtain ⟨_, param, h₂⟩ := Option.bind_eq_some_iff.mp h₁
      obtain ⟨_, «name», h₃⟩ := Option.bind_eq_some_iff.mp h₂
      obtain ⟨_, question, h₄⟩ := Option.bind_eq_some_iff.mp h₃
      obtain ⟨_, ty, h₅⟩ := Option.bind_eq_some_iff.mp h₄
      obtain ⟨_, members, rfl⟩ := Option.map_eq_some_iff.mp h₅
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.optional ro).combine
        ((h.child param).combine ((h.optional «name»).combine ((h.optional question).combine
          ((h.optional ty).combine (h.items members)))))
    case TypePredicate =>
      obtain ⟨_, kw, h₁⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, subjectRel, h₂⟩ := Option.bind_eq_some_iff.mp h₁
      obtain ⟨_, ty, rfl⟩ := Option.map_eq_some_iff.mp h₂
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.optional kw).combine
        ((h.child subjectRel).combine (h.optional ty))
    case CallExpression =>
      obtain ⟨_, ha, rest⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, hb, rfl⟩ := Option.map_eq_some_iff.mp rest
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children, show (Full.Kind.callExpression != Full.Kind.identifier) = true by rfl,
        ← Bool.and_assoc, Full.Node.callTarget_complete] using!
        (h.child ha).combine (h.items hb)
    case TaggedTemplateExpression =>
      obtain ⟨_, ha, rest⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, hb, rfl⟩ := Option.map_eq_some_iff.mp rest
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children, show (Full.Kind.taggedTemplateExpression != Full.Kind.identifier) = true by rfl,
        ← Bool.and_assoc, Full.Node.callTarget_complete] using!
        (h.child ha).combine (h.child hb)
    case EnumDeclaration =>
      obtain ⟨_, hi, rest⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, hm, rfl⟩ := Option.map_eq_some_iff.mp rest
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.child hi).combine (h.items hm)
    case ModuleDeclaration =>
      obtain ⟨_, hi, rest⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, hv, rfl⟩ := Option.map_eq_some_iff.mp rest
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.child hi).combine (h.optional hv)
    case EnumMember =>
      obtain ⟨_, hi, rest⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, hv, rfl⟩ := Option.map_eq_some_iff.mp rest
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.child hi).combine (h.optional hv)
    case TypeReference | TypeQuery =>
      obtain ⟨_, ha, rest⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, hb, rfl⟩ := Option.map_eq_some_iff.mp rest
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.child ha).combine (h.optionalItems hb)
    case NewExpression =>
      obtain ⟨_, ha, rest⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, hb, rfl⟩ := Option.map_eq_some_iff.mp rest
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children, show (Full.Kind.newExpression != Full.Kind.identifier) = true by rfl,
        ← Bool.and_assoc, Full.Node.callTarget_complete] using!
        (h.child ha).combine (h.optionalItems hb)
    case JsxOpeningElement | JsxSelfClosingElement =>
      obtain ⟨_, hn, rest⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, ht, last⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, ha, rfl⟩ := Option.map_eq_some_iff.mp last
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using!
        (h.child hn).combine ((h.optionalItems ht).combine (h.child ha))
    case JsxElement | JsxFragment =>
      obtain ⟨_, ho, rest⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, hi, last⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, hc, rfl⟩ := Option.map_eq_some_iff.mp last
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.child ho).combine ((h.items hi).combine (h.child hc))
    case JsxAttribute =>
      obtain ⟨_, hn, rest⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, hi, rfl⟩ := Option.map_eq_some_iff.mp rest
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.child hn).combine (h.optional hi)
    case JsxExpression | ImportClause | YieldExpression =>
      obtain ⟨_, ha, rest⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, hb, rfl⟩ := Option.map_eq_some_iff.mp rest
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.optional ha).combine (h.optional hb)
    case ImportSpecifier | ExportSpecifier =>
      obtain ⟨_, ha, rest⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, hb, rfl⟩ := Option.map_eq_some_iff.mp rest
      apply matches_plain rfl
      erw [Full.Node.completeNames_mk]
      simpa [Full.Fields.children] using! (h.optional ha).combine (h.child hb)
    all_goals first
      | cases hd; exact matches_empty rfl rfl rfl
      | obtain ⟨_, hi, rfl⟩ := Option.map_eq_some_iff.mp hd
        apply matches_plain rfl
        erw [Full.Node.completeNames_mk]
        simpa [Full.Fields.children] using! h.child hi
      | obtain ⟨_, ha, rest⟩ := Option.bind_eq_some_iff.mp hd
        obtain ⟨_, hb, rfl⟩ := Option.map_eq_some_iff.mp rest
        apply matches_plain rfl
        erw [Full.Node.completeNames_mk]
        simpa [Full.Fields.children] using! (h.child ha).combine (h.child hb)
  next => contradiction

theorem inspect_spec {src : Source} {t : Table} {table : full.Table} {n : full.Node} {v : Full.Node}
    (h : Valid t table) (hd : decodeNode src table n = some v) :
    inspect t n ⦃ s => Matches t.base.val s v ⦄ := by
  cases eq : family n.kind with
  | classes => exact inspect_classes h hd eq
  | signature => exact inspect_signature h hd eq
  | statement => exact inspect_statement h hd eq
  | other => exact inspect_other h hd eq

end seedbed_typescript.parser.full.names
