import Proofs.TypeScript.Parser.FullArena
import Spec.TypeScript.Full.AttributeWord
import Spec.TypeScript.Full.CallEval
import Spec.TypeScript.Full.DeclarationBare
import Spec.TypeScript.Full.HeritageWord
import Spec.TypeScript.Full.ModifierEval
import Spec.TypeScript.Full.Operator
import Spec.TypeScript.Full.Rules.Arrow
import Spec.TypeScript.Full.Rules.ImportClause
import Spec.TypeScript.Full.TypeKeywordEval
import Spec.TypeScript.Full.ModifierListKinds
import Spec.TypeScript.Full.ClassBare
import Spec.TypeScript.Full.TypeMemberRun
import Spec.TypeScript.Full.TypePrefixOp
open Aeneas Aeneas.Std

namespace seedbed_typescript.parser.full

open Spec.TypeScript

def DeclarationKind.spec : DeclarationKind → Full.DeclarationKind
  | .Var => .var
  | .Let => .letBinding
  | .Const => .const
  | .Using => .usingResource
  | .AwaitUsing => .awaitUsing

abbrev Table := List (Option Full.Node)

def resolve (t : Table) (i : NodeId) : Option Full.Node :=
  t[i.val]?.join

def resolveConditional (t : Table) (test question yes colon no : NodeId) :
    Option (Full.Fields Full.Node Full.Kind.conditionalExpression.layout) := do
  let condition ← resolve t test
  let q ← resolve t question
  let middle ← resolve t yes
  let c ← resolve t colon
  let right ← resolve t no
  return .child condition (.child q (.child middle (.child c (.child right (.derived (.derived .nil))))))

def decodeMeta (key : token.TokenKind) (child : Full.Node) (span : Span) (flags : Full.Flags) :
    Option Full.Node :=
  if specTokenKind key = .kwNew then
    some (.mk span .metaProperty (.token .kwNew (by decide) (.child child .nil)) flags)
  else if specTokenKind key = .kwImport then
    some (.mk span .metaProperty (.token .kwImport (by decide) (.child child .nil)) flags)
  else none

def resolveOptional (t : Table) : Option NodeId → Option (Option Full.Node)
  | none => some none
  | some i => (resolve t i).map some

def resolveSimpleArrow (t : Table) (pos : Usize) (modifier : Option NodeId)
    (start : Usize) (parameter marker body : NodeId) :
    Option (Full.Fields Full.Node Full.Kind.arrowFunction.layout) := do
  let mods ← resolveOptional t modifier
  let param ← resolve t parameter
  let arrow ← resolve t marker
  let value ← resolve t body
  return .optionalMany (mods.map (Full.arrowSingleton pos.val))
    (.optionalMany none (.many (Full.arrowSingleton start.val param)
      (.optional none (.child arrow (.child value (.derived .nil))))))

abbrev resolveMany (t : Table) (ids : List NodeId) : Option (List Full.Node) :=
  ids.mapM (resolve t)

def resolveItems (src : Source) (t : Table) (xs : Items) : Option (Initial.Items Full.Node) :=
  if xs.span.start.val ≤ xs.span.stop.val ∧ xs.span.stop.val ≤ src.length then
    (resolveMany t xs.values.val).map fun vs => ⟨specSpan xs.span, vs, xs.trailing_comma⟩
  else none

def resolveOptionalItems (src : Source) (t : Table) :
    Option Items → Option (Option (Initial.Items Full.Node))
  | none => some none
  | some xs => (resolveItems src t xs).map some

def resolveAccess (src : Source) (t : Table) : Access → Option Full.Access
  | .Call none args => (resolveItems src t args).map .call
  | .Call (some types) args => (resolveItems src t types).bind fun ts =>
    (resolveItems src t args).map (.genericCall ts)
  | .Tagged none tpl => (resolve t tpl).map .tagged
  | .Tagged (some types) tpl => (resolveItems src t types).bind fun ts =>
    (resolve t tpl).map (.genericTagged ts)
  | .Property i => (resolve t i).map .property
  | .Element i => (resolve t i).map .element
  | .NonNull => some .nonNull

def resolveIndexSignature (src : Source) (t : Table) (parameters : Items) (result : Option NodeId) :
    Option (Full.Fields Full.Node Full.Kind.indexSignature.layout) := do
  let ps ← resolveItems src t parameters
  let ty ← resolveOptional t result
  return .optionalMany none (.many ps (.optional ty (.derived .nil)))

def resolveCallSignature (src : Source) (t : Table) (types : Option Items)
    (parameters : Items) (result : Option NodeId) :
    Option (Full.Fields Full.Node Full.Kind.callSignature.layout) := do
  let ts ← resolveOptionalItems src t types
  let ps ← resolveItems src t parameters
  let ty ← resolveOptional t result
  return .optionalMany ts (.many ps (.optional ty (.derived .nil)))

def resolveMethodSignature (src : Source) (t : Table) (key : NodeId) (question : Option NodeId)
    (types : Option Items) (ps : Items) (ty : Option NodeId) :
    Option (Full.Fields Full.Node Full.Kind.methodSignature.layout) := do
  let k ← resolve t key
  let q ← resolveOptional t question
  let ts ← resolveOptionalItems src t types
  let args ← resolveItems src t ps
  let result ← resolveOptional t ty
  return .optionalMany none (.child k (.optional q (.optionalMany ts
    (.many args (.optional result (.derived .nil))))))

def resolvePropertySignature (t : Table) (key : NodeId) (question ty init : Option NodeId) :
    Option (Full.Fields Full.Node Full.Kind.propertySignature.layout) := do
  let k ← resolve t key
  let q ← resolveOptional t question
  let a ← resolveOptional t ty
  let value ← resolveOptional t init
  return .optionalMany none (.child k (.optional q (.optional a (.optional value .nil))))

def resolveAccessor (src : Source) (t : Table) (key : NodeId) (types : Option Items)
    (parameters : Items) (ty body : Option NodeId) :
    Option (Full.Fields Full.Node Full.Kind.getAccessor.layout) := do
  let n ← resolve t key
  let ts ← resolveOptionalItems src t types
  let ps ← resolveItems src t parameters
  let value ← resolveOptional t ty
  let block ← resolveOptional t body
  return .optionalMany none (.child n (.optionalMany ts
    (.many ps (.optional value (.optional block (.derived .nil))))))

def functionStar (ctx : Context) (star : Option text.Span) : Option Full.Node :=
  star.map fun s => .mk (specSpan s) .asteriskToken .nil (fullFlags ctx)

def objectQuestion (ctx : Context) (span : Option text.Span) : Option Full.Node :=
  span.map fun s => .mk (specSpan s) .questionToken .nil (fullFlags ctx)

def objectBang (ctx : Context) (span : Option text.Span) : Option Full.Node :=
  span.map fun s => .mk (specSpan s) .exclamationToken .nil (fullFlags ctx)

def objectEqual (ctx : Context) (span : Option text.Span) : Option Full.Node :=
  span.map fun s => .mk (specSpan s) .equalsToken .nil (fullFlags ctx)

def resolveObjectValue (src : Source) (t : Table) (ctx : Context) (mods : Option Items)
    (field : ObjectField) (value : NodeId) :
    Option (Full.Fields Full.Node Full.Kind.propertyAssignment.layout) := do
  let ms ← resolveOptionalItems src t mods
  let key ← resolve t field.name
  let v ← resolve t value
  return .optionalMany ms (.child key (.optional (objectQuestion ctx field.question)
    (.optional (objectBang ctx field.bang) (.child v .nil))))

def resolveShortValue (src : Source) (t : Table) (ctx : Context) (mods : Option Items)
    (field : ObjectField) (equal : Option text.Span) (value : Option NodeId) :
    Option (Full.Fields Full.Node Full.Kind.shorthandPropertyAssignment.layout) := do
  let ms ← resolveOptionalItems src t mods
  let key ← resolve t field.name
  let v ← resolveOptional t value
  return .optionalMany ms (.child key (.optional (objectQuestion ctx field.question)
    (.optional (objectBang ctx field.bang) (.optional (objectEqual ctx equal) (.optional v .nil)))))

def resolveValueAccessor (src : Source) (t : Table) (mods : Option Items) (key : NodeId)
    (tail : ObjectBody) : Option (Full.Fields Full.Node Full.Kind.getAccessor.layout) := do
  let ms ← resolveOptionalItems src t mods
  let k ← resolve t key
  let ts ← resolveOptionalItems src t tail.types
  let ps ← resolveItems src t tail.parameters
  let ty ← resolveOptional t tail.result
  let b ← resolveOptional t tail.body
  return .optionalMany ms (.child k (.optionalMany ts
    (.many ps (.optional ty (.optional b (.derived .nil))))))

def resolveObjectMethod (src : Source) (t : Table) (ctx : Context) (mods : Option Items)
    (star : Option text.Span) (field : ObjectField) (tail : ObjectBody) :
    Option (Full.Fields Full.Node Full.Kind.methodDeclaration.layout) := do
  let ms ← resolveOptionalItems src t mods
  let key ← resolve t field.name
  let ts ← resolveOptionalItems src t tail.types
  let ps ← resolveItems src t tail.parameters
  let ty ← resolveOptional t tail.result
  let b ← resolveOptional t tail.body
  return .optionalMany ms (.optional (functionStar ctx star) (.child key
    (.optional (objectQuestion ctx field.question) (.optional (objectBang ctx field.bang)
      (.optionalMany ts (.many ps (.optional ty (.optional b (.derived .nil)))))))))

def resolveClassField (t : Table) (ctx : Context) (key : NodeId)
    (q : Option text.Span) (bang ty init : Option NodeId) :
    Option (Full.Fields Full.Node Full.Kind.propertyDeclaration.layout) := do
  let k ← resolve t key
  let b ← resolveOptional t bang
  let a ← resolveOptional t ty
  let v ← resolveOptional t init
  return .optionalMany none (.child k (.optional (objectQuestion ctx q)
    (.optional b (.optional a (.optional v .nil)))))


def functionModifiers (ctx : Context) (pos : Usize) (modifier : Option text.Span) :
    Option (Initial.Items Full.Node) :=
  modifier.map fun s =>
    ⟨⟨pos.val, s.stop.val⟩, [.mk (specSpan s) .asyncKeyword .nil (fullFlags ctx)], false⟩

def resolveFunctionDeclaration (src : Source) (t : Table) (ctx : Context)
    (fields : FunctionFields) (body : Option NodeId) :
    Option (Full.Fields Full.Node Full.Kind.functionDeclaration.layout) := do
  let ident ← resolveOptional t fields.name
  let types ← resolveOptionalItems src t fields.types
  let args ← resolveItems src t fields.parameters
  let ty ← resolveOptional t fields.result
  let block ← resolveOptional t body
  return .optionalMany none (.optional (functionStar ctx fields.star) (.optional ident
    (.optionalMany types (.many args (.optional ty (.optional block (.optionalMany none .nil)))))))

def resolveFunctionExpression (src : Source) (t : Table) (ctx : Context) (pos : Usize)
    (modifier : Option text.Span) (fields : FunctionFields) (body : NodeId) :
    Option (Full.Fields Full.Node Full.Kind.functionExpression.layout) := do
  let inner := { ctx with decorator := false, allow_arrow_return := true }
  let ident ← resolveOptional t fields.name
  let types ← resolveOptionalItems src t fields.types
  let args ← resolveItems src t fields.parameters
  let ty ← resolveOptional t fields.result
  let block ← resolve t body
  return .optionalMany (functionModifiers inner pos modifier)
    (.optional (functionStar inner fields.star) (.optional ident (.optionalMany types
      (.many args (.optional ty (.child block (.derived .nil)))))))

def resolveClass (src : Source) (t : Table) (mods : Option Items) (id : Option NodeId)
    (ts cs : Option Items) (ms : Items) :
    Option (Full.Fields Full.Node Full.Kind.classDeclaration.layout) := do
  let front ← resolveOptionalItems src t mods
  let «name» ← resolveOptional t id
  let types ← resolveOptionalItems src t ts
  let bases ← resolveOptionalItems src t cs
  let members ← resolveItems src t ms
  return .optionalMany front (.optional «name» (.optionalMany types
    (.optionalMany bases (.many members .nil))))

def resolveFunctionType (src : Source) (t : Table) (typeParameters : Option Items)
    (parameters : Items) (result : NodeId) :
    Option (Full.Fields Full.Node Full.Kind.functionType.layout) := do
  let types ← resolveOptionalItems src t typeParameters
  let ps ← resolveItems src t parameters
  let value ← resolve t result
  return .optionalMany types (.many ps (.child value (.derived (.derived .nil))))

def resolveConstructorType (src : Source) (t : Table) (pos : Usize) (modifier : Option NodeId)
    (typeParameters : Option Items) (parameters : Items) (result : NodeId) :
    Option (Full.Fields Full.Node Full.Kind.constructorType.layout) := do
  let mods ← resolveOptional t modifier
  let types ← resolveOptionalItems src t typeParameters
  let ps ← resolveItems src t parameters
  let value ← resolve t result
  return .optionalMany (mods.map (Full.arrowSingleton pos.val))
    (.optionalMany types (.many ps (.child value (.derived .nil))))

def resolveParenArrow (src : Source) (t : Table) (pos : Usize) (modifier : Option NodeId)
    (typeParameters : Option Items) (parameters : Items) (result : Option NodeId) (marker body : NodeId) :
    Option (Full.Fields Full.Node Full.Kind.arrowFunction.layout) := do
  let mods ← resolveOptional t modifier
  let types ← resolveOptionalItems src t typeParameters
  let params ← resolveItems src t parameters
  let ty ← resolveOptional t result
  let arrow ← resolve t marker
  let value ← resolve t body
  return .optionalMany (mods.map (Full.arrowSingleton pos.val))
    (.optionalMany types (.many params
      (.optional ty (.child arrow (.child value (.derived .nil))))))

def resolveParameter (src : Source) (t : Table) (modifiers : Option Items)
    (dots : Option NodeId) (bindingId : NodeId) (question ty init : Option NodeId) :
    Option (Full.Fields Full.Node Full.Kind.parameter.layout) := do
  let mods ← resolveOptionalItems src t modifiers
  let rest ← resolveOptional t dots
  let binding ← resolve t bindingId
  let marker ← resolveOptional t question
  let annotation ← resolveOptional t ty
  let value ← resolveOptional t init
  return .optionalMany mods (.optional rest (.optional (some binding)
    (.optional marker (.optional annotation (.optional value .nil)))))

def addModifiers (mods : Initial.Items Full.Node) :
    Full.Node → Option (Full.Fields Full.Node Full.Kind.parameter.layout)
  | .mk _ .parameter (.optionalMany _ fs) _ => some (.optionalMany (some mods) fs)
  | _ => none

def resolveModifiedClass (src : Source) (t : Table) (span : Span) (flags : Full.Flags)
    (mods : Items) (i : NodeId) (declared : Bool) :
    Option Full.Node := do
  let ms ← resolveItems src t mods
  let n ← resolve t i
  if Full.modifierKinds ms.values = true ∧ Full.bareClassElement n = true ∧
      n.flags = flags ∧ (Full.applyClassModifiers ms n).span = span ∧
      declared = ms.values.any (fun m => m.kind == .declareKeyword) then
    some (Full.applyClassModifiers ms n)
  else none

theorem resolveModifiedClass_publish {src : Source} {t : Table} {span : Span}
    {flags : Full.Flags} {mods : Items} {i : NodeId} {declared : Bool}
    {ms : Initial.Items Full.Node} {n : Full.Node}
    (read : resolveItems src t mods = some ms) (found : resolve t i = some n)
    (kinds : Full.modifierKinds ms.values = true) (bare : Full.bareClassElement n = true)
    (context : n.flags = flags) (bounds : (Full.applyClassModifiers ms n).span = span)
    (cached : declared = ms.values.any (fun m => m.kind == .declareKeyword)) :
    resolveModifiedClass src t span flags mods i declared = some (Full.applyClassModifiers ms n) := by
  refine Option.bind_eq_some_iff.mpr ⟨ms, read, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨n, found, ?_⟩
  exact ite_eq_left ⟨kinds, bare, context, bounds, cached⟩

theorem resolveModifiedClass_some {src : Source} {t : Table} {span : Span} {flags : Full.Flags}
    {mods : Items}
    {i : NodeId} {v : Full.Node} {declared : Bool}
    (h : resolveModifiedClass src t span flags mods i declared = some v) :
    ∃ ms n, resolveItems src t mods = some ms ∧ resolve t i = some n ∧ Full.bareClassElement n = true ∧
      v.span = span ∧ v = Full.applyClassModifiers ms n := by
  obtain ⟨ms, ok, rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨n, hi, last⟩ := Option.bind_eq_some_iff.mp rest
  split at last
  next valid => cases last; exact ⟨ms, n, ok, hi, valid.2.1, valid.2.2.2.1, rfl⟩
  next => contradiction

theorem resolveModifiedClass_safe {src : Source} {t : Table} {span : Span} {flags : Full.Flags}
    {mods : Items} {i : NodeId} {v : Full.Node} {ms : Initial.Items Full.Node}
    {declared : Bool} (h : resolveModifiedClass src t span flags mods i declared = some v)
    (read : resolveItems src t mods = some ms) : Full.modifierKinds ms.values = true := by
  obtain ⟨_, eq, rest⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj (read.symm.trans eq)
  obtain ⟨_, _, last⟩ := Option.bind_eq_some_iff.mp rest
  split at last
  next valid => exact valid.1
  next => contradiction

def resolveConstructor (src : Source) (t : Table) (tail : ObjectBody) :
    Option (Full.Fields Full.Node Full.Kind.«constructor».layout) := do
  let ts ← resolveOptionalItems src t tail.types
  let ps ← resolveItems src t tail.parameters
  let ty ← resolveOptional t tail.result
  let b ← resolveOptional t tail.body
  return .optionalMany none (.optionalMany ts
    (.many ps (.optional ty (.optional b (.derived .nil)))))


def resolveModifiedDeclaration (src : Source) (t : Table) (span : Span)
    (mods : Items) (i : NodeId) (amb : Bool) :
    Option Full.Node := do
  let ms ← resolveItems src t mods
  let n ← resolve t i
  if Full.modifierKinds ms.values = true ∧ Full.bareDeclaration n = true ∧
      (Full.declarationModifiers (Full.styledModifiers ms amb) n).span = span then
    some (Full.declarationModifiers (Full.styledModifiers ms amb) n)
  else none

theorem resolveModifiedDeclaration_some {src : Source} {t : Table} {span : Span}
    {mods : Items}
    {i : NodeId} {amb : Bool} {v : Full.Node} (h : resolveModifiedDeclaration src t span mods i amb = some v) :
    ∃ ms n, resolveItems src t mods = some ms ∧ resolve t i = some n ∧ Full.bareDeclaration n = true ∧
      v.span = span ∧ v = Full.declarationModifiers (Full.styledModifiers ms amb) n := by
  obtain ⟨ms, ok, rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨n, hi, last⟩ := Option.bind_eq_some_iff.mp rest
  split at last
  next valid => cases last; exact ⟨ms, n, ok, hi, valid.2.1, valid.2.2, rfl⟩
  next => contradiction

theorem resolveModifiedDeclaration_safe {src : Source} {t : Table} {span : Span}
    {mods : Items} {i : NodeId} {amb : Bool} {v : Full.Node} {ms : Initial.Items Full.Node}
    (h : resolveModifiedDeclaration src t span mods i amb = some v)
    (read : resolveItems src t mods = some ms) : Full.modifierKinds ms.values = true := by
  obtain ⟨_, eq, rest⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj (read.symm.trans eq)
  obtain ⟨_, _, last⟩ := Option.bind_eq_some_iff.mp rest
  split at last
  next valid => exact valid.1
  next => contradiction

def resolveModifiedMember (src : Source) (t : Table) (span : Span) (flags : Full.Flags)
    (mods : Items) (i : NodeId) :
    Option Full.Node := do
  let ms ← resolveItems src t mods
  let n ← resolve t i
  if Full.bareMember n = true ∧ n.flags = flags ∧ (Full.applyMemberModifiers ms n).span = span then
    some (Full.applyMemberModifiers ms n)
  else none

theorem resolveModifiedMember_some {src : Source} {t : Table} {span : Span} {flags : Full.Flags}
    {mods : Items}
    {i : NodeId} {v : Full.Node} (h : resolveModifiedMember src t span flags mods i = some v) :
    ∃ ms n, resolveItems src t mods = some ms ∧ resolve t i = some n ∧ Full.bareMember n = true ∧
      v.span = span ∧ v = Full.applyMemberModifiers ms n := by
  obtain ⟨ms, ok, rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨n, hi, last⟩ := Option.bind_eq_some_iff.mp rest
  split at last
  next valid => cases last; exact ⟨ms, n, ok, hi, valid.1, valid.2.2, rfl⟩
  next => contradiction

def resolveModifiedParameter (src : Source) (t : Table) (modifiers : Items) (value : NodeId) :
    Option (Full.Fields Full.Node Full.Kind.parameter.layout) := do
  let mods ← resolveItems src t modifiers
  let child ← resolve t value
  addModifiers mods child

def resolveMappedType (src : Source) (t : Table) (ro : Option NodeId) (param : NodeId)
    («name» marker ty : Option NodeId) (ms : Items) :
    Option (Full.Fields Full.Node Full.Kind.mappedType.layout) :=
  (resolveOptional t ro).bind fun readonly => (resolve t param).bind fun p =>
    (resolveOptional t «name»).bind fun n => (resolveOptional t marker).bind fun q =>
      (resolveOptional t ty).bind fun v => (resolveItems src t ms).map fun members =>
        .optional readonly (.child p (.optional n (.optional q (.optional v (.many members .nil)))))

def resolveTypeParameter (src : Source) (t : Table) (modifiers : Option Items)
    (identifier : NodeId) (bound fallback expression : Option NodeId) :
    Option (Full.Fields Full.Node Full.Kind.typeParameter.layout) := do
  let mods ← resolveOptionalItems src t modifiers
  let id ← resolve t identifier
  let ty ← resolveOptional t bound
  let defaultType ← resolveOptional t fallback
  let expr ← resolveOptional t expression
  return .optionalMany mods (.child id (.optional ty (.optional defaultType (.optional expr .nil))))

def decodeUnary (key : token.TokenKind) (child : Full.Node) (span : Span) (flags : Full.Flags) :
    Option Full.Node :=
  if h : specTokenKind key ∈ [TokenKind.increment, .decrement, .plus, .minus, .tilde, .bang] then
    some (.mk span .prefixUnaryExpression (.token (specTokenKind key) h (.child child .nil)) flags)
  else none

def decodePostfix (key : token.TokenKind) (child : Full.Node) (span : Span) (flags : Full.Flags) :
    Option Full.Node :=
  if h : specTokenKind key ∈ [TokenKind.increment, .decrement] then
    some (.mk span .postfixUnaryExpression (.token (specTokenKind key) h (.child child .nil)) flags)
  else none

def TypeOperator.decode : TypeOperator → Full.TypePrefixOp
  | .Keyof => .keyof
  | .Unique => .unique
  | .Readonly => .readonly

def projectPhase : Full.ImportPhase → ImportPhase
  | .ordinary => .Ordinary
  | .typeOnly => .TypeOnly
  | .deferred => .Deferred

def decodePhase : ImportPhase → Full.ImportPhase
  | .Ordinary => .ordinary
  | .TypeOnly => .typeOnly
  | .Deferred => .deferred

theorem decode_projectPhase (p : Full.ImportPhase) : decodePhase (projectPhase p) = p := by
  cases p <;> rfl

def importOfFields : Full.Node → Option (Full.Fields Full.Node Full.Kind.importType.layout)
  | .mk _ .importType (.child arg (.optional attrs (.optional qualifier
      (.optionalMany args (.flag _ .nil))))) _ =>
    some (.child arg (.optional attrs (.optional qualifier (.optionalMany args (.flag true .nil)))))
  | _ => none

def loopList : Full.Node → Option (Full.Fields Full.Node Full.Kind.variableDeclarationList.layout × Full.Flags)
  | .mk _ .variableDeclarationList fs flags => some (fs, flags)
  | _ => none

def loopAwait (flags : Full.Flags) (aw : Option text.Span) : Option Full.Node :=
  aw.map (fun p => .mk (specSpan p) .awaitKeyword .nil flags)

def decodeNode (src : Source) (t : Table) (n : Node) : Option Full.Node :=
  if n.span.start.val ≤ n.span.stop.val ∧ n.span.stop.val ≤ src.length then
    let span := specSpan n.span
    let flags := fullFlags n.context
    match n.kind with
    | .Identifier => some (.mk span .identifier (.derived .nil) flags)
    | .PrivateIdentifier => some (.mk span .privateIdentifier (.derived .nil) flags)
    | .QuestionDotToken => some (.mk span .questionDotToken .nil flags)
    | .Optional e q action =>
      (resolve t e).bind fun left =>
      if left.span.start = span.start then
        (resolveOptional t q).bind fun question =>
        (resolveAccess src t action).map fun a =>
          Full.Suffix.build { flags with optionalChain := true } question left ⟨a, span.stop⟩
      else none
    | .IntrinsicKeyword => some (.mk span .intrinsicKeyword .nil flags)
    | .ThisType => some (.mk span .thisType .nil flags)
    | .JsDocFunctionType ps ret => (resolveItems src t ps).bind fun params =>
      (resolveOptional t ret).map fun result =>
        .mk span .jSDocFunctionType (.many params (.optional result (.derived .nil))) flags
    | .MissingTypeReference | .JsDocFunctionReference =>
      let child := Full.Node.mk span .identifier (.derived .nil) flags
      some (.mk span .typeReference (.child child (.optionalMany none .nil)) flags)
    | .AsyncKeyword => some (.mk span .asyncKeyword .nil flags)
    | .KeywordType k => Full.keywordNode (Full.primitiveSelect (specTokenKind k)) span flags
    | .TypeOperator op i => (resolve t i).map fun child =>
      .mk span .typeOperator (.token op.decode.token op.decode.valid (.child child .nil)) flags
    | .Modifier k => Full.keywordNode (Full.modifierSelect (specTokenKind k)) span flags
    | .ThisKeyword => some (.mk span .thisKeyword .nil flags)
    | .SuperKeyword => some (.mk span .superKeyword .nil flags)
    | .ImportKeyword => some (.mk span .importKeyword .nil flags)
    | .AssertsKeyword => some (.mk span .assertsKeyword .nil flags)
    | .ImportAttribute i j =>
      (resolve t i).bind fun key => (resolve t j).map fun value =>
        .mk span .importAttribute (.child key (.child value .nil)) flags
    | .ImportAttributes assertion xs multiline =>
      (resolveItems src t xs).map fun items =>
        .mk span .importAttributes (.token (Full.attributeWord assertion)
          (Full.attributeWord_mem assertion) (.many items (.flag multiline .nil))) flags
    | .ImportType i a n xs =>
      (resolve t i).bind fun arg => (resolveOptional t a).bind fun attrs =>
        (resolveOptional t n).bind fun qualifier => (resolveOptionalItems src t xs).map fun args =>
          .mk span .importType (.child arg (.optional attrs (.optional qualifier
            (.optionalMany args (.flag false .nil))))) flags
    | .TypeOfImport i =>
      (resolve t i).bind fun value => (importOfFields value).map fun fields =>
        .mk span .importType fields flags
    | .MappedType ro param «name» marker ty ms =>
      (resolveMappedType src t ro param «name» marker ty ms).map fun fields =>
        .mk span .mappedType fields flags
    | .TypePredicate modifier subject ty =>
      (resolveOptional t modifier).bind fun kw => (resolve t subject).bind fun subjectNode =>
        (resolveOptional t ty).map fun target =>
          .mk span .typePredicate (.optional kw (.child subjectNode (.optional target .nil))) flags
    | .NullKeyword => some (.mk span .nullKeyword .nil flags)
    | .TrueKeyword => some (.mk span .trueKeyword .nil flags)
    | .FalseKeyword => some (.mk span .falseKeyword .nil flags)
    | .NoSubstitutionTemplateLiteral =>
      some (.mk span .noSubstitutionTemplateLiteral Full.templateFields flags)
    | .TemplateHead => some (.mk span .templateHead Full.templateFields flags)
    | .TemplateMiddle => some (.mk span .templateMiddle Full.templateFields flags)
    | .TemplateTail => some (.mk span .templateTail Full.templateFields flags)
    | .TemplateExpression head spans =>
      (resolve t head).bind fun first => (resolveItems src t spans).map fun items =>
        .mk span .templateExpression (.child first (.many items .nil)) flags
    | .TemplateSpan value lit =>
      (resolve t value).bind fun child => (resolve t lit).map fun literal =>
        .mk span .templateSpan (.child child (.child literal .nil)) flags
    | .TemplateLiteralType head spans =>
      (resolve t head).bind fun first => (resolveItems src t spans).map fun items =>
        .mk span .templateLiteralType (.child first (.many items .nil)) flags
    | .TemplateLiteralTypeSpan value lit =>
      (resolve t value).bind fun child => (resolve t lit).map fun literal =>
        .mk span .templateLiteralTypeSpan (.child child (.child literal .nil)) flags
    | .LiteralType i => (resolve t i).map fun child => .mk span .literalType (.child child .nil) flags
    | .InferType i => (resolve t i).map fun child => .mk span .inferType (.child child .nil) flags
    | .TypeAssertionExpression i j =>
      (resolve t i).bind fun ty => (resolve t j).map fun value =>
        .mk span .typeAssertionExpression (.child ty (.child value .nil)) flags
    | .PrefixUnaryExpression k i => (resolve t i).bind fun child => decodeUnary k child span flags
    | .PostfixUnaryExpression k i => (resolve t i).bind fun child => decodePostfix k child span flags
    | .AwaitExpression i => (resolve t i).map fun child =>
      .mk span .awaitExpression (.child child .nil) flags
    | .DeleteExpression i => (resolve t i).map fun child =>
      .mk span .deleteExpression (.child child .nil) flags
    | .TypeOfExpression i => (resolve t i).map fun child =>
      .mk span .typeOfExpression (.child child .nil) flags
    | .VoidExpression i => (resolve t i).map fun child =>
      .mk span .voidExpression (.child child .nil) flags
    | .NumericLiteral => some (.mk span .numericLiteral (.derived (.derived .nil)) flags)
    | .BigIntLiteral => some (.mk span .bigIntLiteral (.derived .nil) flags)
    | .StringLiteral braced =>
      some (.mk span .stringLiteral (.derived (.derived (.flag braced .nil))) flags)
    | .RegularExpressionLiteral => some (.mk span .regularExpressionLiteral (.derived .nil) flags)
    | .ReturnStatement id => (resolveOptional t id).map fun child =>
      .mk span .returnStatement (.optional child .nil) flags
    | .ThrowStatement id => (resolve t id).map fun child =>
      .mk span .throwStatement (.child child .nil) flags
    | .ExpressionStatement id => (resolve t id).map fun child =>
      .mk span .expressionStatement (.child child .nil) flags
    | .IfStatement test yes no =>
      (resolve t test).bind fun condition =>
      (resolve t yes).bind fun positive =>
      (resolveOptional t no).map fun negative =>
        .mk span .ifStatement (.child condition (.child positive (.optional negative .nil))) flags
    | .WithStatement test id => (resolve t test).bind fun condition =>
      (resolve t id).map fun body => .mk span .withStatement (.child condition (.child body .nil)) flags
    | .LabeledStatement label id => (resolve t label).bind fun ident =>
      (resolve t id).map fun body => .mk span .labeledStatement (.child ident (.child body .nil)) flags
    | .WhileStatement test body =>
      (resolve t test).bind fun e =>
      (resolve t body).map fun stmt =>
        .mk span .whileStatement (.child e (.child stmt .nil)) flags
    | .DoStatement body test =>
      (resolve t body).bind fun stmt =>
      (resolve t test).map fun e =>
        .mk span .doStatement (.child stmt (.child e .nil)) flags
    | .ForStatement init test step body =>
      (resolveOptional t init).bind fun first =>
      (resolveOptional t test).bind fun condition =>
      (resolveOptional t step).bind fun update =>
      (resolve t body).map fun stmt =>
        .mk span .forStatement
          (.optional first (.optional condition (.optional update (.child stmt .nil)))) flags
    | .ForInStatement init expr body =>
      (resolve t init).bind fun first =>
      (resolve t expr).bind fun rhs =>
      (resolve t body).map fun stmt =>
        .mk span .forInStatement (.child first (.child rhs (.child stmt .nil))) flags
    | .ForOfStatement aw init expr body =>
      (resolve t init).bind fun first =>
      (resolve t expr).bind fun rhs =>
      (resolve t body).map fun stmt =>
        .mk span .forOfStatement
          (.optional (loopAwait flags aw) (.child first (.child rhs (.child stmt .nil)))) flags
    | .SwitchStatement test body =>
      (resolve t test).bind fun condition => (resolve t body).map fun block =>
        .mk span .switchStatement (.child condition (.child block (.flag false .nil))) flags
    | .ModuleBlock xs =>
      (resolveItems src t xs).map fun items => .mk span .moduleBlock (.many items .nil) flags
    | .ModuleDeclaration id body ns nested global =>
      (resolve t id).bind fun key => (resolveOptional t body).map fun child =>
        .mk span .moduleDeclaration (.optionalMany none (.child key (.optional child .nil)))
          {flags with namespaceKeyword := ns, nestedNamespace := nested, globalAugmentation := global}
    | .CaseBlock xs =>
      (resolveItems src t xs).map fun items => .mk span .caseBlock (.many items .nil) flags
    | .CaseClause test xs =>
      (resolve t test).bind fun condition => (resolveItems src t xs).map fun items =>
        .mk span .caseClause (.child condition (.many items .nil)) flags
    | .DefaultClause xs =>
      (resolveItems src t xs).map fun items => .mk span .defaultClause (.many items .nil) flags
    | .TryStatement body caught last =>
      (resolve t body).bind fun block =>
      (resolveOptional t caught).bind fun handler =>
      (resolveOptional t last).map fun finalBlock =>
        .mk span .tryStatement (.child block (.optional handler (.optional finalBlock .nil))) flags
    | .CatchClause decl body =>
      (resolveOptional t decl).bind fun variableNode => (resolve t body).map fun block =>
        .mk span .catchClause (.optional variableNode (.child block .nil)) flags
    | .BreakStatement id => (resolveOptional t id).map fun child =>
      .mk span .breakStatement (.optional child .nil) flags
    | .ContinueStatement id => (resolveOptional t id).map fun child =>
      .mk span .continueStatement (.optional child .nil) flags
    | .OmittedExpression => some (.mk span .omittedExpression .nil flags)
    | .SpreadElement i => (resolve t i).map fun child =>
      .mk span .spreadElement (.child child .nil) flags
    | .SpreadAssignment i => (resolve t i).map fun child =>
      .mk span .spreadAssignment (.child child .nil) flags
    | .Block xs multi => (resolveItems src t xs).map fun items =>
      .mk span .block (.many items (.flag multi .nil)) flags
    | .ArrayLiteralExpression xs multiLine => (resolveItems src t xs).map fun items =>
      .mk span .arrayLiteralExpression (.many items (.flag multiLine .nil)) flags
    | .ObjectLiteralExpression xs multiLine => (resolveItems src t xs).map fun items =>
      .mk span .objectLiteralExpression (.many items (.flag multiLine .nil)) flags
    | .IntersectionType xs => (resolveItems src t xs).map fun items =>
      .mk span .intersectionType (.many items .nil) flags
    | .UnionType xs => (resolveItems src t xs).map fun items =>
      .mk span .unionType (.many items .nil) flags
    | .TupleType xs => (resolveItems src t xs).map fun items =>
      .mk span .tupleType (.many items .nil) flags
    | .ModifiedClassMember mods i => resolveModifiedClass src t span flags mods i
        (n.context.class_member.any (·.declared))
    | .ClassStaticBlockDeclaration i =>
      (resolve t i).map fun v =>
        .mk span .classStaticBlockDeclaration (.optionalMany none (.child v .nil)) flags
    | .Constructor tail => (resolveConstructor src t tail).map fun fs =>
      .mk span .«constructor» fs flags
    | .PropertyDeclaration key q bang ty init =>
      (resolveClassField t n.context key q bang ty init).map fun fs =>
        .mk span .propertyDeclaration fs flags
    | .ModifiedDeclaration ms i amb => resolveModifiedDeclaration src t span ms i amb
    | .ModifiedTypeMember mods i => resolveModifiedMember src t span flags mods i
    | .TypeLiteral xs => (resolveItems src t xs).map fun items =>
      .mk span .typeLiteral (.many items .nil) flags
    | .MethodSignature key question types ps ty =>
      (resolveMethodSignature src t key question types ps ty).map fun fields =>
        .mk span .methodSignature fields flags
    | .PropertySignature key question ty init =>
      (resolvePropertySignature t key question ty init).map fun fields =>
        .mk span .propertySignature fields flags
    | .ArrayBindingPattern xs => (resolveItems src t xs).map fun items =>
      .mk span .arrayBindingPattern (.many items .nil) flags
    | .ObjectBindingPattern xs => (resolveItems src t xs).map fun items =>
      .mk span .objectBindingPattern (.many items .nil) flags
    | .ComputedPropertyName i => (resolve t i).map fun child =>
      .mk span .computedPropertyName (.child child .nil) flags
    | .ParenthesizedExpression i => (resolve t i).map fun child =>
      .mk span .parenthesizedExpression (.child child .nil) flags
    | .ParenthesizedType i => (resolve t i).map fun child =>
      .mk span .parenthesizedType (.child child .nil) flags
    | .VariableStatement id => (resolve t id).map fun group =>
      .mk span .variableStatement (.optionalMany none (.child group .nil)) flags
    | .LoopDeclarations id =>
      (resolve t id).bind fun child =>
      (loopList child).map fun pair =>
        .mk span .variableDeclarationList pair.1 {pair.2 with disallowIn := flags.disallowIn}
    | .VariableDeclarationList form xs missing => (resolveItems src t xs).map fun items =>
      .mk span .variableDeclarationList (.many items .nil)
        { flags with declarationKind := some form.spec, missingDeclarations := missing }
    | .VariableDeclaration id bang ty init =>
      (resolve t id).bind fun binding => (resolveOptional t bang).bind fun marker =>
        (resolveOptional t ty).bind fun annotation => (resolveOptional t init).map fun value =>
          .mk span .variableDeclaration
            (.child binding (.optional marker (.optional annotation (.optional value .nil)))) flags
    | .BindingElement dots property binding init =>
      (resolveOptional t dots).bind fun rest => (resolveOptional t property).bind fun key =>
        (resolve t binding).bind fun target => (resolveOptional t init).map fun value =>
          .mk span .bindingElement
            (.optional rest (.optional key (.child target (.optional value .nil)))) flags
    | .YieldExpression star operand => (resolveOptional t star).bind fun op =>
      (resolveOptional t operand).map fun child =>
        .mk span .yieldExpression (.optional op (.optional child .nil)) flags
    | .BinaryExpression lhs op rhs =>
      (resolve t lhs).bind fun left => (resolve t op).bind fun operator =>
        (resolve t rhs).map fun right =>
          .mk span .binaryExpression (.child left (.child operator (.child right .nil))) flags
    | .AsExpression lhs rhs =>
      (resolve t lhs).bind fun left => (resolve t rhs).map fun right =>
        .mk span .asExpression (.child left (.child right .nil)) flags
    | .SatisfiesExpression lhs rhs =>
      (resolve t lhs).bind fun left => (resolve t rhs).map fun right =>
        .mk span .satisfiesExpression (.child left (.child right .nil)) flags
    | .ConditionalType check bound yes no =>
      (resolve t check).bind fun a => (resolve t bound).bind fun b =>
      (resolve t yes).bind fun c => (resolve t no).map fun d =>
        .mk span .conditionalType (.child a (.child b (.child c (.child d .nil)))) flags
    | .ConditionalExpression test question yes colon no =>
      (resolveConditional t test question yes colon no).map fun fields =>
        .mk span .conditionalExpression fields flags
    | .SimpleArrow pos modifier start parameter marker body =>
      (resolveSimpleArrow t pos modifier start parameter marker body).map fun fields =>
        .mk span .arrowFunction fields flags
    | .ParenArrow pos modifier typeParameters parameters result marker body =>
      (resolveParenArrow src t pos modifier typeParameters parameters result marker body).map fun fields =>
        .mk span .arrowFunction fields flags
    | .EqualsGreaterThanToken => some (.mk span .equalsGreaterThanToken .nil flags)
    | .IndexSignature parameters result =>
      (resolveIndexSignature src t parameters result).map fun fields =>
        .mk span .indexSignature fields flags
    | .CallSignature types parameters result =>
      (resolveCallSignature src t types parameters result).map fun fields =>
        .mk span .callSignature fields flags
    | .ConstructSignature types parameters result =>
      (resolveCallSignature src t types parameters result).map fun fields =>
        .mk span .constructSignature fields flags
    | .GetAccessor key types parameters ty body =>
      (resolveAccessor src t key types parameters ty body).map fun fields =>
        .mk span .getAccessor fields flags
    | .SetAccessor key types parameters ty body =>
      (resolveAccessor src t key types parameters ty body).map fun fields =>
        .mk span .setAccessor fields flags
    | .TypeAliasDeclaration ident params body =>
      (resolve t ident).bind fun key =>
        (resolveOptionalItems src t params).bind fun types =>
          (resolve t body).map fun ty => .mk span .typeAliasDeclaration
            (.optionalMany none (.child key (.optionalMany types (.child ty .nil)))) flags
    | .PropertyAssignment ms field value =>
      (resolveObjectValue src t n.context ms field value).map fun fs =>
        .mk span .propertyAssignment fs flags
    | .ShorthandPropertyAssignment ms field equal value =>
      (resolveShortValue src t n.context ms field equal value).map fun fs =>
        .mk span .shorthandPropertyAssignment fs flags
    | .ValueGetter ms key body =>
      (resolveValueAccessor src t ms key body).map fun fs => .mk span .getAccessor fs flags
    | .ValueSetter ms key body =>
      (resolveValueAccessor src t ms key body).map fun fs => .mk span .setAccessor fs flags
    | .MethodDeclaration ms star field body =>
      (resolveObjectMethod src t n.context ms star field body).map fun fs =>
        .mk span .methodDeclaration fs flags
    | .FunctionDeclaration fields body =>
      (resolveFunctionDeclaration src t n.context fields body).map fun fs =>
        .mk span .functionDeclaration fs flags
    | .FunctionExpression pos modifier fields body =>
      (resolveFunctionExpression src t n.context pos modifier fields body).map fun fs =>
        .mk span .functionExpression fs flags
    | .FunctionType typeParameters parameters result =>
      (resolveFunctionType src t typeParameters parameters result).map fun fields =>
        .mk span .functionType fields flags
    | .ConstructorType pos modifier typeParameters parameters result =>
      (resolveConstructorType src t pos modifier typeParameters parameters result).map fun fields =>
        .mk span .constructorType fields flags
    | .DebuggerStatement => some (.mk span .debuggerStatement .nil flags)
    | .EmptyStatement => some (.mk span .emptyStatement .nil flags)
    | .SemicolonClassElement => some (.mk span .semicolonClassElement .nil flags)
    | .DotDotDotToken => some (.mk span .dotDotDotToken .nil flags)
    | .ExclamationToken => some (.mk span .exclamationToken .nil flags)
    | .QuestionToken => some (.mk span .questionToken .nil flags)
    | .ColonToken => some (.mk span .colonToken .nil flags)
    | .ReadonlyKeyword => some (.mk span .readonlyKeyword .nil flags)
    | .PlusToken => some (.mk span .plusToken .nil flags)
    | .MinusToken => some (.mk span .minusToken .nil flags)
    | .JsDocAllType => some (.mk span .jSDocAllType .nil flags)
    | .JsDocUnknownType => some (.mk span .jSDocUnknownType .nil flags)
    | .JsDocNamepathType => some (.mk span .jSDocNamepathType (.derived .nil) flags)
    | .Operator key =>
      (Full.BinaryOp.all.find? (fun op => specTokenKind key == op.token)).map fun op =>
        .mk span op.kind (by cases op <;> exact .nil) flags
    | .MetaProperty k i => (resolve t i).bind fun child => decodeMeta k child span flags
    | .JsxOpeningElement tagId types attrs =>
      (resolve t tagId).bind fun tag => (resolveOptionalItems src t types).bind fun args =>
        (resolve t attrs).map fun props =>
          .mk span .jsxOpeningElement (.child tag (.optionalMany args (.child props .nil))) flags
    | .JsxSelfClosingElement tagId types attrs =>
      (resolve t tagId).bind fun tag => (resolveOptionalItems src t types).bind fun args =>
        (resolve t attrs).map fun props =>
          .mk span .jsxSelfClosingElement (.child tag (.optionalMany args (.child props .nil))) flags
    | .JsxElement head xs last =>
      (resolve t head).bind fun first => (resolveItems src t xs).bind fun children =>
        (resolve t last).map fun closing =>
          .mk span .jsxElement (.child first (.many children (.child closing .nil))) flags
    | .JsxFragment head xs last =>
      (resolve t head).bind fun first => (resolveItems src t xs).bind fun children =>
        (resolve t last).map fun closing =>
          .mk span .jsxFragment (.child first (.many children (.child closing .nil))) flags
    | .JsxExpression dots e =>
      (resolveOptional t dots).bind fun marker => (resolveOptional t e).map fun value =>
        .mk span .jsxExpression (.optional marker (.optional value .nil)) flags
    | .JsxAttributes xs =>
      (resolveItems src t xs).map fun props => .mk span .jsxAttributes (.many props .nil) flags
    | .JsxAttribute tagId init =>
      (resolve t tagId).bind fun key => (resolveOptional t init).map fun value =>
        .mk span .jsxAttribute (.child key (.optional value .nil)) flags
    | .JsxSpreadAttribute id =>
      (resolve t id).map fun value => .mk span .jsxSpreadAttribute (.child value .nil) flags
    | .JsxText white =>
      some (.mk span .jsxText (.derived (.flag white .nil)) flags)
    | .JsxOpeningFragment => some (.mk span .jsxOpeningFragment .nil flags)
    | .JsxClosingFragment => some (.mk span .jsxClosingFragment .nil flags)
    | .JsxNamespacedName ns i =>
      (resolve t ns).bind fun left => (resolve t i).map fun right =>
        .mk span .jsxNamespacedName (.child left (.child right .nil)) flags
    | .PropertyAccessExpression e i =>
      (resolve t e).bind fun left => (resolve t i).map fun right =>
        .mk span .propertyAccessExpression (.child left (.optional none (.child right .nil))) flags
    | .ElementAccessExpression e i =>
      (resolve t e).bind fun left => (resolve t i).map fun right =>
        .mk span .elementAccessExpression (.child left (.optional none (.child right .nil))) flags
    | .NonNullExpression i => (resolve t i).map fun value =>
      .mk span .nonNullExpression (.child value .nil) flags
    | .ArrayType i => (resolve t i).map fun value =>
      .mk span .arrayType (.child value .nil) flags
    | .IndexedAccessType i j =>
      (resolve t i).bind fun base => (resolve t j).map fun index =>
        .mk span .indexedAccessType (.child base (.child index .nil)) flags
    | .RestType i => (resolve t i).map fun child =>
      .mk span .restType (.child child .nil) flags
    | .OptionalType i => (resolve t i).map fun child =>
      .mk span .optionalType (.child child .nil) flags
    | .NamedTupleMember dots label question ty =>
      (resolveOptional t dots).bind fun d => (resolve t label).bind fun id =>
        (resolveOptional t question).bind fun q => (resolve t ty).map fun child =>
          .mk span .namedTupleMember (.optional d (.child id (.optional q (.child child .nil)))) flags
    | .JsDocParameter «name» ty =>
      (resolveOptional t «name»).bind fun id => (resolve t ty).map fun child =>
        .mk span .parameter (.optionalMany none (.optional none (.optional id
          (.optional none (.optional (some child) (.optional none .nil)))))) flags
    | .JsDocVariadicType i => (resolve t i).map fun child =>
      .mk span .jSDocVariadicType (.child child .nil) flags
    | .JsDocOptionalType i => (resolve t i).map fun child =>
      .mk span .jSDocOptionalType (.child child .nil) flags
    | .JsDocNullableType i isPostfix => (resolve t i).map fun value =>
      .mk span .jSDocNullableType (.child value (.flag isPostfix .nil)) flags
    | .JsDocNonNullableType i isPostfix => (resolve t i).map fun value =>
      .mk span .jSDocNonNullableType (.child value (.flag isPostfix .nil)) flags
    | .ClassDeclaration id ts cs ms =>
      (resolveClass src t none id ts cs ms).map fun fs => .mk span .classDeclaration fs flags
    | .ClassExpression mods id ts cs ms =>
      (resolveClass src t mods id ts cs ms).map fun fs => .mk span .classExpression fs flags
    | .InterfaceDeclaration id ts cs ms =>
      (resolve t id).bind fun ident =>
        (resolveOptionalItems src t ts).bind fun types =>
          (resolveOptionalItems src t cs).bind fun clauses =>
            (resolveItems src t ms).map fun members => .mk span .interfaceDeclaration
              (.optionalMany none (.child ident (.optionalMany types
                (.optionalMany clauses (.many members .nil))))) flags
    | .HeritageClause isExtends xs => (resolveItems src t xs).map fun types =>
      .mk span .heritageClause (.token (Full.heritageWord isExtends)
        (Full.heritageWord_mem isExtends) (.many types .nil)) flags
    | .HeritageBase e => (resolve t e).map fun left =>
      .mk span .expressionWithTypeArguments (.child left (.optionalMany none .nil)) flags
    | .ExpressionWithTypeArguments e xs =>
      (resolve t e).bind fun left => (resolveItems src t xs).map fun types =>
        .mk span .expressionWithTypeArguments (.child left (.optionalMany (some types) .nil)) flags
    | .CallExpression e xs =>
      (resolve t e).bind fun left => (resolveItems src t xs).map fun args =>
        let target := left.callTarget none
        .mk span .callExpression
          (.child target.1 (.optional none (.optionalMany target.2 (.many args .nil)))) flags
    | .TaggedTemplateExpression e i =>
      (resolve t e).bind fun tag => (resolve t i).map fun body =>
        let target := tag.callTarget none
        .mk span .taggedTemplateExpression
          (.child target.1 (.optional none (.optionalMany target.2 (.child body .nil)))) flags
    | .EnumDeclaration i xs =>
      (resolve t i).bind fun ident =>
        (resolveItems src t xs).map fun members =>
          .mk span .enumDeclaration (.optionalMany none (.child ident (.many members .nil))) flags
    | .EnumMember i x =>
      (resolve t i).bind fun key =>
        (resolveOptional t x).map fun init =>
          .mk span .enumMember (.child key (.optional init .nil)) flags
    | .TypeReference i xs =>
      (resolve t i).bind fun subject => (resolveOptionalItems src t xs).map fun args =>
        .mk span .typeReference (.child subject (.optionalMany args .nil)) flags
    | .TypeQuery i xs =>
      (resolve t i).bind fun subject => (resolveOptionalItems src t xs).map fun args =>
        .mk span .typeQuery (.child subject (.optionalMany args .nil)) flags
    | .NewExpression e xs =>
      (resolve t e).bind fun ctor => (resolveOptionalItems src t xs).map fun args =>
        let target := ctor.callTarget none
        .mk span .newExpression (.child target.1 (.optionalMany target.2 (.optionalMany args .nil))) flags
    | .JsxClosingElement i =>
      (resolve t i).map fun child => .mk span .jsxClosingElement (.child child .nil) flags
    | .ExportAssignment equals i =>
      (resolve t i).map fun child =>
        .mk span .exportAssignment (.optionalMany none (.flag equals (.child child .nil))) flags
    | .ExternalModuleReference i =>
      (resolve t i).map fun child =>
        .mk span .externalModuleReference (.child child .nil) flags
    | .ImportEqualsDeclaration i typed j =>
      (resolve t i).bind fun key => (resolve t j).map fun target =>
        .mk span .importEqualsDeclaration
          (.optionalMany none (.child key (.flag typed (.child target .nil)))) flags
    | .ImportDeclaration c srcId a =>
      (resolveOptional t c).bind fun clause => (resolve t srcId).bind fun source =>
        (resolveOptional t a).map fun attrs =>
          .mk span .importDeclaration (.optionalMany none
            (.optional clause (.child source (.derived (.optional attrs .nil))))) flags
    | .ExportDeclaration typed c srcId a =>
      (resolveOptional t c).bind fun clause => (resolveOptional t srcId).bind fun source =>
        (resolveOptional t a).map fun attrs =>
          .mk span .exportDeclaration (.optionalMany none (.flag typed
            (.optional clause (.optional source (.derived (.optional attrs .nil)))))) flags
    | .NamespaceExportDeclaration i =>
      (resolve t i).map fun child =>
        .mk span .namespaceExportDeclaration (.optionalMany none (.child child .nil)) flags
    | .QualifiedName l i =>
      (resolve t l).bind fun left => (resolve t i).map fun right =>
        .mk span .qualifiedName (.child left (.child right .nil)) flags
    | .ImportSpecifier typed property i =>
      (resolveOptional t property).bind fun key => (resolve t i).map fun child =>
        .mk span .importSpecifier (.flag typed (.optional key (.child child .nil))) flags
    | .ExportSpecifier typed property i =>
      (resolveOptional t property).bind fun key => (resolve t i).map fun child =>
        .mk span .exportSpecifier (.flag typed (.optional key (.child child .nil))) flags
    | .NamedImports xs =>
      (resolveItems src t xs).map fun items => .mk span .namedImports (.many items .nil) flags
    | .NamedExports xs =>
      (resolveItems src t xs).map fun items => .mk span .namedExports (.many items .nil) flags
    | .ImportClause p i j =>
      (resolveOptional t i).bind fun key => (resolveOptional t j).map fun group =>
        let phase := decodePhase p
        .mk span .importClause
          (.flag (phase == .typeOnly) (.optionalToken phase.token phase.token_allowed
            (.optional key (.optional group .nil)))) flags
    | .NamespaceImport i =>
      (resolve t i).map fun child => .mk span .namespaceImport (.child child .nil) flags
    | .NamespaceExport i =>
      (resolve t i).map fun child => .mk span .namespaceExport (.child child .nil) flags
    | .Decorator i =>
      (resolve t i).map fun child => .mk span .decorator (.child child .nil) flags
    | .Parameter modifiers dots bindingId question ty init =>
      (resolveParameter src t modifiers dots bindingId question ty init).map fun fields =>
        .mk span .parameter fields flags
    | .ModifiedParameter modifiers value =>
      (resolveModifiedParameter src t modifiers value).map fun fields =>
        .mk span .parameter fields flags
    | .TypeParameter modifiers identifier bound fallback expression =>
      (resolveTypeParameter src t modifiers identifier bound fallback expression).map fun fields =>
        .mk span .typeParameter fields flags
    | .ThisParameter stop ty =>
      let child := Full.Node.mk ⟨span.start, stop.val⟩ .identifier (.derived .nil) flags
      (resolveOptional t ty).map fun target =>
        .mk span .parameter (.optionalMany none (.optional none (.optional (some child)
          (.optional none (.optional target (.optional none .nil)))))) flags
    | .SingleParameter i =>
      (resolve t i).map fun child =>
        .mk span .parameter (.optionalMany none (.optional none (.optional (some child)
          (.optional none (.optional none (.optional none .nil)))))) flags
  else none

private def record (src : Source) (t : Table) (n : Node) : Table :=
  t ++ [decodeNode src t n]

def decode (src : Source) (xs : List Node) : Table :=
  xs.foldl (record src) []

def Means (src : Source) (a : Parser) (i : NodeId) (v : Full.Node) : Prop :=
  resolve (decode src a.nodes.val) i = some v

variable {src : Source} {xs ys : List Node} {a b : Parser}
  {i : NodeId} {v : Full.Node}

private theorem record_all (src : Source) (xs : List Node) (t : Table) :
    t <+: xs.foldl (record src) t ∧
      (xs.foldl (record src) t).length = t.length + xs.length := by
  induction xs generalizing t with
  | nil => simp
  | cons n xs ih =>
    obtain ⟨hp, hl⟩ := ih (record src t n)
    refine ⟨(List.prefix_append t [decodeNode src t n]).trans hp, ?_⟩
    rw [List.foldl_cons, hl]
    simp [record, Nat.add_assoc, Nat.add_comm 1]

@[simp]
theorem decode_length (src : Source) (xs : List Node) :
    (decode src xs).length = xs.length := by
  simpa [decode] using (record_all src xs []).2

theorem decode_prefix (src : Source) (h : xs <+: ys) : decode src xs <+: decode src ys := by
  obtain ⟨rest, rfl⟩ := h
  unfold decode
  rw [List.foldl_append]
  exact (record_all src rest _).1

theorem resolve_lt {t : Table} (h : resolve t i = some v) : i.val < t.length := by
  apply Nat.lt_of_not_ge
  intro hn
  simp [resolve, List.getElem?_eq_none hn] at h

theorem resolve_prefix (src : Source) (h : xs <+: ys) (hi : i.val < xs.length) :
    resolve (decode src ys) i = resolve (decode src xs) i := by
  obtain ⟨rest, he⟩ := decode_prefix src h
  rw [← he, resolve, List.getElem?_append_left (by simpa using hi)]
  rfl

theorem resolve_push (src : Source) (n : Node) (hi : i.val = xs.length) :
    resolve (decode src (xs ++ [n])) i = decodeNode src (decode src xs) n := by
  have hs : decode src (xs ++ [n]) = decode src xs ++ [decodeNode src (decode src xs) n] := by
    simp [decode, record, List.foldl_append]
  rw [hs, resolve, List.getElem?_append_right (by simp [hi])]
  simp [hi]

theorem Means.lt (h : Means src a i v) : i.val < a.nodes.val.length := by
  simpa using resolve_lt h

theorem Means.grow (h : Means src a i v) (hp : a.nodes.val <+: b.nodes.val) :
    Means src b i v := by
  rw [Means, resolve_prefix src hp h.lt]
  exact h

theorem Means.lookup (h : Means src a i v) :
    ∃ n, a.nodes.val[i.val]? = some n ∧
      decodeNode src (decode src (a.nodes.val.take i.val)) n = some v := by
  have hi := h.lt
  refine ⟨a.nodes.val[i.val], List.getElem?_eq_getElem hi, ?_⟩
  have hp : a.nodes.val.take i.val ++ [a.nodes.val[i.val]] <+: a.nodes.val := by
    refine ⟨a.nodes.val.drop (i.val + 1), ?_⟩
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hi,
      List.take_append_drop]
  have hl : i.val = (a.nodes.val.take i.val).length := by
    simp [Nat.min_eq_left hi.le]
  rw [← resolve_push src _ hl, ← resolve_prefix src hp (by simpa using hi)]
  exact h

theorem decodeNode_span {src : Source} {t : Table} {n : Node} {v : Full.Node}
    (hd : decodeNode src t n = some v) : v.span = specSpan n.span := by
  unfold decodeNode at hd
  split at hd
  next =>
    cases hk : n.kind <;> simp only [hk] at hd
    case ModifiedClassMember =>
      obtain ⟨_, _, _, _, _, span, _⟩ := resolveModifiedClass_some hd
      exact span
    case ModifiedDeclaration =>
      obtain ⟨_, _, _, _, _, span, _⟩ := resolveModifiedDeclaration_some hd
      exact span
    case ModifiedTypeMember =>
      obtain ⟨_, _, _, _, _, span, _⟩ := resolveModifiedMember_some hd
      exact span
    case Optional =>
      obtain ⟨left, _, rest⟩ := Option.bind_eq_some_iff.mp hd
      split at rest
      next eq =>
        obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp rest
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp tail
        rw [Full.Suffix.build_span, eq]
      next => contradiction
    all_goals first
      | cases hd; rfl
      | obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hd; rfl
      | exact Full.keywordNode_span hd
      | obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.mp hd
        obtain ⟨_, _, h₂⟩ := Option.bind_eq_some_iff.mp h₁
        obtain ⟨_, _, h₃⟩ := Option.bind_eq_some_iff.mp h₂
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h₃
        rfl
      | obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.mp hd
        obtain ⟨_, _, h₂⟩ := Option.bind_eq_some_iff.mp h₁
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h₂
        rfl
      | obtain ⟨_, _, hc⟩ := Option.bind_eq_some_iff.mp hd
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc
        rfl
      | obtain ⟨_, _, hc⟩ := Option.bind_eq_some_iff.mp hd
        unfold decodeUnary at hc
        split at hc <;> cases hc; rfl
      | obtain ⟨_, _, hc⟩ := Option.bind_eq_some_iff.mp hd
        unfold decodePostfix at hc
        split at hc <;> cases hc; rfl
      | obtain ⟨_, _, hc⟩ := Option.bind_eq_some_iff.mp hd
        unfold decodeMeta at hc
        split at hc
        · cases hc; rfl
        · split at hc <;> cases hc; rfl
  next => contradiction

theorem Means.bounds (h : Means src a i v) :
    v.span.start ≤ v.span.stop ∧ v.span.stop ≤ src.length := by
  obtain ⟨n, _, hd⟩ := h.lookup
  rw [decodeNode_span hd]
  unfold decodeNode at hd
  split at hd
  next hb => exact hb
  next => contradiction

theorem resolve_child {parent : NodeId}
    (h : resolve (decode src (a.nodes.val.take parent.val)) i = some v) :
    i.val < parent.val ∧ Means src a i v := by
  have hi : i.val < (a.nodes.val.take parent.val).length := by simpa using resolve_lt h
  refine ⟨Nat.lt_of_lt_of_le hi (List.length_take_le ..), ?_⟩
  rw [Means, resolve_prefix src (List.take_prefix ..) hi]
  exact h

theorem Means.identifier {n : text.Span} {ctx : Initial.Context}
    (hi : i.val = xs.length)
    (hn : a.nodes.val = xs ++ [⟨n, project ctx, .Identifier⟩])
    (hb : n.start.val ≤ n.stop.val ∧ n.stop.val ≤ src.length) :
    Means src a i (.inContext ctx (specSpan n) .identifier (.derived .nil)) := by
  rw [Means, hn, resolve_push src _ hi]
  simp [decodeNode, hb, fullFlags_project, Full.Node.inContext]

end seedbed_typescript.parser.full
