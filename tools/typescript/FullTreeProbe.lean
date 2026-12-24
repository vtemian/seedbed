import Lean.Data.Json
import Spec.TypeScript.Full.Checks
import Spec.TypeScript.Full.CheckSuite
import Spec.TypeScript.Full.DriverRun
import Spec.TypeScript.Full.FileBodies
import Spec.TypeScript.Full.Grammar
import Spec.TypeScript.Full.ModuleIndicator
import Spec.TypeScript.Full.PragmaFile
import Spec.TypeScript.Full.SourceFile
import Spec.TypeScript.Full.TreeExamples
import Spec.TypeScript.Lexical.LiteralProjection
import Spec.TypeScript.Lexical.TemplateProjection
open Lean (Json toJson)
open Spec.TypeScript Spec.TypeScript.Full
open Spec.TypeScript.Initial (Items)

private def role : Slot → String
  | .child _ => "child"
  | .optional _ => "optional"
  | .many _ => "many"
  | .optionalMany _ => "optionalMany"
  | .token .. => "token"
  | .optionalToken .. => "optionalToken"
  | .derived _ .attributesAlias => "attributesAlias"
  | .flag _ => "flag"
  | .derived _ .identifier => "identifier"
  | .derived _ .spelling => "spelling"
  | .derived _ .number => "number"
  | .derived _ .numericFlags => "numericFlags"
  | .derived _ .bigint => "bigint"
  | .derived _ .string => "string"
  | .derived _ .templateText => "templateText"
  | .derived _ .templateRaw => "templateRaw"
  | .derived _ .templateFlags => "templateFlags"
  | .derived _ .templateExtended => "templateExtended"
  | .derived _ .absent => "absent"

private def schema := kinds.map fun k => (k.name, k.fieldKeys, k.layout.map fun s => (s.name, role s))

private def rangeJson (span : Span) : Json := toJson (span.start, span.stop)

private def indicatorJson (src : Source) (nodes : List Node) : Json :=
  match fileModuleIndicator src nodes with
  | none => .null
  | some node => rangeJson node.span

private def declarationName : DeclarationKind → String
  | .var => "var"
  | .letBinding => "let"
  | .const => "const"
  | .usingResource => "using"
  | .awaitUsing => "awaitUsing"

private def flagsJson (f : Flags) : Json := .mkObj [
  ("ambient", toJson f.ambient), ("optionalChain", toJson f.optionalChain),
  ("disallowIn", toJson f.disallowIn), ("yieldContext", toJson f.yieldContext),
  ("decorator", toJson f.decorator), ("awaitContext", toJson f.awaitContext),
  ("disallowConditionalTypes", toJson f.disallowConditionalTypes),
  ("inWithStatement", toJson f.inWithStatement),
  ("possiblyContainsDynamicImport", toJson f.possiblyContainsDynamicImport),
  ("possiblyContainsImportMeta", toJson f.possiblyContainsImportMeta),
  ("namespaceKeyword", toJson f.namespaceKeyword), ("nestedNamespace", toJson f.nestedNamespace),
  ("globalAugmentation", toJson f.globalAugmentation),
  ("declarationKind", toJson (f.declarationKind.map declarationName)),
  ("missingDeclarations", toJson f.missingDeclarations)]

private def spelling (src : Source) (span : Span) : IO String := do
  let bytes := ByteArray.mk ((span.bytes src).map Nat.toUInt8).toArray
  let some raw := String.fromUTF8? bytes | throw (IO.userError "Invalid UTF-8 spelling")
  return raw

private def derivedJson (src : Source) (span : Span) (inAttribute : Bool) (value : Derived) : IO Json := do
  let template : IO TemplateLiteral := do
    let some t := replayTemplateLiteral src span | throw (IO.userError "Invalid template fragment")
    return t
  match value with
  | .absent => return .null
  | .attributesAlias => return .str "attributes"
  | .spelling | .number => return .str (← spelling src span)
  | .numericFlags =>
    let some n := replayNumber src span | throw (IO.userError "Invalid numeric literal span")
    return toJson (numericFlags n)
  | .bigint =>
    let some _ := replayBigInt src span | throw (IO.userError "Invalid BigInt literal span")
    return .str (← spelling src span)
  | .string =>
    if inAttribute && src[span.start - 1]? == some 61 then
      let .ok (some found) := jsxAttributeString src span.start
        | throw (IO.userError "Invalid JSX attribute string")
      unless found == span do throw (IO.userError "Invalid JSX attribute span")
      let raw ← spelling src span
      return toJson (raw, raw.toList.dropLast.tail.flatMap (fun c => utf16 c.toNat))
    let some s := replayStringLiteral src span | throw (IO.userError "Invalid string literal span")
    return toJson (← spelling src span, s.value)
  | .templateText => return toJson (← spelling src span, (← template).value src)
  | .templateRaw => return .str (← spelling src (← template).body)
  | .templateFlags => return toJson (templateFlags (← template))
  | .templateExtended => return if (← template).flags.escapes.braced then .bool true else .null
  | .identifier =>
    if span.start == span.stop then return toJson ("", "")
    let some values := replayName src span.start span.stop
      | throw (IO.userError "Invalid identifier spelling")
    if values.isEmpty then throw (IO.userError "Empty identifier")
    let chars ← values.mapM fun v =>
      if h : v.isValidChar then pure (Char.ofNatAux v h)
      else throw (IO.userError "Invalid identifier scalar")
    return toJson (← spelling src span, String.ofList chars)

private def itemsJson (xs : Items Node) (visit : (x : Node) → x ∈ xs.values → IO Json) :
    IO Json := do
  let values ← xs.values.attach.mapM fun x => visit x.val x.property
  return .mkObj [("span", rangeJson xs.span), ("values", toJson values),
    ("trailingComma", toJson xs.trailingComma)]

private def fieldsJson (render : Derived → IO Json) :
    {layout : List Slot} → (fs : Fields Node layout) →
    ((x : Node) → x ∈ fs.children → IO Json) → IO (List (String × Json))
  | _, .nil, _ => pure []
  | .child name :: _, .child x rest, visit => do
    let v ← visit x (by simp [Fields.children])
    let tail ← fieldsJson render rest fun y h => visit y (by simp [Fields.children, h])
    return (name, v) :: tail
  | .optional name :: _, .optional none rest, visit => do
    return (name, .null) :: (← fieldsJson render rest visit)
  | .optional name :: _, .optional (some x) rest, visit => do
    let v ← visit x (by simp [Fields.children])
    let tail ← fieldsJson render rest fun y h => visit y (by simp [Fields.children, h])
    return (name, v) :: tail
  | .many name :: _, .many xs rest, visit => do
    let v ← itemsJson xs fun x h => visit x (by simp [Fields.children, h])
    let tail ← fieldsJson render rest fun y h => visit y (by simp [Fields.children, h])
    return (name, v) :: tail
  | .optionalMany name :: _, .optionalMany none rest, visit => do
    return (name, .null) :: (← fieldsJson render rest visit)
  | .optionalMany name :: _, .optionalMany (some xs) rest, visit => do
    let v ← itemsJson xs fun x h => visit x (by simp [Fields.children, h])
    let tail ← fieldsJson render rest fun y h => visit y (by simp [Fields.children, h])
    return (name, v) :: tail
  | .token name _ :: _, .token k _ rest, visit => do
    return (name, .str k.name) :: (← fieldsJson render rest visit)
  | .optionalToken name _ :: _, .optionalToken k _ rest, visit => do
    return (name, toJson (k.map TokenKind.name)) :: (← fieldsJson render rest visit)
  | .flag name :: _, .flag b rest, visit => do
    let value : Json := if name == "isExportEquals" && !b then .null else .bool b
    return (name, value) :: (← fieldsJson render rest visit)
  | .derived name value :: _, .derived rest, visit => do
    return (name, ← render value) :: (← fieldsJson render rest visit)

private def emptyParameterChild (n : Node) (pos : Nat) : Bool :=
  n.kind == .parameter && ((n.atRole "dotDotDotToken").any (fun dots =>
    dots.kind == .dotDotDotToken && dots.span.stop == pos) ||
    (n.atRole "initializer").any (fun value =>
      value.kind == .identifier && value.span.start == pos && n.span.stop == pos))

private def treeJsonAt (src : Source) (allowEmpty : Nat → Bool) (inAttribute typeProbe : Bool) : Node → IO Json
  | .mk span kind fields flags => do
    if (kind == .identifier || kind == .privateIdentifier) && span.start == span.stop &&
        !(kind == .identifier && allowEmpty span.start) then
      throw (IO.userError "Unexpected empty identifier")
    let childEmpty := fun pos => (kind == .throwStatement && decide (pos <= span.stop)) ||
      (typeProbe && kind == .typeReference && span.start == span.stop && pos == span.stop) ||
      (typeProbe && kind == .qualifiedName && pos == span.stop) ||
      (typeProbe && kind == .typeParameter && span.start == span.stop && pos == span.stop) ||
      (typeProbe && emptyParameterChild (.mk span kind fields flags) pos)
    let values ← fieldsJson (derivedJson src span inAttribute) fields fun child _ =>
      treeJsonAt src childEmpty (kind == .jsxAttribute) typeProbe child
    return .mkObj [("kind", .str kind.name), ("span", rangeJson span),
      ("flags", flagsJson flags), ("fields", toJson values)]
termination_by root => sizeOf root
decreasing_by apply Node.child_lt; assumption

private def treeJson (src : Source) : Node → IO Json := treeJsonAt src (fun _ => false) false false

private def operatorText (op : BinaryOp) : IO String := do
  let raw := (ordinaryPunctuators.lookup op.token).map fun bytes =>
    String.ofList (bytes.map Char.ofNat)
  let some word := raw <|> op.token.word.map Word.text
    | throw (IO.userError s!"Unknown operator {op.token.name}")
  return word

private def operatorCases : IO (Array Json) := do
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    for op in BinaryOp.all do
      let word ← operatorText op
      let name := s!"operator{cases.size}.{ext}"
      let some kind := FileKind.ofName name | throw (IO.userError s!"Unknown file kind {name}")
      let ctx := Initial.Context.forFile kind false
      let text := s!"a {word} b"
      let src := Initial.ascii text
      let read := Initial.run grammar src (ranks.fuel src) .identifier_reference ctx
      let .hit a pos first := read 0 | throw (IO.userError text)
      let .ok t := Initial.scan src pos .normal ctx.mode | throw (IO.userError text)
      let .hit b stop last := read t.span.stop | throw (IO.userError text)
      unless t.kind == op.token && stop == src.length do throw (IO.userError text)
      let node := Node.binary ctx a op t.span b
      let trace := (first.tokens ++ [t] ++ last.tokens).map fun x => (x.goal.name, x.row)
      cases := cases.push (Json.mkObj [("name", .str name), ("text", .str text),
        ("token", .str op.token.name), ("tree", ← treeJson src node), ("trace", toJson trace)])
  return cases

private def markJson (m : Initial.Mark) : Json :=
  let rule := m.rule.name
  .arr #[.str (rule ++ "." ++ m.label), toJson m.start, toJson m.stop]

private def binaryPairs (assign : Bool) : IO (Array Json) := do
  let mut cases := #[]
  let entries := if assign then assignmentOps else BinaryOp.all.takeWhile (· != .comma)
  let ops ← entries.mapM operatorText
  for ext in ["ts", "tsx"] do
    for first in ops do
      for second in ops do
        let name := s!"pair{cases.size}.{ext}"
        let some kind := FileKind.ofName name | throw (IO.userError s!"Unknown file kind {name}")
        let ctx := Initial.Context.forFile kind false
        let text := s!"a {first} b {second} c"
        let src := Initial.ascii text
        let run := Initial.run grammar src (ranks.fuel src)
        let parsed : Initial.Reply Node :=
          if assign then run .assignment_expression ctx 0 else run .logical_or ctx 0
        let .hit n stop tr := parsed
          | throw (IO.userError s!"Expected binary expression in {text}")
        unless stop == src.length do throw (IO.userError s!"Incomplete expression in {text}")
        let trace := tr.tokens.map fun t => (t.goal.name, t.row)
        let tails := tr.marks.filter fun m => m.start == 1 || m.start == first.length + 4
        cases := cases.push (Json.mkObj [("name", .str name), ("text", .str text),
          ("tree", ← treeJson src n), ("trace", toJson trace), ("marks", toJson (tails.map markJson))])
  return cases

private def compositeTypeInputs : List String :=
  ["f<|A>(x)", "f<&A>(x)", "f<A|&B>(x)", "f<A | if>(x)", "f<| &A | B, F<C & D>,>(x)",
   "f<A | B>`x`", "f<A || B>(x)", "f<A && B>(x)", "f<A | +B>(x)", "f<A|B>+x"]

private def compositeTypeErrors : List (String × Nat) :=
  ["f<A|>(x)", "f<F<A|>>(x)", "f<A & & B>(x)", "f<A&|B>(x)", "f<A | (B |)>(x)",
   "f<A|, B>(x)", "f<A | /*🍐*/ >(x)", "f<|>(x)", "f<&>(x)", "f<A | | B>(x)"].map (·, 1110)

private def postfixTypeInputs : List String :=
  ["f<A[]>(x)", "f<A[][K | L][] >(x)", "f<A[\nT]>(x)", "f<A[-1n]>(x)", "f<A[-x]>(x)",
   "f<A[T,U]>(x)", "f<A\n[T]>(x)", "f<A[T]>+x", "f<T[(+1)]>(x)", "f<A[+x]>(x)"]

private def postfixTypeErrors : List (String × Nat) :=
  [("f<A[>(x)", 1005), ("f<A[T>(x)", 1005), ("f<A[T /*🍐*/>(x)", 1005), ("f<F<A[T>>(x)", 1005),
   ("f<(A[T)>(x)", 1005), ("f<A[(T]>(x)", 1005), ("f<A[T|]>(x)", 1110),
   ("f<A[T,B>(x)", 1005), ("f<A[,B>(x)", 1005)]

private def groupedTypeInputs : List String :=
  ["f<(+1)>(x)", "f<((+1))>(x)", "f<(-x)>(x)", "f<((-x))>(x)", "f<(-1)>+x",
   "f<(-1)>(x)", "f<((-1n))>(x)", "f<(- /*🍐*/ .25)>(x)", "f<((await)),(yield)>(x)",
   "f<((const)),(default),(export),(in),(#x)>(x)"]

private def typeOperatorInputs : List String :=
  ["f<keyof T>(x)", "f<readonly A[], unique symbol>(x)", "f<keyof\nA.B<T>[K]>(x)",
   "f<(keyof T)[K]>(x)", "f<keyof -1n>(x)", "f<A.k\\u0065yof>(x)", "f<keyof if>(x)",
   "f<keyof await, readonly yield[]>(x)", "f<readonly +A>(x)", "f<unique -x>(x)",
   "f<keyof>+x", "f<k\\u0065yof>+x", "f<keyof | A>+x"]

private def typeOperatorErrors : List (String × Nat) :=
  [("f<keyof>(x)", 1110), ("f<keyof | A>(x)", 1110), ("f<A[keyof]>(x)", 1110),
   ("f<(readonly)>(x)", 1110), ("f<keyof .X>(x)", 1110), ("f<readonly, A>(x)", 1110),
   ("f<keyof .X.Y<T>[]>(x)", 1110), ("f<keyof <T>>(x)", 1110), ("f<keyof .<T>>(x)", 1110),
   ("f<unique & A>(x)", 1110), ("f<F<keyof>>(x)", 1110), ("f<k\\u0065yof T>(x)", 1260),
   ("f<un\\u0069que symbol>(x)", 1260), ("f<r\\u{65}adonly T[]>(x)", 1260)]

private def typeQueryInputs : List String :=
  ["f<typeof f>(x)", "f<typeof f<T>>(x)", "f<typeof f<>>(x)", "f<typeof A.B<C<D>>>(x)",
   "f<typeof A.<T>>(x)", "f<typeof #x>(x)", "f<typeof if>(x)", "f<typeof await.yield<await,yield>>(x)",
   "f<typeof A\\u0062>(x)", "f<typeof (A)>(x)", "f<typeof A\n<T>>(x)", "f<typeof A>+x"]

private def typeQueryErrors : List (String × Nat) :=
  [("f<typeof>(x)", 1003), ("f<typeof .X>(x)", 1003), ("f<typeof A.#y>(x)", 1003),
   ("f<typeof [1]>(x)", 1003), ("f<typeof <T>>(x)", 1003), ("f<typeof, U>(x)", 1003),
   ("f<typeof | A>(x)", 1003), ("f<keyof typeof>(x)", 1003), ("f<type\\u006ff A>(x)", 1260),
   ("f<typeof A<,>>(x)", 1110)]

private def typeSuffixInputs : List String :=
  ["f<T!>(x)", "f<T?>(x)", "f<T!?>(x)", "f<T![]?>(x)", "f<A[K]?, T!>(x)",
   "f<T /*🍐*/ ?>(x)", "f<T? , U>(x)", "f<T??U>(x)", "f<T!=U>(x)", "f<T!>+x", "f<T\n!=U>(x)"]

private def typeSuffixErrors : List (String × Nat) :=
  [("f<T!,,U>(x)", 1110), ("f<T![K>(x)", 1005), ("f<A[T?>(x)", 1005), ("f<(T!>(x)", 1005)]

private def typePrefixInputs : List String :=
  ["f<*>(x)", "f<?>(x)", "f<?T>(x)", "f<? ?T>(x)", "f<!?>(x)", "f<!keyof<T>>(x)",
   "f<?&T>(x)", "f<?|T>(x)", "f<A<B<?>>>(x)", "f<*, ?, !T, ?A[] | U,>(x)", "f<!T>+x"]

private def typePrefixErrors : List (String × Nat) :=
  ["f<!>(x)", "f<A[?]>(x)", "f<! | A>(x)", "f<?|>(x)"].map (·, 1110)

private def typeLiteralInputs : List String :=
  ["f<{}>(x)", "f<{readonly x:T; m():U}>(x)"]

private def mappedTypeInputs : List String :=
  ["f<{[K in T]:U}>(x)", "f<{-readonly [K in T as K]+?:V}>(x)"]

private def templateTypeInputs : List String :=
  ["f<`a${T}${U}`>(x)", "f<`outer${`inner${T}`}`>(x)"]

private def importTypeInputs : List String :=
  ["f<import(\"m\").X<T>>(x)", "f<typeof import(\"m\", {with:{type:\"json\"}})>(x)"]

private def jsdocFunctionInputs : List String :=
  ["f<function(number):void>(x)", "f<function(module:pkg.T, U):T>(x)"]

private def functionTypeInputs : List String :=
  ["f<<T>(x:T)=>T>(g)", "f<() => T>(g)", "f<(x)=>T>(g)", "f<(...args:T[])=>T>(g)",
   "f<(public readonly x: T)=>U>(x)", "f<(static\nx)=>U>(x)", "f<(static static)=>T>(x)",
   "f<(readonly x)>(x)", "f<(readonly x)=>T>(x)", "f<<T>(@d x)=>T>(x)", "f<new (public ...x)=>T>(x)",
   "f<(x: /*π*/ T)=>T>(x)", "f<(x:?,y:U)=>T>(x)",
   "f<(x:T)=>x is T>(g)", "f<(x + y)>(g)", "f<(x)>+g", "f<A & (() => T)>(g)", "f<| (new() => T)>(g)"]

private def modifiedCallableErrors : List (String × Nat) :=
  [("f<(public x:T)>(x)", 1005), ("f<new (public ...x)>(x)", 1005), ("f<<T>(@d x)>(x)", 1005),
   ("f<(p\\u0075blic x)=>T>(x)", 1260), ("f<( /*🍐*/ public this)=>T>(x)", 1433),
   ("f<new (public this)=>T>(x)", 1433)] ++
  ["f<(x,public 1)=>T>(x)", "f<new (@d, y)=>T>(x)", "f<new (@d:T)=>T>(x)",
   "f<new (@d?:T=1)=>T>(x)", "f<new (@d export @e 1)=>T>(x)"].map (·, 1003) ++
  ["f<(x,public true)=>T>(x)", "f<new (const,y)=>T>(x)", "f<new (export: T)=>T>(x)",
   "f<new (in?=0,x)=>T>(x)", "f<new (default,y)=>T>(x)", "f<new (public /*🍐*/ true)=>T>(x)",
   "f<new (public const,y)=>T>(x)", "f<new (const x)=>T>(x)"].map (·, 1359)

private def callableParameterErrors : List (String × Nat) :=
  let separators := ["(x:T => T", "(T,U => T", "(T,U/*🍐*/ => T", "new (x:T => U", "<T>(x:T => U",
                     "(x:T y:U) => T", "(x:T /*🍐*/ y:U) => T", "new (x T) => U", "<T>(x T) => U",
                     "(x,...y=>T", "(this:T => T"]
  let keywords := ["void", "null", "typeof", "new", "true", "false", "import"]
  let others := ["|", "&", "\"s\"", "1", "1n", "*", "!", "`s`", "`a${", "<"]
  separators.map (fun s => ("f<" ++ s ++ ">(g)", 1005)) ++
    [("f<new ( => T>(g)", 1138), ("f<new (/*🍐*/ =>T>(g)", 1138)] ++
    keywords.map (fun s => ("f<(x," ++ s ++ ")=>T>(g)", 1359)) ++
    others.map (fun s => ("f<(x," ++ s ++ ")=>T>(g)", 1003))

private def parameterAnnotationErrors : List (String × Nat) :=
  ["(x:) => T", "(x:/*🍐*/)=> T", "(x:,y:U)=>T", "(this:)=>T", "(this: /*🍐*/,y)=>T", "(x:=1)=>T",
   "(x?:)=>T", "(x: =>T", "(x:", "(x: /*π*/", "(x:=> U", "(...x:)=>T", "new (x:)=>X", "[new (x:]",
   "(x:()=> )=>T", "(x:() => =v)=>T", "(x: () => => T", "(x:this is =v)=>T", "(x:asserts a is =v)=>T",
   "(x:A extends B ? T : =v)=>T", "(x: A extends B ? T : => U", "(x: T | =v)=>T", "(x: keyof =v)=>T",
   "(x:U & =v)=>T", "(x: U extends =v)=>T"].map (fun s => ("f<" ++ s ++ ">(x)", 1110))

private def parameterInitializerErrors : List (String × Nat) :=
  ["(x=) => T", "(x=, y)=>T", "(x= /*π*/,y)=>T", "(x?:T=)=>T", "new ([x=])=>T", "new ({x=})=>T",
   "<U>(x=)=>T", "(...xs:T[]=)=>T", "[new (x=]", "new ([x=,y])=>T", "<U>({x:y=})=>T", "(a,[x=])=>T",
   "(a,{x=})=>T", "(a,[x=,y])=>T", "new ({x=,y})=>T", "(x=,)=>T", "(x= /*🍐*/ )=>T", "(x?=)=>T",
   "(this:T,y=) => T", "(x=1, y=) => T", "(a, ...r=) => T"].map (fun s => ("f<" ++ s ++ ">(x)", 1109))

private def parameterNameErrors : List (String × Nat) :=
  let missing :=
    ["(.../*🍐*/)=>T", "(...:T)=>T", "(...? : T = v)=>U", "(...=v)=>T", "(...,y)=>T", "(...0)=>T",
     "(x,?)=>T", "(x,?:T)=>T", "(x,?=1)=>T", "(x,?,y)=>T", "(x,/*π*/ ?:T=y,z)=>T", "new (? : T)=>T",
     "<T>(?=v)=>T"]
  let keywords := ["(...this)=>T", "(...this:U)=>T", "(...false)=>T", "new (...this)=>T"]
  let privateNames :=
    ["(...#x?:T=v)=>T", "(x,#p)=>T", "new (#p)=>T", "(x, /*🍐*/ #p?:U=v)=>T", "<U>(#x:U)=>T",
     "(... /*🍐*/ #x:U, y)=>T"]
  missing.map (fun s => ("f<" ++ s ++ ">(x)", 1003)) ++
    keywords.map (fun s => ("f<" ++ s ++ ">(x)", 1359)) ++
    privateNames.map (fun s => ("f<" ++ s ++ ">(x)", 18009))

private def callableTailErrors : List (String × Nat) :=
  let delimiters :=
    ["(T,U", "()", "(x?)", "(x:T", "(x:T) /*🍐*/ U", "(x:T,)", "() x is Y", "() => new ()", "(),U",
     "new", "new Foo", "new => T", "new (x)", "new<T>", "new /*🍐*/ F<T>", "new() /*🍐*/ x is S",
     "abstract new", "abstract new<T> => T", "<T>", "<T> U", "<T> => T", "<T>(x:T", "<T>(x:T) T",
     "A extends B ? new : X", "[new]", "(new)", "T[new]", "new, T", "new.target", "() T extends S ? X : Y"]
  let results :=
    ["() =>", "new () => ", "() =>,T", "<T>()=> /*🍐*/ ", "abstract new<T>() => ", "(() => )", "F<() =>>"]
  delimiters.map (fun s => ("f<" ++ s ++ ">(x)", 1005)) ++
    results.map (fun s => ("f<" ++ s ++ ">(x)", 1110)) ++
    [("f<(x:T,>(x)", 1138), ("f<(a:X,(y)=>T>(x)", 1138)]

private def bareCallableErrors : List (String × Nat) :=
  [("f<| /*🍐*/ () => T>(x)", 1385), ("f<A | B | /*🍐*/ <T>()=>T>(g)", 1385),
   ("f<A | new() => T>(x)", 1386), ("f<A & () => T>(x)", 1387), ("f<F<A & () => T>>(g)", 1387),
   ("f<& new() => T>(x)", 1388), ("f<A & abstract new() => T>(x)", 1388)]

private def constructorTypeInputs : List String :=
  ["f<new () => T>(x)", "f<abstract new<T>(x:T)=>T>(x)", "f<new<>(...x:T[])=>U>(x)",
   "f<new(x:T)=>x is T>(x)", "f<abstract<T>>(x)", "f<new F()>(x)", "f<abstract>+x"]

private def constructorTypeErrors : List (String × Nat) :=
  ["f<n\\u0065w () => T>(x)", "f<abstr\\u{61}ct new () => T>(x)", "f<abstract n\\u0065w() => T>(x)"].map (·, 1260)

private def predicateInputs : List String :=
  ["f<this is T>(x)", "f<asserts x>(x)", "f<asserts this is T>(x)", "f<asserts x\nis T>(x)",
   "f<asserts await is yield>(x)", "f<asserts>(x)", "f<asserts>+x", "f<asserts + x>(x)"]

private def predicateErrors : List (String × Nat) :=
  [("f<this is>(x)", 1110), ("f<asserts x is>(x)", 1110), ("f<asserts #x>(x)", 18016),
   ("f<ass\\u0065rts x>(x)", 1260), ("f<asserts this i\\u0073 X>(x)", 1260)]

private def tupleInputs : List String :=
  ["f<[]>(x)", "f<[T?]>(x)", "f<[T, ...U[]]>(x)", "f<readonly [T?, ...U[],]>(x)",
   "f<[x?: T, ...rest: U[]]>(z)", "f<[...x?:...T?]>(z)", "f<[...if:T]>(z)", "f<[n\\u0075mber:T]>(z)",
   "f<[T]>+x", "f<[,T]>+x", "f<[T+U]>(x)"]

private def tupleErrors : List (String × Nat) :=
  [("f<[,T]>(x)", 1110), ("f<[T,,U]>(x)", 1110), ("f<[...]>(x)", 1110), ("f<[?]>(x)", 1110),
   ("f<[T U]>(x)", 1005), ("f<[T>(x)", 1005), ("f<[x:,...y:U]>(z)", 1110),
   ("f<[x?:]>(z)", 1110), ("f<[x:...]>(z)", 1110), ("f<[x:T y:U]>(z)", 1005), ("f<[x:T>(z)", 1005)]

private def inferInputs : List String :=
  ["f<infer U>(x)", "f<infer U extends A>(x)", "f<infer U extends A ? X : Y>(x)",
   "f<T extends infer U extends A ? U : never>(x)", "f<infer U extends (A extends B ? X : Y)>(x)",
   "f<infer U\nextends V>(x)", "f<infer await, infer yield>(x)", "f<infer>+x", "f<infer + U>(x)"]

private def inferErrors : List (String × Nat) :=
  [("f<infer>(x)", 1003), ("f<infer #x>(x)", 18016), ("f<infer extends A>(x)", 1359),
   ("f<infer U extends >(x)", 1110), ("f<A extends infer ? X : Y>(x)", 1003),
   ("f<inf\\u0065r U>(x)", 1260), ("f<infer U ext\\u0065nds A>(x)", 1260)]

private def conditionalTypeInputs : List String :=
  ["f<A extends B ? T : U>(x)", "f<A extends F<T extends U ? V : W> ? X : Y>(x)",
   "f<A extends B ? T : ?>(x)", "f<A extends B! ? ?T : U?>(x)",
   "f<A extends B ? T : U, V,>(x)", "f<A extends B ? T : U>`x`"]

private def conditionalTypeErrors : List (String × Nat) :=
  [("f<A extends >(x)", 1110), ("f<A extends B>(x)", 1005), ("f<A extends B T : U>(x)", 1005),
   ("f<A extends B ? T U>(x)", 1005), ("f<A extends B ? T>(x)", 1005), ("f<A extends B ? T :>(x)", 1110),
   ("f<A extends B ? : U>(x)", 1005), ("f<A extends B\n? : U>(x)", 1110),
   ("f<A extends B ? T | : U>(x)", 1110), ("f<A extends B ? T : , U>(x)", 1110),
   ("f<A extends B ? T, U>(x)", 1005), ("f<A extends B ?? T : U>(x)", 1005),
   ("f<A ext\\u0065nds B ? T : U>(x)", 1260)]

private def missingCloseFallbacks : List String :=
  ["f<F<T>(x)", "f<f<T>(x)", "f<(A<B)>+x", "f<A[B<C]>+x"]

private def missingCloseErrors : List (String × Nat) :=
  ["f<(A<B)>(x)", "f<A[B<C]>(x)", "f<A extends B ? T[K : U>(x)", "f<A extends B ? T[ : U>(x)",
   "f<A extends B ? (T[] : U>(x)", "f<A extends B ? F<K : U>(x)", "f<A extends B ? F<T[ : U>(x)",
   "f<A extends B ? F<(X.Y : U>(x)", "f<A extends B ? F<T[ /*🍐*/ : U>(x)",
   "f<A extends B[K ? T : U>(x)", "f<A extends (B.C ? T : U>(x)", "f<A extends F<K ? T : U>(x)",
   "f<A extends B[(X.Y ? T : U>(x)", "f<A extends B ? T[K U>(x)", "f<A extends B ? (X.Y U>(x)",
   "f<A extends B ? F<K U>(x)", "f<A extends B[T X : U>(x)", "f<A extends (B.C T : U>(x)",
   "f<A extends F<K T : U>(x)"].map (·, 1005)

private def missingNameErrors : List (String × Nat) :=
  ["f<T.>(x)", "f<T. /*🍐*/ >(x)", "f<T.[X]>(x)", "f<T..U>(x)", "f<T.,U>(x)",
   "f<(T.)>(x)", "f<F<T.>>(x)", "f<T. | U>(x)", "f<T.!>(x)", "f<T. ?>(x)",
   "f<typeof !>(x)", "f<typeof ?>(x)", "f<typeof T..U>(x)", "f<A extends B. ? X : Y>(x)",
   "f<A extends typeof ? T : U>(x)", "f<A extends B ? typeof : U>(x)",
   "f<A extends B ? typeof X. : U>(x)", "f<A extends B ? T. : U>(x)"].map (·, 1003) ++
  [("f<A extends B ? ? : U>(x)", 1110), ("f<A extends B ? X extends Y ? ? : T : U>(x)", 1110)]

private def expressionCases : IO (Array Json) := do
  let mut cases := #[]
  let ops ← (BinaryOp.all.takeWhile (· != .comma)).mapM operatorText
  let typedPairs := ["as", "satisfies"].flatMap fun word =>
    ops.flatMap fun op =>
      let left := if op == "&" || op == "|" then s!"(a {word} 0)" else s!"a {word} 0"
      [s!"{left} {op} c", s!"a {op} b {word} 0"]
  for ext in ["ts", "tsx", "d.ts"] do
    for loop in [false, true] do
      let pairs := if loop || ext == "d.ts" then [] else typedPairs
      let texts := if loop then
          ["x as A extends B ? T : F", "f<A extends B ? T : F>(x in xs)",
           "x as ?T[]", "f<?>(x in xs)", "x as T![]?", "f<A[K]?>(x in xs)",
           "x as typeof T[K]", "f<typeof A>(x in xs)", "x as keyof T[K]", "f<keyof A>(x in xs)",
           "x as A[T][]", "f<A[K]>(x in xs)", "x as A | B", "f<A & B>(x in xs)",
           "x as T", "x satisfies F<T>", "x as T ? y in xs : z", "{a:x as T in xs}",
           "(x satisfies T in xs)", "a ? b in c : (d in e)", "(a in b), x ? y : z",
           "a ? b ? c in d : e in f : g",
           "a = b ? c in d : e", "[x, , ...y]", "[(x in y), ... (a in b)]",
           "f(a in b,...c in d)", "f([x in y])(a in b)",
           "{[x in y]: a in b,z=c in d,...(e in f)}", "`a${x in y}${b in c}`",
           "tag`${x in y}${b in c}`", "a[b in c].x", "f().a[x in y,z in t](w in u)",
           "new C[x in y](a in b, ...z in t)", "a?.[x in y]?.(b in c)[z in t]",
           "f?.x(a in b)`${x in y}`"]
        else
          compositeTypeInputs ++ postfixTypeInputs ++ groupedTypeInputs ++ typeOperatorInputs ++
          typeQueryInputs ++ typeSuffixInputs ++ typePrefixInputs ++ conditionalTypeInputs ++ missingCloseFallbacks ++
          predicateInputs ++ tupleInputs ++ inferInputs ++ constructorTypeInputs ++ functionTypeInputs ++
          typeLiteralInputs ++ mappedTypeInputs ++ templateTypeInputs ++ importTypeInputs ++ jsdocFunctionInputs ++
          ["x as import(\"m\").X<T>", "x satisfies typeof import(\"m\").f"] ++
          ["x as `p${keyof T}`", "x satisfies `${T}${U}`"] ++
          ["x as A | (()=>T)", "x satisfies A & (new()=>T)"] ++
          ["x as () => T", "x satisfies <T>(x:T)=>T", "x as (x:T)=>x is T", "f?.<<T>(x:T)=>T>(g)"] ++
          ["x as new() => T", "x satisfies abstract new<T>(x:T)=>T", "x as abstract", "f?.<new() => T>(x)"] ++
          ["x as this is T", "x satisfies asserts this is T", "x as asserts x\nis T", "f?.<asserts x is T>(y)",
           "x as []", "x as [T?, ...U[]]", "x satisfies readonly [T, U]",
           "x as [x:T?, ...rest?:U[]]", "x satisfies readonly [x?:T?, U]", "f?.<[x:T]>(z)",
           "f?.<[T,]>(x)", "x as infer U", "x as infer U ? y : z", "x as infer U extends V + y",
           "x as T extends infer U extends A ? U : never", "x satisfies infer U extends V?",
           "x as A extends B ? T : U", "x as T extends U ? A : B ? y : z",
           "x satisfies A extends B ? T : U ?? y", "f?.<A extends B ? T : U>(x)",
           "x as A extends B ? T : U + y",
           "x as *", "x as ?T", "x as ??T", "x as ???T", "x as !T[]", "x satisfies ?A | B",
           "f?.<?>(x)", "x as ?T + y", "x as ?T? y : z",
           "x as T?", "x as T!", "x as T? - y", "x as T? -1 : y", "x as T? /*🍐*/ - 1n : y",
           "x as T? + y", "x as T? / y", "x as T? /*🍐\n*/ -1 : y", "x as T\n? - y : z",
           "x as T /*🍐\n*/ ? +y : z", "x as T ?? y", "x as T != y", "x as T !== y", "x as T? ?? y",
           "x satisfies T![]?", "x as T? 1 : y", "f?.<A[K]?>(x)", "x as T? (y) : z",
           "x as typeof A << y", "x as typeof A.B<T> + y", "x satisfies keyof typeof f<T>[]",
           "f?.<typeof A.B>(x)", "x as typeof this", "x as typeof A\n<T>x",
           "x as keyof T[]", "x satisfies readonly A[K][]", "x as unique symbol | keyof A",
           "f?.<keyof T>(x)", "keyof + unique * readonly", "obj.k\\u0065yof",
           "x as A[]", "x satisfies A[K | L][]", "(x as A[])[i]", "f?.<A[T][]>(x)",
           "x as A | B", "(x as A) | B", "x satisfies A & B", "(x satisfies A) & B",
           "x as |A & B | C satisfies D & E", "x as A || B", "x satisfies A && B", "f?.<A | B>(x)",
           "(x)", "(a,b)", "((a,b))?x:y", "a, b, c", "a + b ? c : d * e, f",
           "x as const", "x as T as U", "x as T satisfies U", "x satisfies T as U",
           "x satisfies T satisfies U", "x as T ** y ** z", "x + y as T * z",
           "x as T + y * z << a", "x as T >> y ** z + w", "x as T ** -y", "x as T in xs",
           "x as T<B>>y", "x as T<B>+y", "x /*🍐*/ as\n /*π*/ A.B<C<D>>",
           "({x:1} satisfies T)", "({[x as T]:y})", "(x as T).p", "x as T ? y : z",
           "a = x as number", "x satisfies\nT", "f<T> as U",
           "a ? b : c ? d : e", "a ? b ? c : d : e", "a ? (b, c) : (d, e)",
           "/*π*/ ((a /*2*/ , b)) /*a*/ ? c /*b*/ : d", "a ? /x/g : /y/u", "a?.3:0",
           "a=b=c,d", "a??=b?c=d:e=f", "a=b?c:d=e,f,g", "1 = b", "/x/ = b", "(a+b) = b",
           "a\n >>>= b", "a /*x*/ =\n b += c", "\\u0079ield = x",
           "++x", "x++", "--x", "x--", "++(x++)", "(x++)--", "++x ** y", "x-- ** y",
           "x/*🍐*/--", "++\nx", "++1", "++/x/", "x\u0085++", "a+++b", "a---b",
           "+x", "-x", "!x", "~x", "delete x", "typeof x", "void x", "-!~+x",
           "a ** -b", "(-a) ** b", "!++x", "typeof /x/g", "void delete x", "a + +b",
           "x - -y", "++await ** y", "typeof\n /*π*/ (a,b)", "x ** (void y) ** z",
           "[]", "[\n /*π*/ ]", "[,]", "[,,]", "[a]", "[a,]", "[a,,]", "[,,a,...b,]",
           "/*🍐*/ [ /*🍐*/ , /*α*/ , 𐐀, ... /*π*/x , /*β*/ ]", "[//π\n, x]", "[a,\nb]",
           "[[a,,], ...[b, ...c], []]", "[(a,b), c=d, ...e=f]", "[...a,b,]=v",
           "[a in b, ...c in d]", "[.../x/g, x ? [a] : [b]]",
           "f()", "f\n(x)", "f(x)(...a,b,) (g(c), h()())", "f(a=b,...c=d,)",
           "a/*🍐*/ ( 𐐀 , ...b /*α*/ ) /*π*/ ( /*🍐*/ )", "f(x++,...(a,b),.../x/g)",
           "[f(),...g(v)](a,(b,c),...[d])", "(g())(a)", "super /*🍐*/ (x)()",
           "f(x) ** y", "yield(x) ** y", "f(await(x),yield(x))",
           "({})", "({\n /*π*/ })", "({a:b,c,d=1,...r})", "({a=1,b:c,...r}=v)",
           "({a?!:b,c?!,d?! = 1})", "({a? : x?y:z})", "({a!:b,c!,d! = 1})",
           "({/*🍐*/[a,b]: x,[(a,b)]:y, [x?y:z]?:w})", "({__proto__:x,'__proto__':y})",
           "({#x:0,1n:2,async,get,set,let,as,await,yield,\\u0069f:1})",
           "f({\n π: {𐐀,}, [k()]:[{}, /x/], ...a=b, /*🍐*/ })",
           "``", "`\\${x}\\``", "`🍐\r\n\\uD800`", "`${x}`", "`a${x}${y}b`",
           "/*🍐*/ `a${ /*π*/ x /*🍐*/ }b${y //π\n}c`", "`${a,b}${x=y}`",
           "`a${`b${x}c${`d`}`}e`", "`${/}/g}${{x:1}}}`",
           "`\\u{1F350}${x}\r\n\\u{61}${y}\\uD800`", "f(`a`, [`${x}`])",
           "tag``", "tag\n`\\8`", "`a``b`", "tag`a``b${x}`", "f()`a`(x)`${g()}`(y)",
           "tag /*🍐*/ `\\8${ /*π*/ x /*🍐*/ }\\9${/}/g}\\8`",
           "`a${tag`\\8${x}\\9`}b`", "tag`\\9${`a${x}b`}\\8`",
           "a.b[c].d", "super.x", "super[x].y()", "super().#x", "a.b().c`d`[x](y).z",
           "obj.\\u0069f.#\\u{61}", "a.class.in.import", "a.\nx\nin y", "a.\n#x()",
           "1..x", "1n.toString()", "/a/g.test(s)", "a[1,2]", "a[/x/][b=c]",
           "a /*🍐*/ . /*π*/ 𐐀\n[ /*🍐*/ x /*π*/ ]", "a.\nx /*\n*/ in y",
           "import('m',opts).then(x)", "/*🍐*/ import /*π*/ ('m')[x]", "import.defer('m')",
           "import.meta.url", "import.#meta.x", "new.target", "new /*π*/ . #x[y]",
           "f<T>", "f<T>(x)", "f<T>`s${x}`", "f<T>?.(x)", "f<T>?.[x]", "f<T>?.`s`",
           "f<F<T>>(x)", "f<T>(x)<U>(y)", "(f<T>).x", "f<T> = x", "f<>()", "f<T,>()",
           "f /*🍐*/ < /*π*/ T, A.B<(-1n)>,   > (x)", "f\n<T> (x)", "f<T>\n[i]",
           "import<T>('m')", "import.defer<T>('m')", "super.x<T>()", "new super<T>()",
           "new C<T>", "new C<T>()", "new C<T>`x`", "new new C<T>()<U>(x)", "new C<T>()<U>(x)",
           "f<T>>x", "f<<x", "f<T> /x", "f<T>/=x/", "f<T>=x", "f<T>+x", "f<T>[x]",
           "f<n\\u0075mber>+x", "f<T.#x>+x",
           "new C", "new C()", "new f().x(y)[i]", "new new F()", "new a.b()[x]()",
           "new super", "new super()", "new super.x()", "new super[x]",
           "new a.tag`x`(b)", "new tag`${a.b}`[y].M(b)", "new C()`x`(y)",
           "new new new F()().x[y]()", "new (a.b())(x)", "new (import.meta.C)(x)",
           "new new.target.C(x)", "new C(import('m'), new D, ...xs,)",
           "/*🍐*/ new /*π*/ a.b[x.y] /*🍐*/ ( /*π*/ x )",
           "a!", "a!!", "a!++", "++a!", "!a!.x", "a! ** b", "a! + !b",
           "a!()", "f()!.x![y]!", "tag!`x`!", "a /*🍐*/ ! /*π*/ !", "a\u0085!",
           "new a!().b!", "new a!.b[x]!()", "new tag!`a`!", "new (x!)!",
           "a?.b", "a?.b.c[x](y)`z`.d", "a?.[x,y].z", "a?.(x,...y,)[i]", "a?.`x`(y).z",
           "a?.b?.c.d?.(x)?.[y]?.`\\8${b}\\9`", "a?.[b?.x]?.(c?.d).e", "new a()?.x",
           "a?.b!", "a?.b!.x", "a?.b!?.x", "a?.b!!()", "a?.b!![x]", "a?.b!!?.()",
           "a?.b!`x`.c", "a?.b!!?.`x`.c", "a?.b!.c!", "(a?.b)!.c", "(a?.b).#x",
           "f?.<T>(x)", "f?.<T>`x`", "f?.<T>(`x`)", "f?.<>()", "f?.<T,>(x,)",
           "f?.<F<T>>(g?.<U>(x))", "f<T>?.<U>(x)", "f<T>?.<U>`x`",
           "f?.<T>(x).p[k](y)?.<U>(z)", "f?.<T>`a${x}b`?.<U>()", "f?.\n<T>\n(x)",
           "f /*🍐*/ ?. /*π*/ <T, A.B<U>,> /*🍐*/ `s${x}`",
           "a?.[k]!!<T>(x)", "a?.[k]<T>`x`", "a?.b<T>()<U>(x)", "a?.b<T>`x`.p",
           "a?.b!<T>`x`.#p", "a?.b!?.<T>`x`.p", "a?.b!?.<T>(x)",
           "a?.b<T>", "a?.b!<T>", "a?.b<T>?.(x)", "a?.b<T>\n[i]", "a?.b<T>+x", "a?.b!<T>+x",
           "a\n?.x", "a?.\nx", "a?.\n(y)", "a?.\nx\nin y", "a?.\\u0069f",
           "a /*🍐*/ ?. /*π*/ b /*🍐*/ ! /*π*/ .c", "a ?. /*π*/ [x] ?. /*🍐*/ (y)",
           "tag ?. /*🍐*/ `a${x?.y}b`", "a?.b`x`?.y", "a?.b!.c?.d!"]
      let assertions := if ext == "tsx" then [] else if loop then
          ["<T>x", "<T>(x in xs)", "<A<B>>{p:x in xs}"]
        else
          ["<T>x", "<const>x", "<number>1", "<T><U>x", "<A<B<C>>>f(x).p!", "<A.B<(-1n)>>-x",
           "<T>++x", "<T>x++", "<T>/x/g", "<T>{a:1}", "<T>!x", "(<T>x).y",
           "(<T>x) ** y", "x ** <T>y", "x + <T>y * z", "<T>f<U>(x)",
           "/*🍐*/ < /*π*/ 𐐀 /*🍐*/ >\n /*π*/ 𐐀"]
      let splits := if loop then [] else
          [("a", "\n!b"), ("x!", "/*🍐\n*/!b"), ("new a", "\r\n!b"),
           ("x as T", "\n!b"), ("x as T!", " /*🍐\n*/ !b"),
           ("a", "\nas(number)"), ("a", "/*🍐\n*/satisfies(T)")]
      for (input, rest) in (texts ++ assertions ++ pairs).map (·, "") ++ splits do
        let name := s!"expression{cases.size}.{ext}"
        let some kind := FileKind.ofName name | throw (IO.userError s!"Unknown file kind {name}")
        let outer := Initial.Context.forFile kind false
        let ctx := if loop then outer.enter .disallowIn else outer
        let before := if loop then "for (" else ""
        let text := before ++ input ++ (if loop then ";;);" else rest)
        let src := Spec.Lexical.utf8_text text
        let run := Initial.run grammar src (ranks.fuel src)
        let .hit n stop tr := run .expression ctx before.toUTF8.size
          | throw (IO.userError s!"Expected expression in {text}")
        unless stop == before.toUTF8.size + input.toUTF8.size do
          throw (IO.userError s!"Incomplete expression in {text}")
        let mut split := Json.null
        unless rest.isEmpty do
          let .hit (.inserted p .lineBreak) q _ := run .terminator ctx stop
            | throw (IO.userError s!"Missing line break in {text}")
          let .hit second last tail := run .expression ctx q
            | throw (IO.userError s!"Missing second expression in {text}")
          unless p == stop && q == stop && last == src.length do
            throw (IO.userError s!"Unexpected statement boundary in {text}")
          split := Json.mkObj [("tree", ← treeJson src second),
            ("trace", toJson (tail.tokens.map fun t => (t.goal.name, t.row)))]
        let trace := tr.tokens.map fun t => (t.goal.name, t.row)
        cases := cases.push (Json.mkObj [("name", .str name), ("text", .str text), ("loop", toJson loop),
          ("split", split),
          ("tree", ← treeJson src n), ("trace", toJson trace), ("marks", toJson (tr.marks.map markJson))])
  return cases

private def expressionErrors : IO (Array Json) := do
  let mut cases := #[]
  let typed := [("x as [T U]", 1005), ("x as [T,,U]", 1110), ("x satisfies [...]", 1110),
                ("x as A | () => T", 1385), ("x satisfies A & /*🍐*/ abstract new() => T", 1388),
                ("x as (x?)", 1005), ("x as (x:T) /*🍐*/ T", 1005), ("x as <T>()=>", 1110),
                ("x as new /*🍐*/ T", 1005), ("x as new () /*🍐*/ T", 1005), ("x as n\\u0065w () => T", 1260),
                ("x as this is", 1110), ("x as asserts x is", 1110), ("x as asserts #x", 18016),
                ("x as [x:]", 1110), ("x satisfies [...x:]", 1110),
                ("x as infer /*🍐*/", 1003), ("x as infer U extends", 1110),
                ("x satisfies infer #x", 18016), ("x as inf\\u0065r T", 1260), ("f?.<infer>(x)", 1003),
                ("x as A extends", 1110), ("x as A extends B /*🍐*/", 1005),
                ("x as A extends B ? T /*🍐*/", 1005), ("x as A extends B ? T : /*🍐*/", 1110),
                ("x as A ext\\u0065nds B ? T : U", 1260),
                ("x as !", 1110), ("x as ? /*🍐*/", 1110), ("x as ??", 1110), ("x as ?:", 1110),
                ("f<??T>(x)", 1109), ("f<(??T)>(x)", 1109), ("x as ??=y", 1110), ("x as **=y", 1110),
                ("x as T !=", 1109), ("x as T? -1", 1005), ("x as T? 1__0 : y", 6189),
                ("x as T? 'x", 1002), ("x as T? /*", 1010), ("x as T? #", 1127),
                ("x as T? -0x : y", 1125), ("x as T? +", 1109), ("x as T? -", 1109), ("x as T![", 1005),
                ("x as typeof", 1003), ("x as typeof /*🍐*/", 1003), ("x satisfies typeof A. /*π*/", 1003),
                ("f?.<typeof>(x)", 1003), ("x as type\\u006ff A", 1260),
                ("x as keyof", 1110), ("x as keyof /*🍐*/", 1110), ("x satisfies readonly ;", 1110),
                ("f?.<keyof>(x)", 1110), ("x as k\\u0065yof T", 1260),
                ("x as T<((if))>", 1005), ("x as T<(+1)>", 1005),
                ("f?.<(+1)>(x)", 1003), ("f?.<((-x))>(x)", 1003),
                ("f<(-0x )>(x)", 1125), ("f<((-1__0))>(x)", 6189),
                ("x as A[", 1005), ("x as A[T /*🍐*/", 1005), ("x as A[-x]", 1005),
                ("x satisfies A[if]", 1005), ("f?.<A[>(x)", 1005), ("f<A[T>+x", 1005),
                ("x as A |", 1110), ("x satisfies B & /*🍐*/;", 1110), ("f?.<A |>(x)", 1110),
                ("f<A|>+x", 1109), ("x as", 1110), ("x satisfies +y", 1110), ("x a\\u0073 T", 1260),
                ("x sat\\u0069sfies U", 1260), ("x as F<,>", 1110), ("x satisfies F<T", 1005),
                ("x as T.#x", 1003), ("x as n\\u0075mber", 1260), ("x as T **", 1109),
                ("x satisfies number +", 1109), ("x as 0 + /*🍐*/ ;", 1109),
                ("x satisfies T ** /*x*/", 1109), ("x as T ** -y ** z", 17006),
                ("x as 0x ", 1125), ("x as 'bad", 1002), ("x satisfies T + /x", 1161)]
  let powers := ["+x ** y", "-x ** y", "~x ** y", "!x ** y", "delete x ** y",
                 "typeof x ** y", "void x ** y", "await ** y", "await++ ** y",
                 "x ** -y ** z", "/*🍐*/ -x ** y", "a + typeof (x) ** y", "await(x) ** y"]
  let arrays := [("[...,x]", 1109), ("[.../rx/, ...]", 1109), ("[x,=]", 1137),
                 ("[x,", 1005), ("[a...x]", 1005), ("[/*π*/x;", 1005)]
  let calls := [("f(,x)", 1135), ("f(x,,)", 1135), ("f(...)", 1109), ("f(x,", 1005)]
  let generic := [("f<T>.x", 1477), ("f /*🍐*/ <T /*π*/ > .x", 1477), ("f<T>?.x", 1477),
                  ("f<T>.", 1003), ("f<T>?.#x", 18030), ("new C<T>?.x", 1209), ("new C<T>.x", 1477),
                  ("f<n\\u0075mber>(x)", 1260), ("f<F<n\\u0075mber>>(x)", 1260),
                  ("f<T.#x>(x)", 1003), ("f<,>(x)", 1110), ("f<(T>(x)", 1005),
                  ("f<0x >(x)", 1125), ("f<-1__0>(x)", 6189), ("super<T>()", 2754)]
  let optionalTypes := [("f?.<T>", 1005), ("f?.<T> /*🍐*/ .x", 1005), ("f?.<T>(x)?.<U>", 1005),
                        ("f?.<T>[i]", 1003), ("f?. /*🍐*/ <T>+x", 1003), ("f?.<T>>x", 1003),
                        ("f?.<T", 1003), ("f?.<,>(x)", 1110), ("f?.<A<B,,C>>(x)", 1110),
                        ("f?.<n\\u0075mber>(x)", 1260), ("a?.b<n\\u0075mber>`x`", 1260),
                        ("f?.<T.#x>(x)", 1003), ("f?.<T>(,x)", 1135), ("a?.b<T>.x", 1477),
                        ("a?.b!<T>(x).#p", 18030), ("a?.b!?.<T>`x`.#p", 18030)]
  let constructors := [("new ;", 1109), ("new import.meta", 1109), ("new import('m')", 1109),
                       ("new C?.x", 1209), ("new C?.()", 1209), ("new a.b /*🍐*/ ?.c()", 1209),
                       ("new a!?.b", 1209)]
  let chains := [("a?.", 1003), ("a?.\n", 1003), ("a?. /*🍐*/ ;", 1003), ("a?.\nx in y", 1003),
                 ("a?.\n#x in y", 1003), ("a?.b?.", 1003), ("a?.[ ]", 1011), ("a?.(,x)", 1135),
                 ("a?.#x", 18030), ("a?. /*🍐*/ #x[ ]", 18030), ("a?.b. /*π*/ #x[ ]", 18030),
                 ("a?.b!.#x", 18030), ("a?.b!?.#x", 18030)]
  let members := [("a.", 1003), ("a. ;", 1003), ("a.\nx in y", 1003), ("a.\n#x in y", 1003),
                  ("a[]", 1011), ("a[ ]", 1011), ("a[ /*🍐*/ ]", 1011), ("a[", 1109),
                  ("a[ b", 1005), ("a[ b    ", 1005), ("a[x /*🍐*/ )", 1005),
                  ("a. /*x*/", 1003), ("a.\n#x #y", 1003), ("new.", 1003), ("new. ;", 1003),
                  ("new.   ", 1003), ("import.", 1003), ("import. 42", 1003), ("import. /*x*/", 1003)]
  let objects := [("({a:})", 1109), ("({b=})", 1109), ("({[a]:})", 1109), ("({...})", 1109),
                  ("({[]:0})", 1109), ("({if})", 1005), ("({,})", 1136)]
  let templates := [("`🍐", 1160), ("`a${x}b", 1160), ("`\\8`", 1488),
                    ("`a${x}🍐\\8${b}\\9`", 1488), ("`a${}`", 1109),
                    ("`a${x}b${}`", 1109), ("`a${x", 1005),
                    ("tag`\\8${`🍐\\9`}\\8`", 1488), ("tag`\\8${}`", 1109), ("tag`${x}b", 1160)]
  for ext in ["ts", "tsx"] do
    let assertions := if ext == "tsx" then [] else
        [("<T>x ** y", 17007), ("x ** <T>y ** z", 17007), (" /*🍐*/ <T>x ** y", 17007),
         ("<T>", 1109), ("<T> /*x*/", 1109), ("<T> /*🍐*/ ;", 1109), ("<T>>x", 1109), ("<T>=x", 1109),
         ("<>x", 1110), ("<F<,>>x", 1110), ("<T", 1005), ("<T /*🍐*/ x", 1005), ("<(T>x", 1005),
         ("<n\\u0075mber>x", 1260), ("<T.#x>x", 1003), ("<T>/x", 1161), ("<0x >x", 1125), ("<T>'x", 1002)]
    for (text, code) in powers.map (·, 17006) ++ arrays ++ calls ++ generic ++ constructors ++
        members ++ chains ++ optionalTypes ++ objects ++ templates ++ assertions ++ typed ++
        compositeTypeErrors ++ postfixTypeErrors ++ typeOperatorErrors ++ typeQueryErrors ++ inferErrors ++ tupleErrors ++
        typeSuffixErrors ++ typePrefixErrors ++ conditionalTypeErrors ++ missingCloseErrors ++
        missingNameErrors ++ predicateErrors ++ constructorTypeErrors ++ bareCallableErrors ++
        modifiedCallableErrors ++ callableParameterErrors ++ parameterNameErrors ++ parameterAnnotationErrors ++
        parameterInitializerErrors ++ callableTailErrors do
      let name := s!"invalidExpression{cases.size}.{ext}"
      let some kind := FileKind.ofName name | throw (IO.userError s!"Unknown file kind {name}")
      let src := Spec.Lexical.utf8_text text
      let ctx := Initial.Context.forFile kind false
      let .fail failure := Initial.run grammar src (ranks.fuel src) .expression ctx 0
        | throw (IO.userError s!"Expected invalid expression in {text}")
      let (p, error) ← match failure with
        | .syntaxError p => pure (p, "syntaxError")
        | .lexical d => pure (d.offset, d.kind.name)
        | _ => throw (IO.userError s!"Unexpected parser failure in {text}")
      cases := cases.push (Json.mkObj [("name", .str name), ("text", .str text),
        ("start", toJson p), ("code", toJson code), ("error", .str error)])
  return cases

private def literalSources : List (String × String) :=
  [("null", "  null /*end*/"), ("true", "true;"), ("false", "/*🍐*/false"),
   ("number", "0xF_F;"), ("number", " 1_2.3e-4"), ("number", ".25\n;"),
   ("bigint", "0b1_0n"), ("bigint", "99_999n;"),
   ("string", "'\\uD800';"), ("string", "\"π\\u{1F350}\""),
   ("regex", "/=x/g"), ("regex", " /*x*/ /[/]\\/b/i;")]

private def literalFile (name text label : String) : IO Json := do
  let src := Spec.Lexical.utf8_text text
  let some kind := FileKind.ofName name | throw (IO.userError s!"Unknown file kind {name}")
  let ctx := Initial.Context.forFile kind false
  let call := Initial.run grammar src (ranks.fuel src)
  let .hit leaf pos first := call .literal ctx 0 | throw (IO.userError s!"No literal in {text}")
  unless first.marks == [⟨.literal, label, 0, pos⟩] && first.tokens.length == 1 do
    throw (IO.userError s!"Unexpected literal trace for {text}")
  let .hit _ stop last := call .terminator ctx pos | throw (IO.userError s!"No terminator in {text}")
  let .ok eof := Initial.scan src stop .normal ctx.mode | throw (IO.userError s!"Missing EOF in {text}")
  unless eof.kind == .eof do throw (IO.userError s!"Unconsumed input in {text}")
  let stmt := Node.inContext ctx ⟨leaf.span.start, stop⟩ .expressionStatement (.child leaf .nil)
  let statements : Items Node := ⟨⟨0, stop⟩, [stmt], false⟩
  let endToken := Node.inContext ctx eof.span .endOfFileToken .nil
  let file := Node.inContext ctx ⟨0, eof.span.stop⟩ .sourceFile (.many statements (.child endToken .nil))
  let trace := (first.tokens ++ last.tokens ++ [eof]).map fun t => (t.goal.name, t.row)
  return .mkObj [("name", .str name), ("text", .str text), ("label", .str label),
    ("tree", ← treeJson src file), ("trace", toJson trace)]

private structure NodeSite where
  rule : Rule
  label : Alternative rule
  node : Value rule → Node
  before : String
  after : String
  words : List String

private def sites : List NodeSite :=
  let words := wordTable.map Word.text ++
    ["x", "__x", "𐐀", "\\u0078", "\\u{78}", "y\\u0069eld", "\\u{61}wait"]
  [⟨.identifier_reference, ⟨"name", by decide⟩, id, "return", ";", words⟩,
   ⟨.binding_identifier, ⟨"name", by decide⟩, id, "const", "=0;", words⟩,
   ⟨.label_identifier, ⟨"name", by decide⟩, id, "break", ";", words⟩,
   ⟨.property_identifier, ⟨"name", by decide⟩, id, "obj.", ";", "\\u0069f" :: words⟩,
   ⟨.private_name, ⟨"hash", by decide⟩, id, "obj.", ";",
    ["#x", "#if", "#__x", "#𐐀", "#\\u0078", "#\\u{78}"]⟩]

private def keywordSites : List NodeSite :=
  [⟨.this_expression, ⟨"keyword", by decide⟩, id, "", ";", ["this"]⟩,
   ⟨.super_keyword, ⟨"token", by decide⟩, id, "new", ";", ["super"]⟩,
   ⟨.super_expression, ⟨"call", by decide⟩, id, "", ";", ["super()", "super /*x*/ (a)"]⟩,
   ⟨.super_expression, ⟨"property", by decide⟩, id, "", ";", ["super.x", "super\n.class"]⟩,
   ⟨.super_expression, ⟨"element", by decide⟩, id, "", ";", ["super[x]", "super\n[0]"]⟩,
   ⟨.import_head, ⟨"arguments", by decide⟩, id, "", ";", ["import('m')", "import\n('m', opts)"]⟩,
   ⟨.import_head, ⟨"angle", by decide⟩, id, "", ";", ["import<T>('m')", "import < x"]⟩,
   ⟨.identifier_or_keyword, ⟨"name", by decide⟩, id, "new.", ";", ["target", "if", "\\u0069f"]⟩,
   ⟨.identifier_or_keyword, ⟨"hash", by decide⟩, id, "import.", ";", ["#x", "#\\u{61}"]⟩,
   ⟨.meta_property, ⟨"new", by decide⟩, id, "", ";",
    ["new.target", "new .\n target", "new.class", "new.#\\u{61}", "new.meta"]⟩,
   ⟨.meta_property, ⟨"import", by decide⟩, id, "", ";",
    ["import.meta", "import.\\u{6d}eta", "import.meta<T>", "import.defer('m')", "import.#x",
     "import /*a*/ . /*b*/ meta.url", "import.m\\u0065ta", "import.#meta", "import.Meta"]⟩]

private def atomSites : List NodeSite :=
  let names := ["π", "__key", "𐐀", "\\u{78}", "x", "let", "async", "yield", "await"]
  let keys := wordTable.map Word.text ++ "\\u0069f" :: names
  let hashes := ["#x", "#if", "#__key", "#𐐀", "#\\u{61}"]
  let numbers := ["0x1_F", ".25", "12e3"]
  let bigints := ["0b1_1n", "42n"]
  let strings := ["'\\uD800'", "\"π\\u{1F350}\""]
  let literals := ["null", "true", "false", "/=x/g", "/[/]\\/b/i"] ++ numbers ++ bigints ++ strings
  [⟨.primary_expression, ⟨"literal", by decide⟩, id, "return", ";", literals⟩,
   ⟨.primary_expression, ⟨"name", by decide⟩, id, "return", ";", names⟩,
   ⟨.primary_expression, ⟨"private", by decide⟩, id, "return", ";", hashes⟩,
   ⟨.primary_expression, ⟨"this", by decide⟩, id, "return", ";", ["this"]⟩,
   ⟨.primary_expression, ⟨"super", by decide⟩, id, "new", "();", ["super"]⟩,
   ⟨.property_name, ⟨"name", by decide⟩, id, "({", ":0})", keys⟩,
   ⟨.property_name, ⟨"private", by decide⟩, id, "({", ":0})", hashes⟩,
   ⟨.property_name, ⟨"number", by decide⟩, id, "({", ":0})", numbers⟩,
   ⟨.property_name, ⟨"bigint", by decide⟩, id, "({", ":0})", bigints⟩,
   ⟨.property_name, ⟨"string", by decide⟩, id, "({", ":0})", strings⟩]

private def nodeCases (group : String) (subjects : List NodeSite)
    (probe := false) : IO (Array Json) := do
  let mut cases := #[]
  for ext in ["ts", "tsx", "d.ts"] do
    for site in subjects do
      let rule := site.rule.name
      let pos := site.before.toUTF8.size
      for word in site.words do
        let text := site.before ++ " /*🍐*/ " ++ word ++ site.after
        let src := Spec.Lexical.utf8_text text
        let name := s!"{group}{cases.size}.{ext}"
        let some kind := FileKind.ofName name | throw (IO.userError s!"Unknown file kind {name}")
        let ctx := Initial.Context.forFile kind false
        let ctx := if probe then ctx.enter .typeProbe else ctx
        let ctx := if site.rule == .namespace_export then ctx.enter .exportBody else ctx
        let .hit value stop tr := Initial.run grammar src (ranks.fuel src) site.rule ctx pos
          | throw (IO.userError s!"Expected {rule} in {text}")
        let n := site.node value
        unless tr.marks.head? == some ⟨site.rule, site.label.val, pos, stop⟩ && n.span.stop == stop do
          throw (IO.userError s!"Unexpected range or label for {rule} in {text}")
        let trace := tr.tokens.map fun t => (t.goal.name, t.row)
        cases := cases.push (Json.mkObj [("name", .str name), ("text", .str text),
          ("rule", .str rule), ("label", .str site.label.val),
          ("indicator", indicatorJson src [n]),
          ("tree", ← treeJson src n), ("trace", toJson trace)])
  return cases

private def markedCase (name before input after : String) (code : Nat)
    (parse : Source → Nat → Initial.Reply Node) (checkEnums := false) : IO Json := do
  let head := before ++ " /*🍐*/ " ++ input
  let text := head ++ after
  let src := Spec.Lexical.utf8_text text
  let fields ← match parse src before.toUTF8.size with
    | .hit n stop tr => do
      unless code == 0 && stop == head.toUTF8.size do throw (IO.userError text)
      let trace := tr.tokens.map fun t => (t.goal.name, t.row)
      let checks := if checkEnums then [("privateEnumNames", toJson (n.privateEnumNames.map rangeJson))] else []
      pure ([("tree", ← treeJson src n), ("trace", toJson trace), ("marks", toJson (tr.marks.map markJson))] ++ checks)
    | .fail reason => do
      if code == 0 then throw (IO.userError text)
      let (start, error) ← match reason with
        | .syntaxError p => pure (p, "syntaxError")
        | .lexical d => pure (d.offset, d.kind.name)
        | _ => throw (IO.userError s!"Unexpected parser result in {text}")
      pure [("code", toJson code), ("start", toJson start), ("error", .str error)]
  return Json.mkObj (("name", .str name) :: ("text", .str text) :: fields)

private def arrowCases : IO (Array Json) := do
  let mut cases := #[]
  let plain := ["x => x", "async => async", "async x => await x", "x\n=> x", "(x)\n=> x",
    "async /*🍐*/ x /*π*/ => x", "async (x: T) => x", "async () => await f(x)",
    "async <T,>(x: T): Promise<T> => x", "x => async y => x + y", "a = b = x => x",
    "() => 0", "(x) => x", "(x, y,) => y", "(x = 1) => x", "(x?: T): U => x!",
    "(...xs: T[]) => xs", "(x: T): x is U => x", "(x: T): asserts x => {}",
    "([x,,y]) => y", "({x}) => x", "({x: y = 1}, ...rest) => y",
    "(x = y => y) => x", "x => {}", "x => ({})", "x => {x;}", "x => {return x;}",
    "async x => {\nreturn await x;\n}", "x => y => {return y;}",
    "<T,>(x: T) => x", "<T = U>(x) => x", "<T extends {}>(x) => x", "<const T,>(x) => x",
    "<T extends A<B>, U = T>(x: U): T => x", "cond ? (x) : y => y", "cond ? (x): T => x : y",
    "cond ? (a) => (x) : y => y", "cond ? f((x): T => x) : y", "cond ? a = (x) : y => y",
    "f(x => x)", "((x) => x)(1)"]
  let ordinary := ["async(x)", "async /*🍐\n*/ (x)", "(x)", "(x = 1)", "(x, y)", "(x ? y : z)", "({})"]
  let errors := [("x =>", 1109), ("(x) =>", 1109), ("(x: T)", 1005), ("(x?: T): U", 1005)]
  let nested := ["x => x", "(x) => x", "async x => await x", "async (x) => x",
    "<T,>(x: T): T => x", "async <T,>(x: T) => {return x;}"]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("arrow." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    let extra := if ext == "tsx" then [] else ["<T>(x) => x", "async <T>(x) => x"]
    for (before, after, ctx, tests) in
        [("let g =", ";", root, (plain ++ ordinary ++ extra).map (·, 0) ++ errors),
         ("async function* f(){let g =", ";}", root.enter (.functionBody .asyncGenerator), nested.map (·, 0))] do
      for (input, code) in tests do
        let name := s!"arrow{cases.size}.{ext}"
        cases := cases.push (← markedCase name before input after code fun src =>
          Initial.run grammar src (ranks.fuel src) .assignment_expression ctx)
    let jsx := if ext == "tsx" then ["<T>x</T>", "<T extends/>", "<T extends={x}/>", "<T>(x)=>x"] else []
    for input in ordinary ++ ["async\nx => x", "async x\n=> x", "async\n(x) => x"] ++ jsx do
      let name := s!"arrow{cases.size}.{ext}"
      let text := "let g = /*🍐*/ " ++ input ++ ";"
      let src := Spec.Lexical.utf8_text text
      let .hit none 7 tr := Initial.eval src (Initial.run grammar src (ranks.fuel src)) root 7
          (Initial.opt (r := .assignment_expression) (.ref .arrow_function))
        | throw (IO.userError s!"Expected arrow rollback in {text}")
      unless tr == {} do throw (IO.userError s!"Unexpected arrow trace in {text}")
      cases := cases.push (Json.mkObj [("name", .str name), ("text", .str text), ("miss", .bool true)])
  return cases

private def callableCases : IO (Array Json) := do
  let mut cases := #[]
  let declarations := ["function f(){}", "function* g(){yield;yield x;yield* xs;}",
    "async function f(x:T):Promise<T>{return await x;}", "async function* g(){yield await x;}",
    "export default function(){}", "export default async function*<T>(){}",
    "declare function f(x:T):T;", "export declare function g():void;",
    "function f():T", "function f()\n{}", "function f<T>(x:T):x is T;",
    "function f({x}, y=1) {return x;}", "function 𐐀 /*🍐*/ (x=1, ...xs:T[]){}",
    "export function f<T>(x:T):x is T {return true;}",
    "interface I {get x():T {return x;} set y(v)\n{}}", "type A = {get x(){} set x(v){}};"]
  let values := ["function(){}", "function f(x = 1) {return x;}", "function* g() {yield 1;}",
    "async function a(){return await x;}", "async function* g<T>(x:T) {yield await x;}",
    "(function(){})()", "function<T>(x:T):T{return x;}", "function*(){yield* xs;}",
    "{get(){}, set(){}, get x(){return x;}, set x(v){x=v;}}",
    "{async *[k](){yield await x;}}", "{*g(){},async f(){},m?<T>(x:T):T{return x;}}",
    "{readonly x:1,public y,async z(){}}", "{get x<T>():T{}, set y(v):T{}}",
    "{async get x(){return 1;}}", "{x, y:1, z=2, ...rest,}", "{set [k](v){}, get [k](){}}"]
  let inner := ["function f(x=1){}", "function* g(x:T){yield x;}", "async function h(){await x;}",
    "async function* g<T>(x:T){yield await x;}"]
  let outer := "async function* outer(){"
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("callable." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    let nested := root.enter (.functionBody .asyncGenerator)
    for (before, after, ctx, value, tests) in
        [("", "", root, false, declarations.map (·, 0) ++ [("function (){}", 1003), ("function f() 1", 1144)]),
         ("let g =", ";", root, true, values.map (·, 0) ++
           [("function f()", 1005), ("{@d m(){}}", 1136), ("{x, @d y:1}", 1136)]),
         (outer, "}", nested, false, inner.map (·, 0)),
         (outer ++ "let g =", ";}", nested, true, (inner ++ ["{m(x){return x;}}"]).map (·, 0))] do
      for (input, code) in tests do
        let name := s!"callable{cases.size}.{ext}"
        let row ← markedCase name before input after code fun src =>
          let run := Initial.run grammar src (ranks.fuel src)
          if value then run .assignment_expression ctx else run .declaration ctx
        cases := cases.push (row.setObjVal! "nested" (toJson (before.startsWith outer)))
    let name := s!"callable{cases.size}.{ext}"
    let text := "async\nfunction f(){}"
    let src := Spec.Lexical.utf8_text text
    let .fail .miss := Initial.run grammar src (ranks.fuel src) .declaration root 0
      | throw (IO.userError s!"Expected separated async in {text}")
    cases := cases.push (Json.mkObj [("name", .str name), ("text", .str text), ("miss", .bool true)])
  return cases

private def classCases : IO (Array Json) := do
  let mut cases := #[]
  let declarations := ["class {}", "class C{}", "class implements {}", "class implements I {}",
    "class C<T extends U = V> extends mixin(B)<T> implements I, J {}",
    "class C extends {} {}", "class C extends {}",
    "declare class C<T> { readonly x:T; method(x:T):T; }", "export default class {}",
    "export default abstract class C { abstract f?():T; abstract x?:T; }",
    "@d export class C{}", "export @d class C {}", "@a export @b class C {}",
    "export class C<T> extends B<T> { [k] = v; f(x:T):T{return x;} }",
    "class C {; ;;}", "class C {x\ny\nz}", "class C {x = f\n[key]}",
    "class C { #x!:T; static #y=1; #f(){return this.#x;} }",
    "class C {public override x?:T; protected readonly y!:T; private z=0;}",
    "class C {declare x:T; declare m():T; accessor x:T; accessor #y = 0;}",
    "class C {accessor\nx; static\nx; get\nx(){} set x(v){} get(){} set(){}}",
    "class C {static {this.x = 1} public static {} static(){} static static(){} static;}",
    "class C {static\n{await f()} ; static #x; static get #y(){return this.#x}}",
    "class C {constructor(public readonly x:T, @d y:U){} constructor<T>(x:T):T;}",
    "class C {'constr\\u0075ctor'(){} 'constructor'<T>(){} ['constructor'](){} *constructor(){}}",
    "class C {[]:T, [k?]:T; [k: string]:T; [k,U]:T; [...k]:T; [k]:T;}",
    "class C {async *[k](){yield await f()} @d static async m<T>(x:T):Promise<T>{return x;}}",
    "class 𐐀 { @d /*🍐*/ x?: T; 0=1; 'z'(){} 4n(){} }"]
  let values := ["class {}", "class C<T> extends B<T> {}", "@d class C {x;}", "class {x=class {}}",
    "class extends mixin(B)<T> implements I, J {}", "(class C {static x=1}).x",
    "new (class C {constructor(){}})()"]
  let inner := ["class C<T> extends B<T> { [k]=x; m(x:T){return x;} }",
    "class C {static {await f()} x = f(); async *g(){yield await f()}}",
    "class C { constructor(x:T){} get x(){return x} [k:T]:U; }"]
  let errors := [("class C", 1005), ("class C {", 1005), ("class C { m!(){} }", 1441),
    ("class C { x:T\n() }", 1441), ("class C { x y }", 1434), ("class C { x @d y }", 1436),
    ("class C { x:T y }", 1442), ("class C { x = 1 y }", 1005)]
  let outer := "async function* outer(){"
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("class." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    let nested := root.enter (.functionBody .asyncGenerator)
    for (before, after, ctx, value, tests) in
        [("", "", root, false, declarations.map (·, 0) ++ errors),
         ("let g =", ";", root, true, values.map (·, 0) ++ [("class C", 1005)]),
         (outer, "}", nested, false, inner.map (·, 0)),
         (outer ++ "let g =", ";}", nested, true, inner.map (·, 0))] do
      for (input, code) in tests do
        let name := s!"class{cases.size}.{ext}"
        let row ← markedCase name before input after code fun src =>
          let run := Initial.run grammar src (ranks.fuel src)
          if value then run .assignment_expression ctx else run .declaration ctx
        cases := cases.push (row.setObjVal! "nested" (toJson (before.startsWith outer)))
  return cases

private def jsxAssignment (name before input after : String) (ctx : Initial.Context)
    (code : Nat) : IO Json := do
  let full ← markedCase name before input after code fun src =>
    Initial.run grammar src (ranks.fuel src) .assignment_expression ctx
  let driver ← markedCase name before input after code fun src =>
    Initial.run (incremental driverRules) src 128 .assignment_expression ctx
  unless full.compress == driver.compress do throw (IO.userError s!"JSX mismatch in {name}")
  return full.setObjVal! "pos" (toJson before.toUTF8.size)

private def jsxCases : IO (Array Json) := do
  let mut cases := #[]
  let plain := ["<A/>", "<my-tag data-id='🍐' hidden />", "<UI.Form.Input/>", "<this/>",
    "<this.C></this.C>", "<this:path this/>", "<svg:path xml:lang=\"en\"/>",
    "<default class for/>", "<𐐀 /*🍐*/ . A></𐐀.A>", "<ns:name></ns : name>",
    "<C<A<B>> value={v} />", "<C<T>></C>", "<T>x</T>", "<T extends/>", "<T extends={x}/>",
    "<A p p/>", "<A p={}/>", "<A p='' q={/*🍐*/}/>", "<A p=\"a\r\n🍐 &amp; b\"/>",
    "<A raw='\\u{41}' cooked= '\\u{41}' body={'\\u{41}'}/>", "<A {...x,y}/>",
    "<A {...props} p={v} {...more}/>", "<A p=<B/> q=<><C/></> r=<D></D>/>",
    "<A>{}</A>", "<A>  </A>", "<A>\n \t<B/>\r\n</A>", "<A>π &amp;\n🍐{x} !</A>",
    "<A>{/* only */}{...xs}</A>", "<A>{{pattern:/a/g}}</A>", "<A><A/></A>",
    "<><A/><B/></>", "<A><>text</></A>", "<A/>===x", "<A>=</A>", "<A><B/>=</A>",
    "!<A/>", "ok ? <A/> : <B/>", "<C value={<D/>}>{x ? <A/> : <B/>}</C>",
    "`before${<A><B/></A>}after`", "<T extends {}>(x: T) => <C<T> value={x}/>",
    "async <T,>(x: T) => <>{x}</>"]
  let inner := ["await <A/>", "<A p={await x}>{yield y}</A>", "<>{...await xs}<B/></>"]
  let root := Initial.Context.forFile .tsx false
  for (before, after, ctx, nested, tests) in
      [("let g =", ";", root, false, plain),
       ("async function* outer(){let g =", ";}", root.enter (.functionBody .asyncGenerator), true, inner)] do
    for input in tests do
      let row ← jsxAssignment s!"jsx{cases.size}.tsx" before input after ctx 0
      cases := cases.push (row.setObjVal! "nested" (toJson nested))
  let invalid := [("<A.my-tag/>", 1003), ("<this.π-𐐀/>", 1003), ("<svg:my-path.x/>", 1003),
    ("<A x:foo:bar/>", 1003), ("<A.\\u0061/>", 17021), ("<A xml:\\u0061/>", 17021),
    ("<A p=bad/>", 1145), ("<A p=/>", 1145), ("<A {...}/>", 1109), ("<A>{...}</A>", 1109),
    ("<A>🍐}</A>", 1381), ("<A>🍐></A>", 1382), ("<A></A<T>>", 1005),
    ("<UI.A></UI.B>", 17002), ("<A></a>", 17002), ("<A><B></A>", 17008), ("<A></>", 1003),
    ("<></A>", 17015), ("<A>", 17008), ("<A>🍐{x}tail", 17008), ("<>text", 17014),
    ("<A p=  <>text", 17014), ("<A></  b>", 17002), ("<A><  B></A>", 17008), ("<  A>", 17008),
    ("<A/><B/>", 2657), ("<A/>\n/*🍐*/<B/>", 2657), ("<></><B/>", 2657)]
  for (input, code) in invalid do
    cases := cases.push (← jsxAssignment s!"jsx{cases.size}.tsx" "let g =" input "" root code)
  return cases

private def angleInputs (gap : String) : List (String × String) :=
  [("a", "<T" ++ gap ++ ">x"),
   ("b", "<T" ++ gap ++ ">(x: T) => x"),
   ("c", "<T" ++ gap ++ ",>(x: T) => x"),
   ("d", "<T" ++ gap ++ " extends {}>(x: T) => <C<T> value={x}/>"),
   ("e", "async <T" ++ gap ++ ",>(x: T) => <>{x}</>"),
   ("f", "a < b" ++ gap ++ " > c"),
   ("g", "f<T" ++ gap ++ ">(x)"),
   ("h", "<C" ++ gap ++ " value={<D/>}>{x ? <A/> : <B/>}</C>"),
   ("i", "f" ++ gap ++ "<T"),
   ("j", "<" ++ gap ++ "T")]

private def angleResult (src : Source) (ctx : Initial.Context) (text : String)
    (answer : Initial.Reply (Items Node)) : IO (List (String × Json)) := do
  match answer with
  | .hit items stop tr =>
    let [stmt] := items.values | throw (IO.userError s!"Expected one statement in {text}")
    let .ok eof := Initial.scan src stop .normal ctx.mode | throw (IO.userError text)
    unless items.span == ⟨0, stop⟩ && !items.trailingComma && eof.kind == .eof &&
        eof.span.stop == src.length do
      throw (IO.userError s!"Partial parse at {stop} in {text}")
    let trace := (tr.tokens ++ [eof]).map fun t => (t.goal.name, t.row)
    return [("tree", ← treeJson src stmt), ("trace", toJson trace),
      ("marks", toJson (tr.marks.map markJson)), ("stop", toJson stop)]
  | .fail (.syntaxError p) => return [("start", toJson p), ("error", .str "syntaxError")]
  | .fail (.lexical d) => return [("start", toJson d.offset), ("error", .str d.kind.name)]
  | .fail _ => throw (IO.userError s!"Unexpected angle result in {text}")

private def angleCases : IO (Array Json) := do
  let mut cases := #[]
  for ext in ["ts", "tsx", "mts", "cts"] do
    let some kind := FileKind.ofName ("angle." ++ ext) | throw (IO.userError ext)
    let ctx := Initial.Context.forFile kind false
    for gap in ["", " ", "\n", "/*🍐*/"] do
      for (label, input) in angleInputs gap do
        let text := "const " ++ label ++ " = " ++ input
        let src := Spec.Lexical.utf8_text text
        let fields ← angleResult src ctx text
          (Initial.run grammar src (ranks.fuel src) .statement_list ctx 0)
        let driver ← angleResult src ctx text
          (Initial.run (incremental driverRules) src 128 .statement_list ctx 0)
        unless (Json.mkObj fields).compress == (Json.mkObj driver).compress do
          throw (IO.userError s!"Statement list mismatch in {text}")
        cases := cases.push (Json.mkObj ([("name", .str s!"angle{cases.size}.{ext}"),
          ("label", .str label), ("text", .str text)] ++ fields))
  return cases

private def inferConstraints : List (String × Nat) :=
  [("\nextends A", 0), ("\nex\\u0074ends A", 1260), ("\nextends n\\u0075mber", 1260),
   ("\nextends typeof", 1003), ("\nextends B.", 1003), ("\nextends T[K", 1005),
   ("\nextends infer", 1003), ("\nextends F<A", 1005), (" /*🍐\n*/ extends /*π*/ typeof /*🍐*/", 1003)]

private def inferRollbacks : IO (Array Json) := do
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let root := Initial.Context.root (if ext == "tsx" then .tsx else .ts)
    for (constraint, _) in inferConstraints do
      let name := s!"inferRollback{cases.size}.{ext}"
      cases := cases.push (← markedCase name "let x:" "infer U" (constraint ++ " ? Y : N;") 0 fun src =>
        Initial.run grammar src (ranks.fuel src) .type root)
  return cases

private def returnCases : IO (Array Json) := do
  let mut cases := #[]
  let plain := ["string", "T | U", "T extends U ? A : B", "x is T", "asserts is T", "this is T",
                "asserts x", "asserts this", "asserts x is T", "asserts this is T", "asserts x\nis T",
                "x is\nT", "𐐀 /*🍐*/ is /*π*/ T", "x is A | B", "x is T extends U ? X : Y",
                "number is T", "infer is T", "is is T", "await is yield", "yield is await",
                "\\u0061 is T", "n\\u0075mber is T", "ass\\u0065rts is T"]
  let errors := [("x is", 1110), ("asserts is", 1110), ("asserts x is", 1110), ("asserts #x", 18016),
                 ("x i\\u0073 T", 1260), ("x is n\\u0075mber", 1260), ("th\\u0069s is T", 1260)]
  let active := ["x is T", "asserts is T", "asserts await is yield", "this is yield", "await", "yield"]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("return." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for (before, after, ctx, tests) in
        [("function f():", ";", root, plain.map (·, 0) ++ errors),
         ("function f():", "\nis;", root, [("x", 0)]),
         ("function f():", " /*🍐\n*/ is;", root, [("x", 0)]),
         ("async function* outer(){ function f():", "; }", root.enter (.functionBody .asyncGenerator),
          active.map (·, 0))] do
      for (input, code) in tests do
        let name := s!"return{cases.size}.{ext}"
        cases := cases.push (← markedCase name before input after code fun src =>
          Initial.run grammar src (ranks.fuel src) .type_or_predicate ctx)
  return cases

private def signatureReturnCases : IO (Array Json) := do
  let mut cases := #[]
  let plain := ["T", " x is T", " this is T", " asserts this", " asserts x is T", " T extends U ? X : Y",
                " /*🍐*/ 𐐀 /*π*/ is X | Y", "\nF<A<B>>"]
  let errors := [("", 1110), (" /*π*/", 1110), (" x is", 1110), (" x i\\u0073 T", 1260)]
  let common := plain.map (·, 0) ++ errors
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("signature." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for (before, token, after, ctx, tests) in
        [("function f()", ":", ";", root, common), ("let f: ()", "=>", ";", root, common),
         ("async function* outer(){ function f()", ":", "; }", root.enter (.functionBody .asyncGenerator),
          [(" x is await | yield", 0), (" asserts this", 0)]),
         ("let x:A extends ()", "=>", " ? B : C;", root.enter .conditionalBound,
          [(" T extends U ? X : Y", 0), (" x is T extends U ? X : Y", 0)])] do
      for (input, code) in tests do
        let name := s!"signatureReturn{cases.size}.{ext}"
        cases := cases.push (← markedCase name before (token ++ input) after code fun src =>
          Initial.run grammar src (ranks.fuel src) .signature_return ctx)
  return cases

private def signatureCases (rule : Rule) : IO (Array Json) := do
  let mut cases := #[]
  let (group, beforeNew, beforeMethod) := match rule with
    | .accessor_signature => ("accessorSignature", "get x():T", "set x(v:T)")
    | .index_signature => ("indexSignature", "[k:K]", "[k?:K]:V")
    | .named_signature => ("namedSignature", "x:T", "m()")
    | _ => ("callSignature", "()", "new():T")
  let plain := match rule with
    | .accessor_signature =>
      ["get x()", "set x(v:T);", "get /*🍐*/ [k]():T,", "set 'x'(v:T,)", "get new<>():U",
       "get x<T,>():F<T>;", "set x<U>(v:U):void", "get x(v:T):v is U", "set 1(v) /*π\n*/ ,"]
    | .index_signature =>
      ["[]", "[ /*🍐*/ ]:T;", "[k?]", "[k?,]:U", "[k?:string]:T", "[k,]", "[...k:K[]]:V",
       "[k:string, i:number,]:F<T>;", "[k:K] /*🍐\n*/ ,", "[𐐀 /*π*/ ?: F<K> /*🍐*/ ]\n:V\n;"]
    | .named_signature =>
      ["x", "x?", "get():T;", "set?:T;", "new:T", "new?():T", "n\\u0065w:T", "x\n()", "m<>():T", "m /*π*/ <T,>(x:T,):T,",
       "m?(x:T):x is U;", "x?:T = v;", "x:T /*🍐\n*/ ,", "m()\n;", "'str'?:T;", "1:U", "1n():T", "[k]:T"]
    | _ => ["()", "();", "(),", "new()", "new\n<T>()", "<>()", "new<>(): T;",
          "<T,>(x:T,):T,", "new /*π*/ <T extends U>(...x:T[]): F<T>;",
          "(x:T):x is U;", "(x:T): asserts x is T", "()\n: T,", "() /*🍐\n*/ ,", "new()\n;"]
  let errors := match rule with
    | .accessor_signature => [("get x():", 1110), ("set x(v:T) y:T", 1005), ("g\\u0065t x():T", 1260)]
    | .index_signature => [("[k:]:T", 1110), ("[k?:K]:", 1110), ("[k:K] /*🍐*/ x:T", 1005)]
    | .named_signature =>
      [("x:T y:U", 1005), ("m() /*🍐*/ x:T", 1005), ("m() => T", 1005), ("x:", 1110), ("x:T =", 1109)]
    | _ => [("() new()", 1005), ("():T /*🍐*/ (x):T", 1005), ("() => T", 1005),
          ("()\n=> T", 1005), ("new() => X", 1005), ("n\\u0065w():T", 1260)]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("signature." ++ ext) | throw (IO.userError ext)
    let ctx := Initial.Context.forFile kind false
    for before in ["type F = {", "interface F {"] do
      for (after, tests) in [(" /*🍐*/ }", plain.map (·, 0) ++ errors),
          (" /*🍐\n*/ new() }", [(beforeNew, 0)]), ("\nm():U }", [(beforeMethod, 0)])] do
        for (input, code) in tests do
          let name := s!"{group}{cases.size}.{ext}"
          cases := cases.push (← markedCase name before input after code fun src =>
            match rule with
            | .accessor_signature => Initial.run grammar src (ranks.fuel src) .accessor_signature ctx
            | .index_signature => Initial.run grammar src (ranks.fuel src) .index_signature ctx
            | .named_signature => Initial.run grammar src (ranks.fuel src) .named_signature ctx
            | _ => Initial.run grammar src (ranks.fuel src) .call_signature ctx)
  return cases

private def modifierCases : IO (Array Json) := do
  let mut tests : Array (String × String × Nat) := #[
    ("export", " default interface", 0), ("export", " type extends T", 0),
    ("static", "\nT", 0), ("export", " /*🍐\n*/ T", 0), ("default", "\ninterface", 0)]
  for word in Rule.modifier.alts.map Entry.label do
    let c :: rest := word.toList | throw (IO.userError "Empty modifier")
    let hex := String.ofList (Nat.toDigits 16 c.toNat)
    let escaped := "\\u{" ++ hex ++ "}" ++ String.ofList rest
    let tail := if word == "default" then " interface" else " T"
    tests := (tests.push (word, tail, 0)).push (escaped, tail, 1260)
  let mut cases := #[]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("modifier." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for (before, after, ctx) in [("type A<out", ">=T;", root),
        ("async function* f(){type A<out", ">=T;}", root.enter (.functionBody .asyncGenerator))] do
      for (input, tail, code) in tests do
        let name := s!"modifier{cases.size}.{ext}"
        cases := cases.push (← markedCase name before input (tail ++ after) code fun src =>
          Initial.run grammar src (ranks.fuel src) .modifier (ctx.enter .typeParameterModifiers))
    let before := "export"
    let read := fun src => Initial.run grammar src (ranks.fuel src) .modifier root
    for (word, gap, code) in [("const", " ", 0), ("const", "\n", 0), ("const", " /*🍐\n*/ ", 0),
        ("c\\u006fnst", " ", 1260), ("\\u{63}onst", " /*π*/ ", 1260)] do
      let name := s!"modifier{cases.size}.{ext}"
      cases := cases.push (← markedCase name before word (gap ++ "enum E { A }") code read)
    for tail in [" x = 1;", " [x] = xs;", " /*π*/ {x} = obj;"] do
      let name := s!"modifier{cases.size}.{ext}"
      let text := before ++ " /*🍐*/ const" ++ tail
      let .fail .miss := read (Spec.Lexical.utf8_text text) before.toUTF8.size
        | throw (IO.userError s!"Unexpected modifier in {text}")
      cases := cases.push (Json.mkObj [("name", .str name), ("text", .str text), ("miss", .bool true)])
  return cases

private def delimitedCase (name before input after : String) (code : Nat)
    (parse : Source → Nat → Initial.Reply Delimited) : IO Json := do
  let head := before ++ " /*🍐*/ " ++ input
  let text := head ++ after
  let src := Spec.Lexical.utf8_text text
  let fields ← match parse src before.toUTF8.size with
    | .hit a stop tr => do
      unless code == 0 && stop == head.toUTF8.size do throw (IO.userError text)
      let items ← itemsJson a.items fun n _ => treeJson src n
      let args := Json.mkObj [("span", rangeJson a.span), ("items", items)]
      let trace := tr.tokens.map fun t => (t.goal.name, t.row)
      pure [("args", args), ("stop", toJson stop), ("trace", toJson trace),
        ("marks", toJson (tr.marks.map markJson))]
    | .fail (.syntaxError p) => do
      if code == 0 then throw (IO.userError text)
      pure [("code", toJson code), ("start", toJson p), ("error", .str "syntaxError")]
    | _ => throw (IO.userError s!"Unexpected list result in {text}")
  return Json.mkObj (("name", .str name) :: ("text", .str text) :: fields)

private def typeParameterCases : IO (Array Json) := do
  let mut cases := #[]
  let allModifiers := "<const in out static readonly async declare public private protected " ++
    "accessor abstract override export default interface extends U = V>"
  let plain := ["<>", "< /*🍐*/ >", "<T>", "<T,>", "<T,U,V>", "<T extends Foo<U>=X, V,>",
                allModifiers, "<in T, out U, in out V, const W>", "<out, in out, out out, out out T>",
                "<const const T>", "<const in out T extends +1 = X>", "<in /*🍐*/ out /*π*/ T>",
                "<out export type extends T>", "<out export default\ninterface>", "<out export\nT>",
                "<static static>", "<static st\\u0061tic extends T>", "<static readonly static extends T>",
                "<static /*🍐\n*/ T>", "<out\nextends U>", "<out /*🍐\n*/ extends T>", "<out = U>",
                "<o\\u0075t>", "<in o\\u0075t>", "<out n\\u0075mber>",
                "<T extends A<B<C>>, U = D<E<F>>>", "<T extends A | B & C = B>", "<T\nextends\nU =\nV,>",
                "<T extends U extends infer X ? X : never = U>", "<T extends [x?: T,...U[]] = []>",
                "<T extends typeof A.B<C> = A[C]>", "<𐐀, \\u0055, n\\u0075mber>", "<await, yield>",
                "<T extends +1>", "<T extends +1 = X>", "<T extends -x>", "<T extends -1>",
                "<T extends ~x>", "<T extends ++x>", "<T extends delete x>", "<T extends /x/g>",
                "<T extends (+1)>", "<T extends (-1)>", "<T extends !x>",
                "<T extends /*🍐*/ + /*π*/ x /*🍐*/ = /*π*/ F<U>, V>",
                "< /*π*/ T /*🍐*/ extends /*π*/ A /*π*/ = /*🍐*/ U /*π*/, /*🍐*/ V /*π*/ >"]
  let errors := [("<,>", 1139), ("<T,,U>", 1139), ("<T, /*🍐*/ ,>", 1139), ("<if>", 1139), ("<#x>", 1139),
                 ("<export T>", 1139), ("<default interface>", 1139), ("<const #x>", 18016), ("<const 1>", 1003),
                 ("<in>", 1359), ("<const\nT>", 1359), ("<out extends T>", 1359), ("<out export type>", 1359),
                 ("<static static T>", 1005), ("<out /*🍐\n*/ T>", 1005), ("<static st\\u0061tic T>", 1005),
                 ("<\\u0069n T>", 1260), ("<o\\u0075t T>", 1260), ("<st\\u0061tic T>", 1260),
                 ("<T U>", 1005), ("<T = V", 1005), ("<T extends, U>", 1110), ("<T extends = X>", 1110),
                 ("<T=,U>", 1110), ("<T extends U = >", 1110), ("<T ext\\u0065nds U>", 1260),
                 ("<T extends>", 1109), ("<T extends +>", 1109), ("<T extends delete>", 1109),
                 ("<T extends +x**y>", 17006), ("<T extends +x + y>", 1005),
                 ("<T extends +x = >", 1110), ("<T extends await x = yield>", 1005),
                 ("<T extends n\\u0075mber>", 1260), ("<T=\\u006eumber>", 1260)]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("params." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for (before, after, ctx, tests) in
        [("type A", "=T;", root, plain.map (·, 0) ++ errors),
         ("async function* f(){type A", "=T;}", root.enter (.functionBody .asyncGenerator),
          [("<T extends F<await,yield> = await, U = yield>", 0), ("<T extends await x = yield>", 0),
           ("<const T extends await x = yield>", 0), ("<in await>", 1003), ("<out yield>", 1003),
           ("<await>", 1139), ("<yield>", 1139)])] do
      for (input, code) in tests do
        let name := s!"typeParameters{cases.size}.{ext}"
        cases := cases.push (← delimitedCase name before input after code fun src =>
          Initial.run grammar src (ranks.fuel src) .type_parameters ctx)
  return cases

private def moduleCases : IO (Array Json) := do
  let mut cases := #[]
  for ext in ["ts", "tsx", "mts", "cts", "d.ts", "d.mts", "d.cts"] do
    let some kind := FileKind.ofName ("module." ++ ext) | throw (IO.userError ext)
    let ctx := Initial.Context.forFile kind false
    for text in ["import('m');", "import A = B.C;", "export as namespace Lib;",
        "namespace A { export type X = T; }", "declare module 'm' { export {}; }",
        "import A = require('m');", "export import A = B.C;", "export = value;",
        "import type {X} from 'm';", "export default x;", "export default interface I {}",
        "namespace A { import.meta; }", "import A = B.C; import.meta;",
        "import.meta; /*🍐*/ export {}; import 'm';", "import.meta; export type T = number;",
        "export as namespace Lib; import('m'); export * from 'm';",
        "namespace M { import 'a'; } export declare namespace N {}",
        "const x=1;", "let x!: T, y=1;", "var x = import.meta;",
        "export const x = 1;", "namespace N { export let x:T; }",
        "import.meta; export declare var x: T;", "declare let x: T; export {x};",
        "class C {}", "export default class {}", "@d export class C{}", "class C { x = import.meta; }",
        "try { import.meta; } catch (e: unknown) {}"] do
      let src := Spec.Lexical.utf8_text text
      let .hit items stop _ := Initial.run grammar src (ranks.fuel src) .statement_list ctx 0
        | throw (IO.userError text)
      unless stop == src.length do throw (IO.userError s!"Partial module at {stop} in {text}")
      cases := cases.push (Json.mkObj [("name", .str s!"module{cases.size}.{ext}"), ("text", .str text),
        ("trees", toJson (← items.values.mapM (treeJson src))),
        ("indicator", indicatorJson src items.values)])
  return cases

private def statementExamples : List String :=
  ["var x, y = 1, z;", "var ;", "let x!: T, y=1;", "let x=1,;", "const x;", "let\nx = 1;",
   "let(x); using(x); using[x];", "using x = open(); using {p} = r;", "using\nr = open();",
   "await using x = open();", "await\nusing x = open();", "await using\nr = open();",
   "const [x,, ...rest]=items;", "let {x:y=1, z} = obj;", "let x\n!y;",
   "export declare var x: T;", "export const x = 1;", "const enum E { A }",
   "if (x) if (y) a(); else b();", "if (x) {if (y) a();} else b();", "if (p) ; else if (q) {}",
   "outer\n: { break outer; }", "outer: while(x) {continue outer;}", "break\nlabel;",
   "continue /*🍐\n*/ label;", "return /*🍐\n*/ x;", "return a, b;", "return",
   "throw e;", "throw\nx;", "throw\n;", "throw /*\n*/ e;", "with (x) { debugger; }",
   "while (x) break;", "do {} while (p)x;", "do ; while (p);", "do {} while (p)\nx;",
   "for (;;) ;", "for (let x=(a in b); x; x++);", "for (x in xs) {}", "for (k in a, b);",
   "for (x = p ? a in b : c;;);", "for (var a,b in xs);", "for (const x, y of xs);",
   "for (using of xs);", "for (using x of xs);", "for (using of=0;;);",
   "for (using of: T;;);", "for (using of;;);", "for (let of xs);", "for (let of of xs);",
   "for await (const [k,v] of xs);", "for (await using x of values) {}",
   "switch (x) {}", "switch (x) {case 1: case 2: f(); break; default: default:}",
   "switch (x) {case a: switch (y) {case b: break;} case c: {} default: return}",
   "try {} catch {}", "try {} catch ({x}) {throw x;} finally {}",
   "try {} catch (e: unknown) {}", "try {} finally { debugger; }",
   "try { try {} catch (e) {} } finally { return; }"]

private def statementErrors : List (String × Nat) :=
  [("let x = ;", 1109), ("if (x {}", 1005), ("throw;", 1109), ("for (x of a,b);", 1005),
   ("for (let x!: T;;);", 1005), ("for await (x in y);", 1005), ("for (x; y) {}", 1005),
   ("do {} while (x;", 1005), ("switch (x) {case 1 break;}", 1005), ("try {}", 1472),
   ("try {} catch (e {}", 1005), ("try {} catch (e!: T) {}", 1005), ("try {} finally ;", 1005)]

private def inNamespace (body : String) : String := "namespace N { " ++ body ++ " }"

private def declarationCases : IO (Array Json) := do
  let mut cases := #[]
  let plain := ["type A = intrinsic", "type B = intrinsic.X", "type C = (intrinsic)", "type type = interface;",
    "type interface = type", "type X = ??T", "type X = function(number): void", "type X = [number?]",
    "type 𐐀 /*🍐*/ <T extends U = V,> = F<T, U>;", "type X = import('m').T",
    "type Key<T extends string> = `on${Capitalize<T>}${\"\" | \"Once\"}`",
    "declare type A = intrinsic;", "export type Name = string;", "export declare type X<T,>=T",
    "export\ntype T = number", "public readonly type T = number;", "@d declare type T = A",
    "namespace N { let x!: T; if (x) { return x; } }",
    "namespace N { for (let i=0; i<n; i++) try { f(i); } finally {} }",
    "interface I {}", "interface type<T> { value: T; f(n: number): T }",
    "declare interface I<T> { readonly x?: T; (x:T): void; }", "export default interface I {}",
    "export default interface\nI {}", "interface I<T> extends A<T>, ns.B { x:T }",
    "interface X extends A<T> {}", "interface X extends A<T>\n{}", "interface X extends A\n<T> {}",
    "interface X extends A<B<T>> {}", "interface X extends mixin(B)<T> implements I, J {}",
    "interface I extends {}", "interface I extends {} {}", "interface I extends {}, A {}",
    "interface X extends A, {}", "interface I implements A {}", "interface I extends implements.X {}",
    "interface I extends A extends B {}", "declare interface 𐐀<T> extends A /*🍐*/ <T>, B { [k:string]:T }",
    "enum E {}", "enum\nE { /*🍐*/ }", "const\nenum E { A, B = 2, }",
    "enum E { [k], 1, 2n, 'quoted', if, def\\u0061ult = f(x), }",
    "export const enum E { A = -1, B = ns.f(A) }", "declare enum E { A, B }",
    "export declare const enum E { A = 1 << 2, B = A | 1, C = A + 2 * 3, D = 2 ** 3 ** 4 }",
    "enum E { [a + b] = x in y, X = 1 + 2 + 3 }",
    "enum E { A, /*🍐*/ #p }", "declare enum E { #x = 22 }",
    "declare namespace N { enum E { #𝒙, '#ok', #y = 3 } enum F { #z } }",
    "namespace N {}", "module M {}", "export namespace A.B.C { export enum E { X } }",
    "namespace N.#key {}", "module A. /*🍐*/ #𐐀.default { export {x} }",
    "declare namespace 𐐀 /*🍐*/ . /*π*/ B. default { interface I {} }",
    "module A. /*🍐*/ B.def\\u0061ult { type T = number }",
    "module 'm';", "declare module '*.css'", "declare module 'm' { export type T = string; }",
    "module 'm'\n{ ; }", "global {}", "declare global\n{ interface Window {} }",
    "declare gl\\u006fbal {}", "declare module 'm' { export enum E { X=1 }; interface I extends X {} }",
    "namespace N { type(x); ({}) }", "export declare namespace N.A.B { export type T = number }",
    "namespace N { ; {} {\n} { ; { x; } } }", "namespace N { x\nf(y); { /*🍐\n*/ g() } }",
    "namespace N { private\nin x; }", "namespace N { private enum E {} }",
    "namespace N { module 'm' }", "namespace N { namespace A.B { type T = intrinsic } }",
    "import 'm'", "import '🍐' with {type:'json'};", "import 'm'\nwith {\n'x':1, x:f(y), #k:'a',}",
    "import 'm' assert {}", "import X from source()", "import X, * as ns from 'm';",
    "import {} from 'm';", "import X, {Y, Z as W,} from 'm' assert {type:'json'};",
    "import {type, type as, type as X, type as as, type as as Y, type T, type T as U} from 'm';",
    "import {default as d, '🍐' as 𐐀, #x as #y, type 'x' as V} from 'pkg';",
    "import {ty\\u0070e U, type \\u0061s X, type as \\u0061s T, fr\\u006fm} from 'm';",
    "import type from 'm';", "import type from from 'm';", "import type, {T} from 'm';",
    "import type {X, type Y} from 'm';", "import type * as ns from 'm';",
    "import t\\u0079pe /*🍐*/ T from 'm';", "import type\nX from 'm';",
    "import defer 'm';", "import defer from 'm';", "import defer from from 'm';",
    "import defer, {} from 'm';", "import defer * as ns from 'm';", "import defer X from 'm';",
    "import defer {x} from 'm';", "import d\\u0065fer\n* as N from 'm';",
    "import A = B;", "import A = B. /*🍐*/ C.D;", "import X = require.X;", "import M = require(x, y);",
    "import type from = require('m');", "import type = A;", "import defer = A.B;",
    "import type T = M.\\u0054;", "export import X = require(source());",
    "export {};", "export {x, x as default, type T, type X as Y,};", "export type {T};",
    "export {type, type as, type as X, type as as, type as as Y} from 'm';",
    "export {'🍐', 'x' as 'y', default as 𐐀, #x as #y, type as as 'k'} from 'm';",
    "export {X} from 'm' with {type:'json', 'k':f(x)};", "export type {Y} from 'm' assert {k:'v'};",
    "export * from 'm';", "export type * from 'm';", "export * as ns from 'm';",
    "export type * as '🍐' from 'm';", "export * as #x from 'm' with {};",
    "export default x;", "export default await load('m')", "export = x;", "export = f(x);",
    "export default x < y;", "export = x > y;", "export {await};",
    "export as namespace Lib;", "declare module 'pkg' { import A = B; export {A}; }"]
  let nested := ["type T = intrinsic", "type X = intrinsic.T", "type X<T extends F<await,yield>> = yield",
    "type X<T = await> = yield", "type X<T extends await x> = yield",
    "interface I<T> extends A<T> { x: T }", "declare type T = string;",
    "enum E { await = yield, yield = await, [await] = f(yield) }",
    "namespace N { enum E { A = await } }",
    "import {yield as y, await as a} from 'm';", "import type T = require('m');",
    "export {yield as await};", "export * from 'm' with {key:await x};",
    "export default await f(x);", "export = await x;", "export as namespace Lib;"]
  let errors := [("type T = ;", 1110), ("type T number;", 1005), ("type X = intrinsic<T>", 1005),
    ("type X = function(x: number): void", 1005),
    ("type X = intrinsic | T", 1005), ("type X = intr\\u0069nsic", 1260), ("t\\u0079pe X = T", 1260),
    ("declare type\nX = Y", 1142), ("declare type /*π\n*/ X = Y;", 1142),
    ("interface X { p: }", 1110), ("interface I {", 1005), ("interface I extends A", 1005),
    ("enum E { , }", 1132), ("enum E { A,, B }", 1132),
    ("enum {}", 1003), ("enum E { A B }", 1357), ("enum E { A = /*🍐*/ }", 1109),
    ("en\\u0075m E {}", 1260), ("const en\\u0075m E {}", 1260),
    ("namespace 'm' {}", 1003), ("namespace A. /*🍐*/ {}", 1003), ("module M;", 1005),
    ("namespace N {", 1005), ("namespace N { private in x; }", 1128),
    ("namespace N { private #field; }", 1128),
    ("n\\u0061mespace N {}", 1260), ("m\\u006fdule 'm';", 1260),
    ("import {default} from 'm';", 1003), ("import {'🍐'} from 'm';", 1003),
    ("import {x as 'y'} from 'm';", 1003), ("import {type X as class} from 'm';", 1003),
    ("import {x as } from 'm';", 1003), ("import * as if from 'm';", 1359),
    ("import X = A.class;", 1359), ("import X = A.;", 1003), ("import X = require();", 1109),
    ("import X = A.#x;", 1003), ("import X = A.<T>x;", 1005),
    ("import A = require('m', x);", 1005), ("import 'm' with {k:1;}", 1005),
    ("import X = requ\\u0069re('m');", 1260), ("import X fr\\u006fm 'm';", 1260),
    ("import {x \\u0061s y} from 'm';", 1260), ("import * from 'm';", 1005),
    ("import 'm' with {x:};", 1109), ("import 'm' assert {k 1};", 1005),
    ("export *;", 1005), ("export * as N;", 1005), ("export {x as };", 1003),
    ("export default ;", 1109), ("export = ;", 1109), ("export as namespace ;", 1003),
    ("export * from 'm' w\\u0069th {};", 1260), ("export t\\u0079pe {T};", 1260)]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("decl." ++ ext) | throw (IO.userError ext)
    let statements := statementExamples.map (fun s => (inNamespace s, 0)) ++
      statementErrors.map (fun (s, code) => (inNamespace s, code))
    let root := Initial.Context.forFile kind false
    for (before, after, ctx, tests) in
        [("", "", root, plain.map (·, 0) ++ errors ++ statements),
         ("", "\ntype U = Y;", root, [("type X = T", 0), ("declare module 'm'", 0)]),
         ("", "\nx;", root, [("global", 0)]),
         ("", "\nassert(x);", root, [("import 'm'", 0), ("export {x} from 'm'", 0)]),
         ("", "\nwith (x) {}", root, [("export * from 'm'", 0)]),
         ("", if ext == "tsx" then "\n<T/>;" else "\n<T>x;", root,
          [("import A = B.", 0), ("import type A = B.C /*π*/ .", 0)]),
         ("async function* f(){", "}", root.enter (.functionBody .asyncGenerator),
          nested.map (·, 0) ++ [("type X<T extends await> = yield", 1109),
            ("import {await} from 'm';", 1003), ("import {x as yield} from 'm';", 1003)])] do
      for (input, code) in tests do
        let name := s!"declaration{cases.size}.{ext}"
        cases := cases.push (← markedCase (checkEnums := true) name before input after code fun src =>
          Initial.run grammar src (ranks.fuel src) .declaration ctx)
    for input in ["type(x);", "interface.x;", "type\nT = Y;", "type /*🍐\n*/ T = Y;", "interface\nI;",
        "module(x);", "namespace.x;", "module\n'm';", "namespace /*🍐\n*/ N;", "global();",
        "import('m');", "import.meta;", "import<T>('m');"] do
      let name := s!"declaration{cases.size}.{ext}"
      let text := " /*🍐*/ " ++ input
      let src := Spec.Lexical.utf8_text text
      let .hit none 0 tr := Initial.eval src (Initial.run grammar src (ranks.fuel src)) root 0
          (Initial.opt (r := .statement) (.ref .declaration))
        | throw (IO.userError s!"Expected declaration rollback in {text}")
      unless tr == {} do throw (IO.userError s!"Unexpected trace in {text}")
      cases := cases.push (Json.mkObj [("name", .str name), ("text", .str text), ("miss", .bool true)])
  return cases

private def typeCases : IO (Array Json) := do
  let mut cases := #[]
  let plain := ["any", "unknown", "string", "number", "bigint", "symbol", "boolean", "undefined",
                "never", "object", "void", "this", "true", "false", "null", ".25", "0xF_F", "0b1_0n",
                "-1", "- /*π*/ 0x10n", "'\\uD800'", "`a\\u{61}\\8`", "( this )", "(( /*π*/ -1n ))"]
  let dotted := ["any", "unknown", "string", "number", "bigint", "symbol", "boolean", "undefined",
                 "never", "object"].map (· ++ ".class")
  let refs := ["T", "intrinsic", "if<T>", "n\\u0075mber.X", "\\u{61}ny.X", "A.\\u0069f.\\u{61}", "#lead.A<T>",
               "A /*🍐*/ . /*π*/ 𐐀.B", "T.<U>", "A.B. /*π*/ <C.D,>", "F.\nA.B<X. /*π*/ <U>,V,>",
               "F\n.<U>", "F<>", "F<  >", "F<T,>", "F<T /*π*/, -1, -2n,>", "A<B<C<D>>>",
               "Box<type,as,number.X<T>>", "(F< (this), (string), null >)", "T\u0085<U>"]
  let composites := ["|A", "&A", "|&A", "| & A & B | & C", "A | if", "A & B | C & D",
                     "A | B | C", "A & B & C", "(A | B) & (C | D)", "A /*🍐*/\n | /*π*/ & 𐐀 \n& B",
                     "F<|A & B, C | &D,>", "(A & B) | -1n | true"]
  let missing := ["|", "&", "A |", "A & /*🍐*/ ", "&|A", "A | | B", "A & & B", "A & | B",
                  "(A |)", "F<A |,B>", "F<A &>"].map (·, 1110)
  let postfixes := ["A[]", "A[ ][]", "A[T]", "A[][K]", "A[K][]", "A[ B[C[D]] ][ K | L & M ][]",
                    "A[-1n]", "A[|if]", "(A | B)[K][] & C[D]", "F<A[B], C[]>['p']",
                    "A /*🍐*/ [ /*π*/ ] [ /*🍐*/ 𐐀 ]", "A[\nT]", "A[\n]", "A[(-1n)]"]
  let groups := ["T<(-1)>", "T<((-1n))>", "T<(- /*🍐*/ .25)>", "T[(-1n)]", "T[(const)]",
                 "T<((const)),(default),(export),(in),(#x)>", "T[((private))]", "T<((T | U))>",
                 "T<(-1n), ((number)),>", "(if)"]
  let operators := ["keyof A", "unique symbol", "readonly A[]", "keyof readonly T[K][]",
                    "keyof new", "readonly new<T>[]", "unique new.X", "keyof n\\u0065w",
                    "keyof readonly new", "keyof new | X", "T<keyof new>",
                    "(keyof T)[K]", "keyof (T | U)[]", "keyof T & unique symbol | readonly U[]",
                    "readonly unique keyof A", "keyof readonly unique symbol[]", "keyof\nA.B<C<D>>",
                    "readonly /*🍐*/\n /*π*/ T[]", "keyof if", "keyof #x", "A.keyof.unique.readonly",
                    "A.k\\u0065yof", "keyof N.readonly", "keyof -1n", "keyof A[keyof B]"]
  let operands := ["keyof", "unique", "readonly /*🍐*/ ", "keyof .X", "keyof | A", "keyof & A",
                   "A[readonly]", "(unique)", "F<keyof, A>", "readonly +A", "unique -x"].map (·, 1110)
  let escaped := ["k\\u0065yof A", "un\\u0069que symbol", "r\\u{65}adonly T[]",
                  "keyof r\\u0065adonly T[]"].map (·, 1260)
  let queries := ["typeof f", "typeof f<T>", "typeof f<>", "typeof f<  >", "typeof A.B<C<D>, E[],>",
                  "typeof A.<T>", "typeof A\n.<T>", "typeof A.\nB<C>", "typeof\nA.B",
                  "typeof A /*🍐*/ . B /*π*/ <T>", "typeof if", "typeof this", "typeof #x",
                  "typeof #lead.class", "typeof typeof", "typeof t\\u0068is.\\u0069f",
                  "typeof \\u006beyof", "keyof typeof f<T>[K][]", "typeof g<typeof f<T>, typeof A.B>"]
  let queryErrors := [("typeof", 1003), ("typeof /*🍐*/ ", 1003), ("typeof #", 1127),
                      ("typeof .X", 1003), ("typeof [1]", 1003), ("typeof <T>", 1003),
                      ("typeof (A)", 1003), ("typeof A.#y", 1003), ("typeof A.", 1003),
                      ("typeof A.\nx is", 1003), ("typeof A<if>", 1005), ("typeof A<,>", 1110),
                      ("type\\u006ff A.B", 1260), ("\\u{74}ypeof f<T>", 1260)]
  let suffixes := ["T!", "T?", "T![]", "T![]?", "T!?", "T[K]?", "T /*🍐*/ ?", "T!!", "T! /*π*/ ![] /*🍐*/ ?",
                   "A[B?]", "A! | B?", "A! & B[]?", "(T!)?", "F<T?, A[B!]?,>", "typeof f<T>![]?",
                   "keyof T!", "T\u0085?"]
  let suffixErrors := [("T![", 1005), ("T![if]", 1005), ("F<T!,,U>", 1110), ("A[T?", 1005),
                       ("T! /*", 1010), ("T? #", 1127), ("T? /*", 1010)]
  let prefixes := ["*", "?T", "??T", "???T", "!T", "!!T", "?&T", "?|T", "??|U", "*[]", "*?",
                   "!A[]", "?A[]", "!A | B", "?A | B", "?A & B", "!?A | B", "?!T", "!*",
                   "!keyof<T>", "!infer", "!new", "!readonly", "!unique", "!(keyof T)", "!#x",
                   "? /*🍐*/ \n T", "!\nT", "(?)", "F<?, ?,>", "F<F<?>>", "A[? | B]", "?T?", "? if"]
  let prefixErrors := ["?", "!", "??", "?:", "A[?]", "?&", "?|", "??=", "**=", "???=",
                       "? /*🍐*/", "! /*π*/"].map (·, 1110)
  let typeLiterals :=
    ["{}", "{ /*🍐*/ }", "{ readonly [k: string]: T }", "{ [Symbol.iterator](): I; new(): C; (): V }",
     "{x:T\ny:U}", "{ get x():T; set x(v:T), }", "{ public readonly x?:T, private m?():U }",
     "{ #p:T; readonly #q:U; get #x():T; set #x(v:T) }",
     "{ m<T>(x:T):{v:T}; new():{x:T} }", "{ new?():T; get():U; set?:V, }",
     "{ /*π*/ readonly [k:K]:V /*🍐\n*/ x:T, }", "{ [key]?:T; [k?:K]:V; []:U }"]
  let badTypeLiterals :=
    [("{x:T /*🍐*/ y:U}", 1005), ("{x:}", 1110), ("{[k:]:T}", 1110), ("{m() => T}", 1005),
     ("{read\\u006fnly x:T}", 1260), ("{x:T", 1005)]
  let mappedTypes :=
    ["{ [K in T] }", "{ readonly [K in keyof T]?: T[K] }", "{ +readonly [K in A | B]-?: K; x:T, }",
     "{ [K in T as K]:V\nm():U }", "{ [K in T]:U /*🍐\n*/ readonly x?:V; }",
     "{ /*π*/ - /*🍐*/ readonly [ 𐐀 in T as F<𐐀> ] + /*π*/ ? : U; }"]
  let mappedAliases :=
    ["{ -readonly [K in keyof T as Exclude<K, X>]+?: T[K] }", "{ [K in T as K extends X ? K : never]?:V }",
     "{ [K in T]:{ [P in K]:V }; }", "{ [K in T as `get${Capitalize<K>}`]:T[K] }"]
  let badMappedTypes :=
    [("{ +readonly [K /*🍐*/ T]:V }", 1005), ("{ [K in T] + /*π*/ :V }", 1005),
     ("{ [K in T] - readonly:V }", 1005), ("{ [K in T]:V, x:T }", 1005),
     ("{ [K in T]:V x:U }", 1005), ("{ [K in ]:T }", 1110), ("{ [K in T as ]:T }", 1110)]
  let templateTypes :=
    ["`${T}${U}`", "`${`inner${T}`}`", "`🍐${ /*π*/ 𐐀 /*🍐*/ }é`",
     "`a${ {x:T} /*π*/ }b${keyof T}c`", "`${T extends U ? A : B}`",
     "`\\u{1f350}${T}\\n${U}\\x61`", "F<`${T}`, `${U}`>"]
  let badTemplateTypes :=
    [("`\\8${T}`", 1488), ("`${T}\\9${U}`", 1488), ("`${T}🍐\\8`", 1488),
     ("`${T", 1005), ("`${}`", 1110), ("`${T}${ /*π*/ }`", 1110)]
  let importTypes :=
    ["import(\"m\")", "typeof import(\"m\").f", "typeof\nimport('m').ns.F<T>",
     "import('m')<>", "import(T)<U>", "import('m').X<>", "import('m').X<T>", "import('m').X<<T>()=>T>",
     "import('m').ns.X. /*π*/ <T>", "import('m').ns.F<A<B<C>>, D,>",
     "import('m').F<import('n').X>", "import(`./${T}`).X", "`a${import('m').X}b`",
     "import(\"m\", { with: { type: \"json\" } }).X", "import('m', {assert:{}})",
     "import('m', {with:{\n}})", "import('m', {with:{class:true, #x:42}})",
     "import('m', {with:{type: x = y, kind: format}})",
     "import('m', {assert:{'resolution-mode':'import', \"type\":format,},})",
     "typeof import /*🍐*/ ( 'm', { with: { /*π\n*/ type: fmt.json, 'pattern': /a/g, }, } ).X<T>",
     "import('m', {with:{cl\\u0061ss:'ok'}}).\\u0069f"]
  let badImports :=
    [("import()", 1110), ("import('m'", 1005), ("import('m').", 1110),
     ("import('m', {})", 1005), ("import('m', {other:{}})", 1005),
     ("import('m', {with {}})", 1005), ("import('m', {assert: 0})", 1005),
     ("import('m', {with:{x:1; y:2}})", 1005),
     ("import('m', {with:{ /*🍐*/ 0:'json'}})", 1478), ("import('m', {with:{type 'json'}})", 1005),
     ("import('m', {with:{type: /*π*/ }})", 1109), ("import('m', {with:{}}", 1005),
     ("imp\\u006frt('m')", 1260), ("type\\u006ff import('m')", 1260),
     ("import('m', {w\\u0069th:{}})", 1260), ("import('m', {\\u{61}ssert:{}})", 1260)]
  let jsdocFunctions :=
    ["function", "f\\u0075nction", "function()", "function\n()", "function(number): void",
     "function(this:T, new:U, ...V=, T=,)", "function(th\\u0069s:T, n\\u{65}w:U)",
     "function( /*🍐*/ ... /*π*/ T /*π*/ =, U): V", "function(x is T): x is T",
     "function(asserts x is T): asserts x", "function(function(T):U):function()",
     "function(T extends U ? X : Y): V", "A extends function(T): T extends U ? X : Y ? B : C",
     "function(module, T)", "function(module /*🍐*/ , T)", "function( /*🍐*/ module:pkg-a#Foo`T`🍐, T)",
     "function(this:module:pkg.T, new:module:pkg.U, T)", "function(module:pkg.T), T)",
     "function(module /*π*/ :pkg.T, T)", "function(module\n* :pkg.T, T)", "function(module:pkg/**/x, T)",
     "function(\n*)", "function(number\n* | string)", "function(number/*🍐\n*/ * | string)",
     "function(T |\n* U)", "function(T |\n* number)", "function(T |\n* *)",
     "function(T | // 🍐π\n* /*梨*/ *)", "function(T |\n*\n* )",
     "function(...\n* U)", "function(T\n* , U\n* )", "function(T\n* =, U)",
     "function(U\r\n* ,)", "function(this:T\n* & V, U)",
     "function(T |\n* F<\n* U>)", "function(T |\n* 𐐀)", "function(T |\n* -1)",
     "function(module\n* , T)", "function(function(\n* T))", "function(function(T=\n* , U))",
     "function(module:\\u{61}, module:x\\u{30}, module:\\u0061, T)", "function(module:\\u00zz, T)"]
  let badJsdocFunctions :=
    [("function(x: number): void", 1005), ("function(this)", 1005), ("function(new /*🍐*/ T)", 1005),
     ("function(this:)", 1110), ("function(...)", 1110), ("function(number):", 1110),
     ("f\\u0075nction()", 1260), ("function(n\\u0075mber)", 1260),
     ("function(m\\u006fdule:pkg, T)", 1260), ("function(module:x , T)", 1005),
     ("function(\n* number)", 1005), ("function(number\n* * | string)", 1005),
     ("function(number\n*= string)", 1005), ("function(number\n** string)", 1005),
     ("function(T=\n* , U)", 1005), ("function(function(T\n* * , U))", 1005),
     ("function(T,\n* U)", 1005), ("function(T |\n* 1__2)", 6189),
     ("function(module:\\u{30}, T)", 1005), ("function(module:\\u{61, T)", 1199),
     ("function(module:pkg.T)", 1005)]
  let functionTypes :=
    ["| (() => T)", "& (abstract new () => T)", "A | B | (<T>(x:T)=>T)", "A & B & (new() =>T)",
     "(public readonly x: T)=>U", "(static\nx)=>U", "(static static)=>T", "(readonly x)", "(readonly x)=>T",
     "(public [x]: T)=>T", "(public x)=>T", "(p\\u0075blic)=>T", "(x, @d /*🍐*/ y:T)=>T", "<T>(@d x)=>T",
     "() => T", "(x)=>T", "(x)", "(x?)=>T", "(x,y:U,) => T", "(x)\n/*π*/=> T",
     "(this:T,...xs:T[])=>T", "(x:T)=>x is T", "(x:T)=>asserts x is T", "(this:T)=>this is T",
     "([x],{y})=>T", "({x})=>T", "([x])", "(x | y)", "<>()=>T", "<T extends U,>(x:T)=>T",
     "<T extends U = V>(x?:T)=>F<T>", "<T extends () => U>(x:T)=>T", "F<<T>()=>U>",
     "A extends () => T extends U ? X : Y ? B : C", "(x: () => T) => () => T", "new(x:()=>T)=>()=>T",
     "(() => T)[]", "() => A | B", "A | (()=>T)", "(th\\u0069s)=>T", "(n\\u0075mber)=>T",
     "(\\u{78}?:T)=>T", "(x /*🍐*/ : /*π*/ T) /*🍐*/ => /*π*/ U"]
  let badFunctions :=
    [("()", 1005), ("(x?)", 1005), ("(x,)", 1005), ("(x:T) /*🍐*/ ", 1005), ("(x: T => U", 1005),
     ("(public x:T)", 1005), ("(public x)", 1005), ("(public ...x)", 1005), ("(public ...x)=>T", 1005),
     ("(p\\u0075blic x)", 1005), ("(p\\u0075blic x)=>T", 1260), ("( /*🍐*/ public this)=>T", 1433),
     ("(@d x)", 1110), ("(@d x)=>T", 1110), ("<T>(@d x)", 1005),
     ("(x:) => U", 1110), ("(x: T) =>", 1110), ("(x:T) => x is", 1110), ("(...)=>R", 1003),
     ("<T> /*🍐*/ => U", 1005), ("<T>() /*🍐*/ T", 1005), ("<T,,U>()=>T", 1139),
     ("(th\\u0069s)", 1260), ("(n\\u0075mber)", 1260), ("(x: n\\u0075mber)=>T", 1260)]
  let bareCallables :=
    [("| /*🍐*/ (x:T) => T", 1385), ("| new() => T", 1386), ("& () => T", 1387), ("& /*🍐*/ new<T>(x:T)=>T", 1388),
     ("A | B | <T>(x:T)=>T", 1385), ("A | B | /*π*/ new() => T", 1386),
     ("A & B & <T>(x:T)=>T", 1387), ("A & B & /*🍐*/ abstract new() => T", 1388),
     ("A | B & () => T", 1387), ("A | & () => T", 1387), ("A | n\\u0065w()=>T", 1260), ("A & () =>", 1110),
     ("A | (x: n\\u0075mber)=>T", 1260), ("A & new() =>", 1110), ("A | (x:T) /*🍐*/ T", 1005)]
  let constructors :=
    ["new () => T", "new <>() => T", "new <T extends U>(x:T)=>T", "new <T extends keyof U>(x?:T)=>F<T>",
     "new (public ...x)=>T", "new (@d x:T)=>U",
     "abstract new () => T", "abstract\nnew <T,>(this: T, ...args: U[]) => T", "abstract /*🍐*/ new /*π*/ <T>() => U",
     "new () => new () => T", "new (x: new()=>T) => U", "new () => X | Y", "A | (new () => T)",
     "T extends abstract new () => U extends V ? X : Y ? B : C", "(abstract new () => T)[]",
     "new(x:T)=>x is T", "new()=>asserts this", "new(this:F<T>) => this is U",
     "abstract", "abstract<T>", "abstract.new", "abstr\\u{61}ct", "abstr\\u{61}ct<T>"]
  let badConstructors :=
    [("new", 1005), ("new /*🍐*/ T", 1005), ("abstract new<T> /*🍐*/ => X", 1005),
     ("new (public ...x)", 1005), ("new (public this)=>T", 1433), ("new (p\\u0075blic x)=>T", 1260),
     ("new () /*🍐*/ T", 1005), ("abstract new (x: T) /*🍐*/ ", 1005), ("new (x:T => U", 1005),
     ("new () =>", 1110), ("abstract new () => /*🍐*/ ", 1110), ("new () => x is", 1110),
     ("n\\u0065w () => T", 1260), ("abstr\\u{61}ct new () => T", 1260), ("abstract n\\u0065w () => T", 1260)]
  let predicates :=
    ["this is T", "asserts x", "asserts this", "asserts x is T", "asserts this is T", "asserts is",
     "this is\nT", "asserts x\nis T", "this /*🍐*/ is /*π*/ T", "asserts /*🍐*/ 𐐀 /*π\n*/ is /*🍐*/ T",
     "asserts \\u0061 is T", "asserts n\\u0075mber", "ass\\u0065rts", "asserts.x", "asserts<T>",
     "asserts x | U", "this is T | U", "A | this is B & C", "asserts x is A extends B ? X : Y",
     "T extends asserts this is A ? X : Y", "this is asserts x is T", "[this is T, asserts this is U]"]
  let badPredicates :=
    [("this is", 1110), ("asserts this is", 1110), ("asserts x is", 1110), ("asserts if", 1359),
     ("asserts /*🍐*/ #x", 18016), ("th\\u0069s is T", 1260), ("this i\\u0073 T", 1260),
     ("ass\\u0065rts x is T", 1260), ("asserts th\\u0069s is T", 1260), ("asserts x i\\u0073 T", 1260)]
  let tuples :=
    ["[]", "[ /*🍐*/ ]", "[T]", "[T,]", "[T?, U, ...V[],]", "[ /*🍐*/ T /*π*/ ?, ... /*🍐*/ V[] ]",
     "[T? , ?U, ...V?]", "[?T?]", "[T!?]", "[T | U?]", "[(T | U)?]", "[...T[]?, ...U]",
     "[x?: T, ...rest: U[]]", "[x: T, U, ...V[], y: W]", "[...x?:...T?]", "[x:T?]", "[x?:T?]",
     "[...if:T]", "[n\\u0075mber:T]", "[new:T, true:U, this:V]", "[x:if]", "[x\n?: T]",
     "[𐐀 /*🍐*/ ? /*π*/ : /*🍐*/ T, ... /*π*/ rest: U[],]", "[x: ?T, y:...?U, z:??V]",
     "[x: [y?:T], ...rest: readonly U[]]", "T extends [x: infer U extends string] ? U : never",
     "readonly [T?, ...U[]]", "[-1n, true, ...readonly T[]]", "[A extends B ? X : Y, [K?,...L[]][]]",
     "T extends [infer U extends string] ? U : never", "T extends [infer U extends string ? U : never] ? U : never"]
  let badTuples := [("[,T]", 1110), ("[T,,U]", 1110), ("[...]", 1110), ("[...,...T]", 1110),
                    ("[if:T]", 1110), ("[x:]", 1110), ("[x?:]", 1110), ("[x:...]", 1110),
                    ("[x:T y:U]", 1005), ("[x:T, ...rest:U[]", 1005),
                    ("[?]", 1110), ("[T,U", 1005), ("[T /*🍐*/ U]", 1005), ("[T\nU]", 1005)]
  let inferred :=
    ["infer U", "infer U extends A", "infer U extends A ? X : Y", "infer U extends V?",
     "infer U extends T? ? X : Y", "infer U\nextends V", "infer \\u0055", "infer number",
     "keyof infer U", "(infer U)[]", "infer /*🍐*/ 𐐀 extends /*π*/ keyof U",
     "T extends infer X ? X : never", "T extends infer U extends A ? U : never",
     "T extends infer U extends A | keyof V ? U : never", "T extends infer U\nextends V ? X : Y",
     "T extends (infer U extends A ? X : Y) ? R : S", "T extends infer U extends infer V extends A ? X : Y",
     "infer U extends (A extends B ? X : Y)", "T extends F<infer U extends V ? X : Y> ? R : S"]
  let badInfer := [("infer", 1003), ("infer const", 1359), ("infer #x", 18016), ("infer U extends", 1110),
                   ("inf\\u0065r U", 1260), ("infer U ext\\u0065nds A", 1260), ("infer extends A", 1359)]
  let conditionals :=
    ["A extends B ? X : Y", "A | B extends C & D ? X | Y : X & Y",
     "A extends keyof F<B extends C ? D : E> & (G extends H ? J : K) | L[M extends N ? P : Q] ? R : S",
     "A extends B ? C extends D ? E : F : G extends H ? I : J",
     "(A extends B ? X : Y)[]", "T[A extends B ? X : Y]", "A extends (C extends D ? E : F)[] ? X : Y",
     "A extends B\n? X : Y", "A extends B ?\n X : Y", "A /*🍐*/ extends\n B /*π*/ ? -1n : U",
     "A extends B! ? T? : U!", "A extends B ? ?T : !U", "A extends ? | B ? X : Y",
     "A extends ?T ? X : Y", "A extends B\n? if : Y", "F<A extends B ? T : ?>",
     "A extends B ? X : Y?", "A.extends", "A.ext\\u0065nds", "?A extends B ? T : F"]
  let conditionalErrors :=
    [("A extends", 1110), ("A extends B", 1005), ("A extends B T : U", 1005),
     ("A extends B ? T U", 1005), ("A extends B ? T", 1005), ("A extends B ? T :", 1110),
     ("A extends B ? : U", 1005), ("A extends B\n? : U", 1110), ("A extends B ?? T : U", 1005),
     ("A extends B ? if : U", 1005), ("A ext\\u0065nds B ? T : U", 1260),
     ("F<A\nextends B ? T : U>", 1005), ("F<A /*🍐\n*/ extends B ? T : U>", 1005),
     ("A extends B extends C ? T : U", 1005)]
  let starts := [("#good", 0), ("'\\x61'", 0), ("`x`", 0), ("\\u{61}", 0), ("x\\u{30}", 0),
                 ("#", 1127), ("#1", 1127), ("/*🍐*/ #1", 1127), ("'\\8'", 1488),
                 ("\"\\xZ\"", 1125), ("'x", 1002), ("`x", 1160), ("`\\8", 1160),
                 ("\\u{61", 1199), ("x\\u{30", 1199), ("#!", 1005), ("/*π*/ £", 1005),
                 ("\\u{30", 1005), ("/*", 1005)]
  let groupedStarts := starts.flatMap fun (body, code) =>
    [("T<(" ++ body ++ ")>", code), ("T[((" ++ body ++ "))]", code)]
  let brackets := ["A[", "A[T", "A[ /*🍐*/ ", "A[T /*🍐*/ ", "A[,B]", "A[T,U]", "A[-x]",
                   "A[if]", "A[class]", "A[#x]", "A[(T]", "T[(+1)]", "T<(+1)>",
                   "T[((+1))]", "T<((+1))>", "T[(-x)]", "T<(-x)>", "T<((-x))>",
                   "T[((if))]", "T<((if))>", "T<((class))>", "T<( /*🍐*/ - #)>", "T<(-'x')>"].map (·, 1005)
  let errors := [("n\\u0075mber", 1260), ("\\u{61}ny", 1260), ("+1", 1110),
                 ("T<(-0x )>", 1125), ("T[(-0x )]", 1125),
                 ("T<((-1__0))>", 6189), ("T[((-1__0))]", 6189),
                 ("T<((1__0))>", 6189), ("T[(0x )]", 1125),
                 ("T<((£))>", 1005), ("T[(£)]", 1005),
                 ("A[T|]", 1110),
                 ("F.(", 1003), ("F. ", 1003), ("F.#x", 1003), ("F.\n#y", 1003),
                 ("F.\nx is", 1003), ("F.<<T>", 1003), ("F<...>", 1110), ("F<if>", 1005),
                 ("F<T,,U>", 1110), ("F<T,.xx>", 1005), ("F<T, class>", 1005), ("F<T   ", 1005),
                 ("-0x ", 1125), ("-1__0", 6189), ("T<-0x >", 1125), ("T<-1__0>", 6189),
                 ("T<- /*🍐*/ 0x >", 1125), ("T<-0b2>", 1177), ("T<-0o >", 1178),
                 ("T<-# >", 1005), ("T<- /* >", 1005), ("T<-x>", 1005), ("T<- 'abc>", 1005),
                 ("-#", 1110), ("-/*", 1110), ("-x", 1110)]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("type." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for (before, after, ctx, tests) in
        [("let x:", ";", root,
          (plain ++ dotted ++ refs ++ composites ++ postfixes ++ groups ++ operators ++ queries ++
            suffixes ++ prefixes ++ conditionals ++ inferred).map (·, 0) ++ badInfer ++ errors ++ missing ++ brackets ++
            groupedStarts ++ operands ++ escaped ++ queryErrors ++ suffixErrors ++ prefixErrors ++ conditionalErrors),
         ("let x:", ";", root, tuples.map (·, 0) ++ badTuples),
         ("let x:", ";", root, typeLiterals.map (·, 0) ++ badTypeLiterals),
         ("let x:", ";", root, mappedTypes.map (·, 0) ++ badMappedTypes),
         ("type F =", ";", root, mappedAliases.map (·, 0)),
         ("let x:", ";", root, templateTypes.map (·, 0) ++ badTemplateTypes),
         ("let x:", ";", root, importTypes.map (·, 0) ++ badImports),
         ("type X =", ";", root, [("typeof import('m').ns.f", 0), ("import('m').F<A<B>>", 0)]),
         ("type Key<T extends string> =", ";", root, [("`on${Capitalize<T>}${\"\" | \"Once\"}`", 0)]),
         ("type Parts<S> =", ";", root, [("S extends `${infer H}/${infer R}` ? [H, ...Parts<R>] : [S]", 0)]),
         ("let x:", ";", root, jsdocFunctions.map (·, 0) ++ badJsdocFunctions),
         ("let x:", "", root, [("function(module:\\u{61", 1126)]),
         ("let x:", ";", root, functionTypes.map (·, 0) ++ badFunctions ++ bareCallables),
         ("type F =", ";", root, [("<T>(x:T)=>T", 0), ("() => T", 0), ("(public readonly x:T)=>T", 0)]),
         ("let x:", ";", root, constructors.map (·, 0) ++ badConstructors),
         ("type C =", ";", root, [("abstract new<T>(x:T)=>T", 0), ("new()=>C", 0), ("new (@d x:T)=>U", 0)]),
         ("let x:", ";", root, predicates.map (·, 0) ++ badPredicates),
         ("let x:", "\nis;", root, [("this", 0)]),
         ("let x:", " /*🍐\n*/ is;", root, [("this", 0)]),
         ("let x:", "\nx;", root, [("asserts", 0)]),
         ("let x:", ";", root, inferConstraints.map fun (constraint, code) => ("infer U" ++ constraint, code)),
         ("let x:", "\n!b;", root, [("T", 0)]),
         ("let x:", " /*🍐\n*/ !b;", root, [("T", 0)]),
         ("let x:", "\n[T];", root, [("A", 0)]),
         ("let x:", " /*🍐\n*/ [T];", root, [("A[]", 0)]),
         ("let x:", if ext == "tsx" then "\n<U/>;" else "\n<U>x;", root,
          [("F", 0), ("F.", 0), ("typeof A", 0), ("typeof A.", 0),
           ("import('m')", 0), ("typeof import('m').X", 0)]),
         ("let x:", "=v;", root, [("F<A<B<C>>>", 0), ("*", 0), ("?", 0), ("????*", 0)]),
         ("let x:", " =v;", root, [("??", 0)]),
         ("async function* f(){let x:", "}", root.enter (.functionBody .asyncGenerator), [("?", 0)]),
         ("for(let x:", ";;);", root.enter .disallowIn,
          [("(string)", 0), ("| A & B | C", 0), ("A[][T | U]", 0), ("keyof T & readonly U[]", 0),
           ("typeof A.B<T>[K]", 0), ("T[K]!?", 0), ("?T | !U", 0), ("A extends B ? T : F", 0)]),
         ("async function* f(){let x:", ";}", root.enter (.functionBody .asyncGenerator),
          [("((-1n))", 0), ("Box<await,yield>", 0), ("await | yield & await", 0),
           ("F<|yield, &await>", 0), ("await[yield][]", 0), ("A[await | yield]", 0),
           ("T<((await)),(yield)>", 0), ("T[(yield)][((await))]", 0), ("keyof await[yield][]", 0),
           ("readonly yield | keyof await", 0), ("typeof await.yield<await, yield>", 0),
           ("keyof typeof yield.await[]", 0), ("await![]?", 0), ("yield[await?]!", 0),
           ("?await", 0), ("!yield", 0), ("await extends keyof yield ? yield : await", 0),
           ("[x:await, yield:yield, await?:T]", 0), ("{ await:yield; yield():await }", 0),
           ("new<T> (await: yield) => await", 0), ("(await:yield)=>await", 0),
           ("function(await, yield): await", 0), ("function(this:yield): await is yield", 0),
           ("asserts await is yield", 0), ("asserts yield is await", 0), ("this is await | yield", 0),
           ("infer yield extends await", 0), ("T extends infer await extends yield ? yield : await", 0)])] do
      for (input, code) in tests do
        let name := s!"type{cases.size}.{ext}"
        cases := cases.push (← markedCase name before input after code fun src =>
          Initial.run grammar src (ranks.fuel src) .type ctx)
  return cases

private def jsdocCheckCases : IO (Array Json) := do
  let mut cases := #[]
  let before := "let x:"
  let inputs := ["*", "(?)", "function(number):void", "function(...number):void", "function(module:pkg.T, T)",
                 "?number", "number?", "!number", "number!", "Array.<number>", "F /*🍐*/ .<T>",
                 "[number?]", "F<T>", "function", "number"]
  for ext in ["ts", "tsx"] do
    let mode : Mode := if ext == "tsx" then .tsx else .ts
    for input in inputs do
      let text := before ++ input ++ ";"
      let src := Spec.Lexical.utf8_text text
      let .hit tree stop _ := Initial.run grammar src (ranks.fuel src) .type (.root mode) before.toUTF8.size
        | throw (IO.userError s!"Expected type in {text}")
      unless stop == before.toUTF8.size + input.toUTF8.size do
        throw (IO.userError s!"Incomplete type in {text}")
      let issue : Json := match firstJSDocIssue src mode tree with
        | none => .null
        | some (alt, span) => .arr #[.str alt.val, toJson span.start, toJson span.stop]
      cases := cases.push (Json.mkObj [("name", .str s!"jsdocCheck{cases.size}.{ext}"),
        ("text", .str text), ("tree", ← treeJson src tree), ("issue", issue)])
  return cases

private def typeStarts : IO (Array Json) := do
  let mut cases := #[]
  let words := wordTable.flatMap fun w => [w.text, "(" ++ w.text ++ ")"]
  let heads := ["X", "𐐀", "#x", "#1", "#", "#!", "£", "@x", "\\u{61}", "\\u{61", "\\u{30",
                "x\\u{30", "\\u{30}", "\\u0069f", "\\u0061wait", "\\u{79}ield",
                "0", "0n", ".25", "1__0", "0x", "0b2", "1.0n", "1abc", "1_",
                "'x'", "'\\8'", "\"\\xZ\"", "'x", "`a`", "`a${x}`", "`a", "`\\8",
                "-", "-0", "-1n", "-.25", "- /*🍐*/ 0x", "-\n1__0", "- x", "- /*π*/ #x", "- /*", "-'x'"]
  let inputs := words ++ heads ++ heads.map (fun h => "((" ++ h ++ "))") ++
    ["", "(", ")", "()", "(#x)", "(#1)", "(#!)", "(@x)", "(((+1)))", "[", "]", "{", "}",
     "=>", "<", "<<", ">", "=", "+1", "*", "?", "??", "!", "|", "&", "...", ".", ",", ";",
     ":", "&&", "||", "/*🍐*/ X", "\r\nawait", "/*", "//x"]
  let probe : Body .postfix_type Unit := typeAhead
  for ext in ["ts", "tsx"] do
    let ctx := Initial.Context.root (if ext == "tsx" then .tsx else .ts)
    for input in inputs do
      let text := "let x:T? " ++ input ++ ";"
      let src := Spec.Lexical.utf8_text text
      let start := 8
      let hit ← match Initial.eval src (Initial.run grammar src (ranks.fuel src)) ctx start probe with
        | .hit () stop tr => do
          unless stop == start && tr == {} do throw (IO.userError s!"Lookahead consumed input in {text}")
          pure true
        | .fail .miss => pure false
        | _ => throw (IO.userError s!"Unexpected type lookahead failure in {text}")
      cases := cases.push (Json.mkObj [("name", .str s!"typeStart{cases.size}.{ext}"),
        ("text", .str text), ("start", toJson start), ("hit", toJson hit)])
  return cases

private def expressionTypeCases : IO (Array Json) := do
  let mut cases := #[]
  let tails := ["", ";", "(x)", "\n(x)", "`a`", "\n`a${x}`", "\nx", "\n++x", " /*🍐\n*/ [x]",
                "\n * x", " * x", "/x/g", "/=x/g", " as X", " satisfies X", " in x", " instanceof X",
                " = x", " ? x:y", ", x", "<<x", "<=x", " x", "\u0085x", "[x]", "!x", "++x", "#x",
                " import('x')", " import.meta", " import<T>('x')", "+x", "-x", "\n+x", "\n-x",
                ">x", ">>x", "=x", ">=x", ">>=x", " >=x", "\n>x"]
  let probe : Body .left_hand_side (Option Delimited) := Initial.opt expressionArguments
  let errors := [("f<n\\u0075mber>(x)", 1260), ("f<F<n\\u0075mber>>(x)", 1260),
                 ("f<\\u0074rue>(x)", 1260), ("f<\\u{61}ny>`x`", 1260), ("f< /*🍐*/ (n\\u0075mber), T>", 1260),
                 ("f<,>(x)", 1110), ("f<T,,U>(x)", 1110), ("f<A<B,,C>>(x)", 1110),
                 ("f< /*🍐*/ ,>(x)", 1110), ("f<A<B, /*🍐*/ , C>>(x)", 1110),
                 ("f<T.#x>(x)", 1003), ("f<T. /*🍐*/ #x>(x)", 1003), ("f<T.#x>`x`", 1003),
                 ("f<(T>(x)", 1005), ("f<(T /*🍐*/ >(x)", 1005), ("f<A<(T>>(x)", 1005),
                 ("f<(1,T>(x)", 1005)]
  for ext in ["ts", "tsx"] do
    let root := Initial.Context.root (if ext == "tsx" then .tsx else .ts)
    let activeInputs := groupedTypeInputs ++ typeOperatorInputs ++ typeQueryInputs ++
      inferInputs ++ tupleInputs ++ predicateInputs ++ constructorTypeInputs ++ functionTypeInputs ++
      typeLiteralInputs ++ mappedTypeInputs ++ templateTypeInputs ++ importTypeInputs ++ jsdocFunctionInputs
    let inputs := tails.map ("f<T>" ++ ·) ++ compositeTypeInputs ++ postfixTypeInputs ++ typeSuffixInputs ++
      typePrefixInputs ++ activeInputs ++ conditionalTypeInputs ++ missingCloseFallbacks ++
      ["f<new T>+x", "f<new T>-x", "f<new T>=x", "f<new T>>x", "f<new T", "f<new T<U>(x)",
       "f<new ((x))>(g)", "f<new.target>+x", "f<(1,U)>(x)", "f<(T,U)>+bar", "f<<T> U>+x",
       "f<new F<T>()>(g)", "f<<T> F<U>()>(x)"] ++
      ["f<(x,1,y)=>T>(g)", "f<(x:T T<U>>(g)", "f<(T,U T<U>>(g)"] ++
      ["f<(public x)>(x)", "f<(p\\u0075blic x)>(x)", "f<(public ...x)=>T>(x)", "f<(@d x)>(x)"] ++
      ["f<new (public 1,y)=>T>(x)", "f<new (public if)=>T>(x)"] ++
      ["f<(#p)=>T>(x)", "f<(...class)=>T>(x)", "f<(x,:T)=>T>(x)", "f<(?)=>T>(x)", "f<new (:T)=>T>(x)"] ++
      ["f<(x=1>(x)", "f<(x= /*π*/ >(x)", "f<([x=])=>T>(x)", "f<({x=})=>T>(x)",
       "f<([x=, y])=>T>(x)", "f<({x:y=})=>T>(x)"] ++
      ["f<A & () => T>+x", "f<A | new() => T>+x"] ++
      ["f<asserts if>(x)", "f<this\nis X>(x)", "f<asserts\nx>(x)"] ++
      ["f<[x:T]>+z", "f<[if:T]>(z)"] ++
      ["f<infer U>+x", "f<infer const>(x)", "f<infer U\nextends V ? X : Y>(x)"] ++
      ["f<T.X[Y]>(x)", "f<T.<U>>(x)", "f<typeof X!>(x)", "f<A extends typeof X ? T : U>(x)",
       "f<A extends B ? ?X : U>(x)", "f<A extends B ? typeof X.y : U>(x)", "f<typeof !x>(x)",
       "f<T.>+x", "f<typeof !>+x", "f<A extends B. ? X : Y>+x", "f<T. + y>(x)"] ++
      ["f<A extends B ? F<K : U>+x", "f<A extends B ? T : U(x)", "f<A extends B ? T : F<U>(x)",
       "f<A extends B ? F<K : U(x)", "f<A extends B ? F<K : U>>x"] ++
      ["f<A extends B ? T : U>+x", "f<A\nextends B ? T : U>(x)", "f<??T>(x)", "f<(??T)>(x)"] ++
      ["f<A[T>+x", "f<>()", "f<T,>()", "f<F<T>>(x)", "f<F<T>>x", "f<+1>(x)", "f<n\\u0075mber>+x",
       "f<\\u{61}ny>-x", "f<F<n\\u0075mber>>+x", "f<T.#x>+x", "f<T,,U>+x", "f<T U>(x)",
       "f<if>(x)", "f<T,+U>(x)", "f< foo \n bar > (x)", "f<(T>+x", "f<T, if>(x)", "f<,>+x", "f<A|>+x",
       "f<n\\u0075mber.X>(x)", "f<F.n\\u0075mber>(x)", "f<\\u{61}ny.X>(x)",
       "f /*🍐*/ < /*π*/ T, A.B<(-1n)>,   > (x)", "f\n<T> (x)", "for (f<T> in y);",
       if ext == "tsx" then "f<T>\n<X/>" else "f<T>\n<X>x"]
    for (text, code) in inputs.map (·, 0) ++ errors ++ compositeTypeErrors ++ postfixTypeErrors ++
        typeOperatorErrors ++ typeQueryErrors ++ typeSuffixErrors ++ typePrefixErrors ++
        conditionalTypeErrors ++ missingCloseErrors ++ missingNameErrors ++ inferErrors ++ tupleErrors ++
        predicateErrors ++ constructorTypeErrors ++ bareCallableErrors ++
        modifiedCallableErrors ++ callableParameterErrors ++ parameterNameErrors ++ parameterAnnotationErrors ++
        parameterInitializerErrors ++ callableTailErrors do
      let name := s!"typeList{cases.size}.{ext}"
      let src := Spec.Lexical.utf8_text text
      let loop := text.startsWith "for"
      let ctx := if loop then root.enter .disallowIn else root
      let reply := Initial.eval src (Initial.run grammar src (ranks.fuel src)) ctx (if loop then 6 else 1) probe
      if code != 0 then
        let .fail (.syntaxError p) := reply | throw (IO.userError s!"Expected TS{code} for {text}")
        cases := cases.push (Json.mkObj [("name", .str name), ("text", .str text),
          ("code", toJson code), ("start", toJson p)])
        continue
      let .hit result stop tr := reply | throw (IO.userError text)
      if activeInputs.contains text then
        let active := root.enter (.functionBody .asyncGenerator)
        let .hit other endPos otherTrace :=
            Initial.eval src (Initial.run grammar src (ranks.fuel src)) active 1 probe
          | throw (IO.userError text)
        unless other.isSome == result.isSome && endPos == stop && otherTrace == tr do
          throw (IO.userError s!"Async generator changed type argument decision in {text}")
      let args ← match result with
        | none => pure Json.null
        | some a => do
          let items ← itemsJson a.items fun n _ => treeJson src n
          pure (Json.mkObj [("span", rangeJson a.span), ("items", items)])
      let trace := tr.tokens.map fun t => (t.goal.name, t.row)
      cases := cases.push (Json.mkObj [("name", .str name), ("text", .str text), ("args", args),
        ("stop", toJson stop), ("trace", toJson trace), ("marks", toJson (tr.marks.map markJson))])
  return cases

private def bindingCases : IO (Array Json) := do
  let mut cases := #[]
  let plain := ["x", "[]", "{}", "{a: [b=1,,...r], [k]:x}", "{a, b=1,...c,}",
                "[ /*π*/ , ...r /*a*/ = 1, ]", "[...[x,y]]", "{#x:y,1n:x,if:z}",
                "{[a,b]:[π=/x/g], ...r}", "[{a:b=1},,]", "{...a:b=1}"]
  let errors := [("[x=]", 1109), ("{a=}", 1109), ("[x= /*🍐*/ ]", 1109), ("{a= /*🍐*/ }", 1109),
                 ("{x:}", 1003), ("[...]", 1003)]
  for ext in ["ts", "tsx"] do
    let root := Initial.Context.root (if ext == "tsx" then .tsx else .ts)
    for (before, after, ctx, tests) in
        [("const", "=v;", root, plain.map (·, 0) ++ errors),
         ("for(const", "=v;;);", root.enter .disallowIn,
          [("[a = x in y, {b:c}]", 0), ("{[x in y]: a = b in c}", 0)]),
         ("async function f(){const", "=v;}", root.enter (.functionBody .asyncFunction),
          [("{await, x=await z}", 0), ("[await, y=await /x/g]", 0)])] do
      for (input, code) in tests do
        let name := s!"binding{cases.size}.{ext}"
        cases := cases.push (← markedCase name before input after code fun src =>
          Initial.run grammar src (ranks.fuel src) .binding_name ctx)
  return cases

private def functions : List (Initial.FunctionKind × String × String) :=
  [(.ordinary, "ordinary", "function"), (.generator, "generator", "function*"),
   (.asyncFunction, "asyncFunction", "async function"),
   (.asyncGenerator, "asyncGenerator", "async function*")]

private def parameterContexts : List (String × String × Flags) :=
  let files : List (String × FileKind) := [("ts", .ts), ("tsx", .tsx), ("d.ts", .dts)]
  files.flatMap fun (ext, kind) =>
    functions.flatMap fun (outer, outerName, outerHead) =>
      let body := (Initial.Context.forFile kind false).enter (.functionBody outer)
      functions.flatMap fun (inner, innerName, innerHead) =>
        let params := body.enter (.parameters inner)
        let binding := params.enter .parameterBinding
        let before := outerHead ++ " outer(){" ++ innerHead ++ " inner("
        let sites := [("decorator", "@subject x", (params.enter .parameterModifiers).enter .decorator),
                      ("binding", "@d subject", binding), ("default", "@d x = subject", binding)]
        sites.map fun (label, input, ctx) =>
          (s!"{outerName}_{innerName}_{label}.{ext}", before ++ input ++ "){}}", Flags.ofContext ctx)

private def decoratorCases (list : Bool) : IO (Array Json) := do
  let mut cases := #[]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("decorator." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for (before, after, ctx) in [("", " class C{}", root),
        ("async function* f(){", " class C{}}", root.enter (.functionBody .asyncGenerator)),
        ("async function* f(", " y:T);", (root.enter (.parameters .asyncGenerator)).enter .parameterModifiers),
        ("async function outer(){function f(", " y:T);}",
          ((root.enter (.functionBody .asyncFunction)).enter (.parameters .ordinary)).enter .parameterModifiers)] do
      let stacked := if list then ["@a.b /*🍐*/ @d()", "@d\n@ /*π*/ e.f @g(1)"] else []
      let plain := ["@d", "@d?.[x]", "@(d[x])", "@d<T>()"] ++ stacked
      let binding := if before.endsWith "(" then [("@d", after.replace " y:T" "[x]:T", 0)] else []
      let first := if list then "@d /*🍐*/ " else ""
      let tail := if before.endsWith "(" && ctx.flags.yieldContext then ":T);" else after
      let words := [(first ++ "@await", after, if ctx.flags.awaitContext then 1109 else 0),
                    (first ++ "@yield", tail, if ctx.flags.yieldContext then 1109 else 0)]
      for (input, rest, code) in plain.map (·, after, 0) ++ binding ++ words do
        let name := s!"decorator{cases.size}.{ext}"
        if list then
          cases := cases.push (← delimitedCase name before input rest code fun src pos =>
            match Initial.run grammar src (ranks.fuel src) .decorator_list ctx pos with
            | .hit items stop tr => .hit ⟨items.span, items⟩ stop tr
            | .fail reason => .fail reason)
        else
          cases := cases.push (← markedCase name before input rest code fun src =>
            Initial.run grammar src (ranks.fuel src) .decorator ctx)
  return cases

private def thisParameterCases : IO (Array Json) := do
  let mut cases := #[]
  let plain := ["this", "th\\u0069s", "\\u{74}his: this", "this: F<await,yield>",
                "this /*🍐*/ : /*π*/ F<U>", "this:\nT | U"]
  let errors := [("this:", 1110), ("this: /*🍐*/", 1110), ("th\\u0069s: th\\u0069s", 1260),
                 ("this: F<T", 1005), ("this: typeof", 1003)]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("thisParameter." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for (fn, _, head) in functions do
      let ctx := root.enter (.parameters fn)
      for (input, code) in plain.map (·, 0) ++ errors do
        let name := s!"thisParameter{cases.size}.{ext}"
        cases := cases.push (← markedCase name (head ++ " f(") input ");" code fun src =>
          Initial.run grammar src (ranks.fuel src) .this_parameter ctx)
  return cases

private def parameterCases : IO (Array Json) := do
  let mut cases := #[]
  let plain := ["x", "\\u{78}", "await", "yield", "this: this", "x?", "x?: T", "x: F<await,yield>",
                "x = 0", "x: T = /x/g", "x = await +y", "x = yield +y", "...args:[T,U]", "...x?: T[] = a",
                "... /*🍐*/ 𐐀 /*π*/ ? : T[] = a", "...[x, y]: T[]",
                "[x = 1, , y] = a", "{x: y = 1, z = 2} = a",
                "public readonly x: T", "public ...args: T[]", "@d[x]?:T", "@d?.[x] y:T",
                "@a.b /*🍐*/ @d() readonly x?: T = 1", "@await x", "@d async x = await +y",
                "@d yield = yield +x", "static static: T", "static export @d readonly static",
                "@d export @e readonly x", "export @d readonly static protected x", "publ\\u0069c: T"]
  let errors := [("...this", 1359), ("...#x", 18009), ("... /*🍐*/", 1003), ("...: T", 1003),
                 ("...x:", 1110), ("x: /*π*/", 1110), ("x: th\\u0069s", 1260), ("x: T = /*🍐*/", 1109),
                 ("public this", 1433), ("@d this:", 1110), ("public #p", 18009), ("@d /*🍐*/", 1003),
                 ("publ\\u0069c x:T", 1260)]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("parameter." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for (fn, _, head) in functions do
      let ctx := root.enter (.parameters fn)
      for (input, code) in plain.map (·, 0) ++ errors do
        let name := s!"parameter{cases.size}.{ext}"
        cases := cases.push (← markedCase name (head ++ " f(") input ");" code fun src =>
          Initial.run grammar src (ranks.fuel src) .parameter ctx)
  return cases

private def parameterListCases : IO (Array Json) := do
  let mut cases := #[]
  let plain := ["()", "( /*🍐*/ )", "(x)", "(x,)", "(x,y)", "(this, this)", "(await, yield,)",
                "(this: F<await,yield>, x?: T = /x/g, ...args: [U,V],)", "(this, ...x: U[], y?: V = 1,)",
                "(x, this, ...a, ...b)", "([x = 1,,y] = a, {z: w = 2} = b)", "(x = await +y, z = yield +w)",
                "( /*π*/ 𐐀 /*🍐*/ , \n ... /*π*/ args /*🍐*/ : T[], /*π*/ )",
                "(@d[x]?: T, @d?.[x] y:T, public ...args: U[],)",
                "(@d export @e readonly x, static export @d readonly static, publ\\u0069c:T)",
                "(public readonly x, export @d readonly static protected y)"]
  let errors := [("(,x)", 1138), ("(x,,y)", 1138), ("(x, /*🍐*/ ,)", 1138), ("(if)", 1390),
                 ("(x y)", 1005), ("(this?: T)", 1005), ("(x:T]", 1005), ("(x,\n y /*🍐*/ ", 1005),
                 ("(x:)", 1110), ("(...)", 1003), ("(x, ...#a)", 18009), ("(...this)", 1359),
                 ("(x = /*🍐*/ )", 1109), ("(x, /*🍐*/ public this: T)", 1433), ("(@d this:)", 1110),
                 ("(public #p)", 18009), ("(x, @d)", 1003), ("(x, publ\\u0069c y)", 1260)]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("parameterList." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for (fn, _, head) in functions do
      let ctx := root.enter (.parameters fn)
      for (input, code) in plain.map (·, 0) ++ errors do
        let name := s!"parameterList{cases.size}.{ext}"
        cases := cases.push (← delimitedCase name (head ++ " f") input ";" code fun src =>
          Initial.run grammar src (ranks.fuel src) .parameter_list ctx)
  return cases

private def awaitCases : IO (Array Json) := do
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    for (fn, context, head) in functions do
      let before := head ++ " f(){return"
      let pos := before.toUTF8.size
      for input in ["await x", "await #x", "await 0", "await 0n", "await 's'", "await this",
                    "await null", "await await 1", "await +x", "await -x", "await /x/g",
                    "await\nx", "await/*\n*/x", "await\u0085x", "await/*🍐*/x",
                    "await(x)(y)", "f(await(x),yield(x))"] do
        let text := before ++ " /*🍐*/ " ++ input ++ ";}"
        let src := Spec.Lexical.utf8_text text
        let name := s!"await{cases.size}.{ext}"
        let some kind := FileKind.ofName name | throw (IO.userError s!"Unknown file kind {name}")
        let ctx := (Initial.Context.forFile kind false).enter (.functionBody fn)
        let .hit n stop tr := Initial.run grammar src (ranks.fuel src) .expression ctx pos
          | throw (IO.userError s!"Expected return operand in {text}")
        unless n.span.stop == stop do throw (IO.userError s!"Mismatched end in {text}")
        let trace := tr.tokens.map fun t => (t.goal.name, t.row)
        let marks := tr.marks.filter fun m =>
          m.rule == .await_expression || m.rule == .unary_expression && m.label == "await"
        cases := cases.push (Json.mkObj [("name", .str name), ("text", .str text),
          ("context", .str context), ("tree", ← treeJson src n), ("trace", toJson trace),
          ("marks", toJson (marks.map markJson))])
  return cases

private def yieldCases (direct : Bool) : IO (Array Json) := do
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    for (fn, context, head) in functions do
      let before := head ++ " f(){return"
      let pos := before.toUTF8.size
      let examples := ["yield", "yield x", "yield* x", "yield /x/g", "yield +x", "yield\nx",
                       "yield /*x*/ *\n x", "yield x=y", "yield 0n", "yield/*\n*/x"]
      let extra := if fn == .generator || fn == .asyncGenerator then
          ["yield /=x/g", "yield (a,b)", "yield /*🍐*/ * /*x*/ x", "yield ++x"] else []
      let chains := ["yield x=y,z", "x = yield y", "a?yield x:yield y", "yield yield x",
                     "yield x = yield y", "yield +x", "yield /x/g", "yield\nx", "(yield) ** 2",
                     "yield(x)(y)", "g(yield(x),await(x))"]
      let more := if fn == .generator || fn == .asyncGenerator then
          ["yield* yield x", "yield* x=y,z"] else ["x + yield in y", "yield\nin y"]
      let inputs := if direct then examples ++ extra else chains ++ more
      for input in inputs do
        let text := before ++ " /*🍐*/ " ++ input ++ ";}"
        let src := Spec.Lexical.utf8_text text
        let name := s!"yield{cases.size}.{ext}"
        let some kind := FileKind.ofName name | throw (IO.userError s!"Unknown file kind {name}")
        let ctx := (Initial.Context.forFile kind false).enter (.functionBody fn)
        let run := Initial.run grammar src (ranks.fuel src)
        let parsed : Initial.Reply Node :=
          if direct then run .yield_expression ctx pos else run .expression ctx pos
        let (tree, trace, marks) ← match parsed with
          | .fail .miss =>
            unless direct do throw (IO.userError s!"Missing expression in {text}")
            pure (Json.null, [], [])
          | .fail _ => throw (IO.userError s!"Unexpected yield failure in {text}")
          | .hit n stop tr => do
            unless n.span.stop == stop do throw (IO.userError s!"Mismatched end in {text}")
            let marks := tr.marks.filter fun m =>
              m.rule == .yield_expression || m.rule == .assignment_expression && m.label == "yield"
            pure (← treeJson src n, tr.tokens.map fun t => (t.goal.name, t.row), marks.map markJson)
        cases := cases.push (Json.mkObj [("name", .str name), ("text", .str text),
          ("context", .str context), ("tree", tree), ("trace", toJson trace), ("marks", toJson marks)])
  return cases

private def nameCases : IO (Array Json) := do
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    for (fn, context, head) in functions do
      for site in sites do
        let rule := site.rule.name
        let first := head ++ " f(){" ++ site.before
        let pos := first.toUTF8.size
        for word in site.words do
          let text := first ++ " /*🍐*/ " ++ word ++ site.after ++ "}"
          let src := Spec.Lexical.utf8_text text
          let name := s!"name{cases.size}.{ext}"
          let some kind := FileKind.ofName name | throw (IO.userError s!"Unknown file kind {name}")
          let ctx := (Initial.Context.forFile kind false).enter (.functionBody fn)
          let (tree, tokens) ← match Initial.run grammar src (ranks.fuel src) site.rule ctx pos with
            | .fail .miss => pure (Json.null, [])
            | .fail _ => throw (IO.userError s!"Unexpected failure for {rule} in {text}")
            | .hit value stop tr => do
              unless tr.marks == [⟨site.rule, site.label.val, pos, stop⟩] do
                throw (IO.userError s!"Unexpected marks for {rule} in {text}")
              pure (← treeJson src (site.node value), tr.tokens)
          let trace := tokens.map fun t => (t.goal.name, t.row)
          cases := cases.push (Json.mkObj [("name", .str name), ("text", .str text),
            ("context", .str context), ("rule", .str rule), ("word", .str word), ("pos", toJson pos),
            ("tree", tree), ("trace", toJson trace)])
  return cases

private def pragmaJson (p : Pragma) : Json :=
  let key := match p.name with
    | .reference => "reference"
    | .amdModule => "amd-module"
    | .amdDependency => "amd-dependency"
  toJson (key, rangeJson p.range)

private def pragmaIssueJson : PragmaIssue → Json
  | .invalidReference range => toJson (1084, rangeJson range)
  | .invalidMode range => toJson (1453, rangeJson range)
  | .duplicateModule range => toJson (2458, rangeJson range)

private def referenceJson (src : Source) (ref : FileReference) : IO Json := do
  let mode ← match ref.mode with
    | .absent => pure Json.null
    | .importMode => pure (Json.str "import")
    | .requireMode => pure (Json.str "require")
    | .invalid => throw (IO.userError "Invalid mode in projected file reference")
  return .mkObj [("span", rangeJson ref.value), ("value", .str (← spelling src ref.value)),
    ("mode", mode), ("preserve", toJson ref.preserve)]

private def singleValueJson (p : Pragma) : Json :=
  let value := match p with
    | .reference _ .noDefaultLib => Json.arr #[.str "no_default_lib"]
    | .reference _ .invalid => Json.arr #[.str "invalid"]
    | .reference _ (.types span mode keep) =>
      let label := match mode with
        | .absent => "absent"
        | .importMode => "import"
        | .requireMode => "require"
        | .invalid => "invalid"
      Json.arr #[.str "types", rangeJson span, .str label, toJson keep]
    | .reference _ (.lib span keep) => Json.arr #[.str "lib", rangeJson span, toJson keep]
    | .reference _ (.path span keep) => Json.arr #[.str "path", rangeJson span, toJson keep]
    | .amd _ (.moduleName key) => Json.arr #[.str "module", rangeJson key]
    | .amd _ (.dependency path key) =>
      Json.arr #[.str "dependency", rangeJson path, toJson (key.map rangeJson)]
  Json.arr #[rangeJson p.range, value]

private def pragmaCase (name text : String) : IO Json := do
  let src := Spec.Lexical.utf8_text text
  let ps := filePragmas src
  let fields := pragmaFields ps
  let refs := fun xs => List.mapM (referenceJson src) xs
  let dependencies ← fields.dependencies.mapM fun (path, alias) => do
    return toJson (← spelling src path, ← alias.mapM (spelling src))
  return .mkObj [("name", .str name), ("text", .str text), ("pragmas", toJson (ps.map pragmaJson)),
    ("single", toJson ((singlePragma src).map singleValueJson)),
    ("files", toJson (← refs fields.files)), ("types", toJson (← refs fields.types)),
    ("libs", toJson (← refs fields.libs)), ("moduleName", toJson (← fields.moduleName.mapM (spelling src))),
    ("dependencies", toJson dependencies), ("diagnostics", toJson ((pragmaIssues ps).map pragmaIssueJson))]

private def pragmaCases : IO (Array Json) := do
  let one := "/// <amd-module name='one'/>"
  let two := "/// <amd-module name='two'/>"
  let empty := "/// <amd-module name=\"\"/>"
  let bad := "/// <reference bad='π'/>"
  let path := "/// <reference path='🍐.ts' preserve='true'/>"
  let mode := "/// <reference types='🍐π' resolution-mode='IMPORT'/>"
  let inputs := ["", path, bad, mode, bad ++ "\nlet a = ;", bad ++ "\n/*",
    "/*π*/\n\n " ++ path ++ "\r\nlet a;\n" ++ bad, "#!/usr/bin/env ts\n" ++ path,
    "\uFEFF" ++ mode, "/// <reference/>", "//// <reference />", "// <reference />",
    "/* /// <reference /> */", "/// <reference lib='b'>", "/// <reference path=unquoted/>",
    "/// <unknown path='x'/>", "/// <reference\u200b/>", "/// <reference \u0085path='x'/>",
    "///\t<ReFeReNcE\tpAtH \t= 'π' path='b'/> tail", "/// <reference /> path='x'",
    "/// <reference types=\"\"/>", "/// <reference types='x' lib='y' path='z'/>",
    "/// <reference path='x' lib='y' preserve='true'/>", "/// <reference no-default-lib='true'/>",
    "/// <reference no-default-lib='true' path='x'/>", "/// <reference no-default-lib='false'/>",
    "/// <reference types='x' resolution-mode=\"\"/>", "/// <reference types='x' resolution-mode='require'/>",
    "/// <reference types='x' resolution-mode='import' preserve='True'/>",
    "/// <amd-module path='a'/>", "/// <amd-dependency name='a'/>", "/// <amd-dependency path='a'/>",
    one, "/// <AMD-dependency name='🍐' path='π'/>",
    "/// <amd-dependency path='a' name='b'/>\n/// <AMD-dependency name='🍐' path='c'/>",
    one ++ "\n" ++ empty ++ "\n" ++ two, empty ++ "\n" ++ one, one ++ "\n" ++ two,
    String.intercalate "\n" [one, bad, two, mode, empty, "export {};"],
    String.intercalate "\u2028" [path, one, two, mode, bad, "let a = ;"]]
  let mut cases := #[]
  for ext in ["ts", "tsx", "d.ts"] do
    for text in inputs do
      cases := cases.push (← pragmaCase s!"pragma{cases.size}.{ext}" text)
  return cases

private def sourceTexts : List String :=
  ["", "/* a */", "let x=1; // π\n", "/// <reference path='🍐.ts'/>\nlet x;",
   "/// <amd-module name='π'/>", "type X=import('m').X;", "import.defer;", "import.defer('m');",
   "import.de\\u0066er<T>();", "import.foo;", "new.target;", "x < import.meta;", "x > import.meta;",
   "x < import.defer;", "x++ < import.meta;", "(x++) < import.meta;",
   "x.y<T>() < import.meta;", "x!.f() /*π*/ < import . meta;", "x < T; y > import.meta;",
   "import.defer?.('m');", "import.defer<<T>()=>T>('m');", "import.defer< <T>()=>T>('m');",
   "x<typeof import('m').T>();", "type T = typeof import('m').N;", "import.meta; import('m');",
   "await(x);", "obj.await(x); export {};", "import('m'); await(x);", "await(x);y;export {};",
   "await\nx;y;export {};", "await(x); f<await>(x); export {};", "f<await>(x); export {};",
   "π; /*🍐*/ await(x); y; await(z); w; export {};", "await /import.meta/ + x; await(y);",
   "await /import.m\\u0065ta/ + x; y;", "await /import.meta/ + x; export {};",
   "await /import.foo/ + x; await(y);", "await(x);function f(){ return import.meta.url; }",
   "await(x); class C{ p=await(x); } export {}", "const obj={await:x}; export {};",
   "function f(){await(x);} export {};", "async function f(){await(x);} export {};"]

private def firstDiagnostic : Initial.Failure → IO Json
  | .miss => pure (.mkObj [("error", .str "miss")])
  | .syntaxError p => pure (.mkObj [("error", .str "syntaxError"), ("offset", toJson p)])
  | .lexical d => pure (.mkObj [("error", .str d.kind.name), ("offset", toJson d.offset)])
  | _ => throw (IO.userError "Unexpected first-pass failure")

private def firstJson (src : Source) (kind : FileKind)
    (first : List (FirstElement src kind)) : IO Json := do
  let mut stop := 0
  let mut entries := #[]
  let mut trace := #[]
  for e in first do
    let start := trace.size
    for t in e.item.trace.tokens do
      trace := trace.push (t.goal.name, t.row)
    let diagnostic ← e.diagnostic.mapM firstDiagnostic
    entries := entries.push (Json.mkObj [("span", toJson (e.item.start, e.item.stop)),
      ("tokens", toJson (start, trace.size)), ("diagnostic", toJson diagnostic),
      ("node", ← treeJson src e.item.node)])
    stop := e.item.stop
  let .ok eof := Initial.scan src stop .normal kind.mode | throw (IO.userError "Missing first EOF")
  unless eof.kind == .eof do throw (IO.userError "Incomplete first pass")
  let selection := Json.mkObj [
    ("indicator", indicatorJson src (first.map fun e => e.item.node)),
    ("possible", toJson (first.any FirstElement.possible)),
    ("candidates", toJson (first.map fun e => e.mark.candidate))]
  let result := Json.mkObj [("entries", .arr entries), ("stop", toJson stop),
    ("eof", rangeJson eof.span), ("selection", selection)]
  return .mkObj [("tree", result), ("trace", toJson (trace.push (eof.goal.name, eof.row)))]

private def rawSourceError : FileError → IO Json
  | .inl reason => firstDiagnostic reason
  | .inr p => do
    let (label, span) := match p with
      | .invalidReference s => ("invalidReference", s)
      | .invalidMode s => ("invalidMode", s)
      | .duplicateModule s => ("duplicateModule", s)
    return .mkObj [("error", .str label), ("span", toJson [span.start, span.stop])]

private def firstEdges : IO (Array Json) := do
  let saved := "await /x/; await /y/;"
  let bytes := Spec.Lexical.utf8_text
  let mut cases := #[]
  for (label, ext, src) in [
      ("saved", "ts", bytes saved),
      ("savedScan", "tsx", bytes "await /'/;"),
      ("savedModule", "ts", bytes "x; await /x/; export {};"),
      ("savedScanModule", "tsx", bytes "await /'/; import.meta;"),
      ("functionScope", "ts", bytes "function f(a = await(x)) {} export {};"),
      ("bothFail", "ts", bytes "await /"),
      ("laterSyntax", "ts", bytes (saved ++ " }")),
      ("laterScan", "tsx", bytes (saved ++ " /*")),
      ("ambient", "d.cts", bytes saved),
      ("miss", "cts", bytes "; /*x*/ }"),
      ("scan", "mts", bytes "; /*"),
      ("pragma", "d.ts", bytes "/// <reference />\n"),
      ("mode", "tsx", bytes "/// <reference types='pkg' resolution-mode='bad' />\nx;"),
      ("duplicate", "ts", bytes "/// <amd-module name='a'/>\n/// <amd-module name='b'/>\n"),
      ("beforePragma", "ts", bytes "/// <reference />\n)"),
      ("utf8", "tsx", [125, 32, 255])] do
    let some kind := FileKind.ofName ("edge." ++ ext) | throw (IO.userError ext)
    let answer : Except Initial.Failure (List (FirstElement src kind)) := match validateUtf8 src 0 with
      | some d => .error (.lexical d)
      | none => firstPass src kind 0 (Nat.zero_le _)
    let result ← match answer with
      | .ok entries => firstJson src kind entries
      | .error e => do
        pure (Json.mkObj [("tree", ← firstDiagnostic e), ("trace", .arr #[])])
    let selected ← match readSourceFile src kind with
      | .error e => firstDiagnostic e
      | .ok _ => pure Json.null
    let problem ← match parseFile src kind with
      | .error e => rawSourceError e
      | .ok _ => pure Json.null
    cases := cases.push (Json.mkObj [("label", .str label), ("ext", .str ext),
      ("sourceError", problem),
      ("bytes", toJson src), ("pass", result), ("selectionError", selected)])
  return cases

private def sourceCase (name text : String) (withPass := false) : IO Json := do
  let src := Spec.Lexical.utf8_text text
  let some kind := FileKind.ofName name | throw (IO.userError name)
  let .ok file := parseFile src kind | throw (IO.userError s!"Source file failed in {name} {text}")
  let pass ← if withPass then firstJson src kind file.first else pure Json.null
  let before := if file.first.any (·.diagnostic.isSome) then Json.null else
    toJson (file.first.map fun x => Json.arr #[toJson x.item.start, toJson x.item.stop,
      toJson x.mark.possible, toJson x.mark.active])
  let selected := file.selected.items.map fun e => Json.arr #[toJson e.start, toJson e.stop,
    toJson (e.pass == .reparse)]
  let trace := file.trace.tokens.map fun t => (t.goal.name, t.row)
  return .mkObj [("name", .str name), ("text", .str text), ("tree", ← treeJson src file.tree),
    ("trace", toJson trace), ("marks", toJson (file.trace.marks.map markJson)),
    ("first", before), ("pass", pass), ("reparsed", toJson (needsReparse file.first)), ("selected", toJson selected),
    ("moduleName", toJson (← (pragmaFields (filePragmas src)).moduleName.mapM (spelling src))),
    ("indicator", indicatorJson src file.statements)]

private def sourceCases : IO (Array Json) := do
  let mut cases := #[]
  for ext in ["ts", "tsx", "mts", "cts", "d.ts", "d.mts", "d.cts"] do
    let some kind := FileKind.ofName ("source." ++ ext) | throw (IO.userError ext)
    let retry := if kind.ambient then [] else ["await /x/;export {};", "const x=await /x/;export {};"]
    let jsx := if kind.mode == .tsx then ["<await/>;", "<A await={x}/>;", "<A>{await(x)}</A>; export {};"]
      else []
    let modules := if ext == "ts" || ext == "tsx" then
        ["import A = B.C;", "export import A = B.C;", "import A = require('m');",
         "π; /*🍐*/ import.meta; export const x = 1; import 'later';"]
      else []
    for text in sourceTexts ++ retry ++ jsx ++ modules do
      cases := cases.push (← sourceCase s!"source{cases.size}.{ext}" text true)
  return cases

private def directSelfClosing : IO Json := do
  let text := "<C<T>/>"
  let src := Initial.ascii text
  let .hit n stop tr := Initial.run grammar src (ranks.fuel src) .jsx_self_closing_element
      (.root .tsx) 0 | throw (IO.userError "Expected direct self-closing entry")
  unless stop == src.length do throw (IO.userError "Unconsumed JSX bytes")
  return .mkObj [("file", ← sourceCase "self.tsx" text), ("tree", ← treeJson src n),
    ("trace", toJson (tr.tokens.map fun t => (t.goal.name, t.row))),
    ("marks", toJson (tr.marks.map markJson))]

private def readWitnesses : IO (Array Json) := do
  let mut rows := #[]
  for line in ← (← IO.getStdin).lines do
    let name :: fields := line.splitOn " " | throw (IO.userError "Missing file name")
    let some src := fields.mapM String.toNat? | throw (IO.userError "Expected decimal bytes")
    let text ← spelling src ⟨0, src.length⟩
    rows := rows.push (← sourceCase name text)
  return rows

private def literalCases : IO (Array Json) := do
  let mut literals := #[]
  for ext in ["ts", "tsx", "d.ts"] do
    for (label, text) in literalSources do
      let name := s!"literal{literals.size}.{ext}"
      literals := literals.push (← literalFile name text label)
  return literals

private def terminalCases : IO (Array Json) := do
  let simple : List NodeSite :=
    [⟨.empty_statement, ⟨"semicolon", by decide⟩, id, "", "", [";"]⟩,
     ⟨.semicolon_element, ⟨"semicolon", by decide⟩, id, "class C {", "}", [";"]⟩,
     ⟨.rest_binding, ⟨"dots", by decide⟩, id, "const [", "x] = a;", ["..."]⟩,
     ⟨.rest_parameter, ⟨"dots", by decide⟩, id, "function f(", "x) {}", ["..."]⟩,
     ⟨.definite_assignment, ⟨"bang", by decide⟩, id, "let x", ":T;", ["!"]⟩,
     ⟨.jsdoc_all_type, ⟨"star", by decide⟩, id, "let x:", ";", ["*"]⟩,
     ⟨.jsdoc_all_type, ⟨"star", by decide⟩, id, "let x:", "=v;", ["*"]⟩]
  let operators ← assignmentEntries.mapM fun e => do
    let word ← operatorText e.op
    return (⟨.assignment_operator, e.label, id, "x", " y;", [word]⟩ : NodeSite)
  nodeCases "terminal" (simple ++ operators)

private def namePartSites : List NodeSite :=
  [⟨.module_export_name, ⟨"name", by decide⟩, id, "import {", " as local } from 'm';",
    ["x", "default", "if", "type", "\\u0069f", "𐐀", "#x", "#\\u{61}"]⟩,
   ⟨.module_export_name, ⟨"string", by decide⟩, id, "import {", " as local } from 'm';",
    ["'x-y'", "'\\uD800'", "\"π\\u{1F350}\""]⟩,
   ⟨.namespace_segment, ⟨"dot", by decide⟩, id, "namespace N", " {}",
    [".x", ". /*π*/ if", ".\\u{61}", ".#x", ".#\\u0061", ".\n𐐀"]⟩,
   ⟨.single_parameter, ⟨"identifier", by decide⟩, id, "const f =", " => 1;",
    ["x", "π", "𐐀", "\\u0078", "\\u{78}", "async", "yield"]⟩,
   ⟨.single_parameter, ⟨"identifier", by decide⟩, id, "const f = async", " => 1;", ["x"]⟩,
   ⟨.property_access, ⟨"name", by decide⟩, id, "obj.", ";",
    ["x", "if", "\\u0069f", "𐐀", "\nname", "/*π\n*/ x", "x in y", "\nx\nin y"]⟩,
   ⟨.property_access, ⟨"private", by decide⟩, id, "obj.", ";",
    ["#x", "#\\u{61}", "\n#x", "#x in y", "\n#x\nin y"]⟩]

private def missCases (group : String) (misses : List (Rule × String × String)) : IO (Array Json) := do
  let mut cases := #[]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("miss." ++ ext) | throw (IO.userError ext)
    let ctx := Initial.Context.forFile kind false
    for (rule, before, after) in misses do
      let ctx := if rule == .namespace_export then ctx.enter .exportBody else ctx
      let name := s!"{group}{cases.size}.{ext}"
      let text := before ++ " /*🍐*/ " ++ after
      let src := Spec.Lexical.utf8_text text
      let pos := before.toUTF8.size
      let .fail .miss := Initial.run grammar src (ranks.fuel src) rule ctx pos
        | throw (IO.userError s!"Expected {rule.name} to miss in {text}")
      cases := cases.push (Json.mkObj [("name", .str name), ("text", .str text),
        ("rule", .str rule.name), ("pos", toJson pos)])
  return cases

private def terminalMisses : IO (Array Json) :=
  missCases "terminalMiss" [
    (.empty_statement, "", "x;"), (.semicolon_element, "class C {", "x: T;}"),
    (.rest_binding, "const [", "x] = a;"), (.rest_parameter, "function f(", "x) {}"),
    (.definite_assignment, "let x", "\n!y;"), (.definite_assignment, "let x", "/*π\n*/ !y;"),
    (.jsdoc_all_type, "let x:", "T;"), (.assignment_operator, "x", "== y;")]

private def namePartMisses : IO (Array Json) :=
  missCases "namePartMiss" [
    (.module_export_name, "import {", "} from 'm';"), (.namespace_segment, "namespace N", "{}"),
    (.single_parameter, "const f =", "(x) => 1;"), (.property_access, "obj.", ";"),
    (.property_access, "obj.", "\nx in y;"), (.property_access, "obj.", "/*π\n*/ #x in y;")]

private def typeWordSites : List NodeSite :=
  let primitives := (dottedKeywords ++ [voidType]).map fun leaf =>
    (⟨.keyword_type, leaf.label, id, "let x:", ";", [leaf.label.val]⟩ : NodeSite)
  primitives ++
    [⟨.this_type, ⟨"this", by decide⟩, id, "let x:", ";", ["this", "this is T"]⟩,
     ⟨.async_arrow_head, ⟨"async", by decide⟩, id, "const f =", ";",
      ["async x => x", "async /*π*/ () => 1", "async <T,>(x: T) => x"]⟩]

private def typeProbeSites : List NodeSite :=
  [⟨.this_type, ⟨"this", by decide⟩, id, "let x:", ";", ["this", "th\\u0069s", "\\u{74}his"]⟩,
   ⟨.async_arrow_head, ⟨"async", by decide⟩, id, "const f =", " x => x;",
    ["async", "as\\u0079nc", "\\u{61}sync"]⟩,
   ⟨.keyword_type, ⟨"number", by decide⟩, id, "let x:", ";", ["number", "n\\u0075mber"]⟩,
   ⟨.keyword_type, ⟨"any", by decide⟩, id, "let x:", ";", ["\\u{61}ny"]⟩,
   ⟨.keyword_type, ⟨"void", by decide⟩, id, "let x:", ";", ["v\\u006fid", "vo\\u{69}d"]⟩]

private def typeWordMissSites : List (Rule × String × String) :=
  [(.this_type, "let x:", "T;"), (.keyword_type, "let x:", "T;"),
   (.keyword_type, "let x:", "n\\u0075mber /*π\n*/ .X;"),
   (.keyword_type, "let x:", "\\u{61}ny.X;"), (.async_arrow_head, "const f =", "x => x;"),
   (.async_arrow_head, "const f =", "async\nx => x;"),
   (.async_arrow_head, "const f =", "async /*π\n*/ x => x;")] ++
  dottedKeywords.map fun leaf => (.keyword_type, "let x:", leaf.label.val ++ ".X;")

private def typeWordMisses := missCases "typeWordMiss" typeWordMissSites

private def namespaceWordSites : List NodeSite :=
  let tail := " from 'm';"
  [⟨.namespace_import, ⟨"star", by decide⟩, id, "import", tail,
    ["* as ns", "* /*π*/ as\n𐐀", "*\nas type", "* as \\u0078", "* as \\u{78}"]⟩,
   ⟨.namespace_import, ⟨"star", by decide⟩, id, "import type", tail, ["* as Types"]⟩,
   ⟨.namespace_import, ⟨"star", by decide⟩, id, "import defer", tail, ["* as ns"]⟩,
   ⟨.namespace_import, ⟨"star", by decide⟩, id, "import base,", tail, ["* as ns"]⟩,
   ⟨.namespace_export, ⟨"star", by decide⟩, id, "export", tail,
    ["* as ns", "* as default", "* /*π\n*/ as /*🍐*/ await", "* as \\u0069f",
     "* as #x", "* as #\\u{61}", "* as 'x-y'", "* as \"π\\u{1F350}\""]⟩,
   ⟨.namespace_export, ⟨"star", by decide⟩, id, "export type", tail, ["* as '🍐'"]⟩]

private def namespaceWordMisses : IO (Array Json) :=
  missCases "namespaceWordMiss" [
    (.namespace_import, "import", "{x} from 'm';"),
    (.namespace_import, "import type", "{} from 'm';"),
    (.namespace_export, "export", "{x} from 'm';"),
    (.namespace_export, "export", "* from 'm';"),
    (.namespace_export, "export type", "* /*π\n*/ from 'm';")]

private def signedCases : IO (Array Json) := do
  let mut cases := #[]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("signed." ++ ext) | throw (IO.userError ext)
    let ctx := Initial.Context.forFile kind false
    let sites : List (String × String × List String × (Source → Nat → Initial.Reply Node)) :=
      [("type R = {", " [K in T]: U };",
        ["readonly", "+readonly", "-readonly", "+ /*π*/ readonly", "-\n/*🍐*/ readonly"],
        fun src => Initial.run grammar src (ranks.fuel src) .readonly_modifier ctx),
       ("type O = { [K in T]", ": U };",
        ["?", "+?", "-?", "+ /*🍐*/ ?", "-\r\n?"],
        fun src => Initial.run grammar src (ranks.fuel src) .optional_modifier ctx),
       ("type J = function(", ", U): V;",
        ["module", "module:pkg.T", "module:pkg.T)", "module:pkg-a#Foo`T`🍐", "module:pkg/**/x",
         "module /*π*/ :pkg.T", "module\n* :pkg.T", "module:\\u{61}", "module:x\\u{30}", "module:\\u00zz"],
        fun src => Initial.run grammar src (ranks.fuel src) .jsdoc_namepath_type (ctx.enter .jsdoc))]
    for (before, after, inputs, parse) in sites do
      for input in inputs do
        let name := s!"signed{cases.size}.{ext}"
        cases := cases.push (← markedCase name before input after 0 parse)
  return cases

private def signedMisses : IO (Array Json) :=
  missCases "signedMiss" [
    (.readonly_modifier, "type R = {", "[K in T]: U };"),
    (.optional_modifier, "type O = { [K in T]", ": U };"),
    (.jsdoc_namepath_type, "type J = function(", "moduleName, U): V;")]

private def literalTypeSite (label : Alternative .literal_type) (words : List String) : NodeSite :=
  ⟨.literal_type, label, id, "type L =", ";", words⟩

private def literalTypeSites : List NodeSite :=
  [literalTypeSite ⟨"null", by decide⟩ ["null"],
   literalTypeSite ⟨"true", by decide⟩ ["true"],
   literalTypeSite ⟨"false", by decide⟩ ["false"],
   literalTypeSite ⟨"number", by decide⟩ ["0", ".5", "1_2.3e-4", "0xA_F", "0o17"],
   literalTypeSite ⟨"bigint", by decide⟩ ["0b1_0n", "99_999n"],
   literalTypeSite ⟨"negative_number", by decide⟩ ["-0", "-.5", "- /*π*/ 1_2.3e-4", "-\n0xA_F"],
   literalTypeSite ⟨"negative_bigint", by decide⟩ ["-42n", "- /*🍐\n*/ 0xA_Fn"],
   literalTypeSite ⟨"string", by decide⟩ ["'\\uD800'", "\"π\\u{1F350}\""],
   literalTypeSite ⟨"template", by decide⟩
     ["``", "`🍐\r\nπ`", "`\\uD800`", "`\\u{1F350}`", "`\\8`", "`\\x41\\8\\u0042\\u{43}`"]]

private def probedLiteralTypeSites : List NodeSite :=
  [literalTypeSite ⟨"null", by decide⟩ ["n\\u0075ll"],
   literalTypeSite ⟨"true", by decide⟩ ["\\u{74}rue"],
   literalTypeSite ⟨"false", by decide⟩ ["fa\\u006cse"]]

private def literalTypeMisses : IO (Array Json) :=
  missCases "literalTypeMiss" [
    (.literal_type, "type L =", "T;"), (.literal_type, "type L =", "`a${T}`;"),
    (.literal_type, "const x =", "- /*π*/ false;"), (.literal_type, "const x =", "+1;"),
    (.literal_type, "const x =", "/x/g;")]

private structure JsxPartSite where
  rule : Rule
  node : Value rule → Node
  entry : Initial.JsxEntry
  before : String
  after : String
  samples : List String

private def jsxPartSites : List JsxPartSite :=
  [⟨.jsx_opening_fragment, id, .expression, "const v =", "=</>;", [" /*🍐*/ <>", "< /*π*/ >"]⟩,
   ⟨.jsx_opening_fragment, id, .unary, "const v = !", "x</>;", ["<>", " /*π*/ <>"]⟩,
   ⟨.jsx_opening_fragment, id, .attribute, "const v = <A p=", "x</>/>;", ["<>", " <>"]⟩,
   ⟨.jsx_opening_fragment, id, .child [], "const v = <A>", "x</></A>;", ["<>", " <>"]⟩,
   ⟨.jsx_opening_fragment, id, .expression, "const v =", ";", [" <A/>"]⟩,
   ⟨.jsx_closing_fragment, id, .expression, "const v = <>🍐", ";", ["</>", "</ /*π*/ >"]⟩,
   ⟨.jsx_closing_fragment, id, .unary, "const v = !<>", ";", ["</>"]⟩,
   ⟨.jsx_closing_fragment, id, .attribute, "const v = <A p=<>x", "/>;", ["</>"]⟩,
   ⟨.jsx_closing_fragment, id, .child [], "const v = <A><>x", "</A>;", ["</>"]⟩,
   ⟨.jsx_closing_fragment, id, .expression, "const v = <>", "</>;", ["<B/>", "{x}"]⟩,
   ⟨.jsx_namespaced_name, id, .expression, "const v = <", "/>;",
     ["svg:path", "this:default", "ns-a:π-𐐀", "a /*🍐*/ :\n data-x", "UI", "my-tag"]⟩,
   ⟨.jsx_attribute_name, id, .expression, "const v = <A", "/>;",
     [" this", " class", " __key", " /*🍐*/ data-id", " xml:lang", " this:this",
      " π-𐐀 /*x*/ : id-1", " {...props}"]⟩]

private def jsxPartCases : IO (Array Json) := do
  let mut cases := #[]
  for site in jsxPartSites do
    let scope := match site.entry with
      | .expression => "ordinary"
      | .unary => "jsxUnary"
      | .attribute => "jsxAttribute"
      | .child _ => "jsxChild"
    let pos := site.before.toUTF8.size
    for part in site.samples do
      let text := site.before ++ part ++ site.after
      let src := Spec.Lexical.utf8_text text
      let parse := fun mode => Initial.run grammar src (ranks.fuel src) site.rule
        ((Initial.Context.root mode).enter (.jsx site.entry)) pos
      let .fail .miss := parse .ts | throw (IO.userError s!"JSX rule enabled in TS for {text}")
      let fields ← match parse .tsx with
        | .hit value stop tr => do
          unless stop == pos + part.toUTF8.size do throw (IO.userError s!"Wrong JSX end in {text}")
          let trace := tr.tokens.map fun t => (t.goal.name, t.row)
          pure [("tree", ← treeJson src (site.node value)), ("trace", toJson trace),
            ("marks", toJson (tr.marks.map markJson))]
        | .fail .miss => pure [("tree", Json.null), ("trace", .arr #[]), ("marks", .arr #[])]
        | _ => throw (IO.userError s!"Unexpected JSX failure in {text}")
      cases := cases.push (Json.mkObj ([("name", .str s!"jsxPart{cases.size}.tsx"), ("text", .str text),
        ("rule", .str site.rule.name), ("scope", .str scope), ("pos", toJson pos)] ++ fields))
  return cases

private def modifierFollowCases : IO (Array Json) := do
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("modifier." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for (scope, ctx, before, after, samples) in [
        ("root", root, "", "", [
          "export\ninterface I {}", "export @d class C {}", "export type T = number;",
          "export default abstract class C {}", "export default async function f() {}",
          "export default abstract\nclass C {}", "export default async /*π\n*/ function f() {}",
          "export default x;", "export {x};", "export * from 'm';", "export as namespace X;",
          "export type {x};", "export type * from 'm';"]),
        ("root", root, "export", "", [
          "default\nclass C {}", "default @d class C {}", "default abstract class C {}",
          "default async function f() {}", "default abstract\nclass C {}",
          "default async /*π\n*/ function f() {}", "default x;"]),
        ("root", root, "function f(", ") {}", ["static\n{x}: T", "public ...xs: T[]"]),
        ("permitConst", root.enter .typeParameterModifiers, "type A<", "> = T;", [
          "const T", "out T", "out", "static", "readonly"]),
        ("stopStatic", root.enter .classModifiers, "class C {", " }", [
          "static {}", "static /*π\n*/ {}", "static\nx;", "static() {}",
          "const x;", "const\nx;", "async *f() {}", "async\nf() {}",
          "readonly [x]: T;", "readonly /*π\n*/ x: T;", "r\\u0065adonly() {}",
          "accessor #x;", "private 'x';", "protected 1n;", "public 1;"])] do
      let pos := before.toUTF8.size
      for sample in samples do
        let text := before ++ " /*🍐*/ " ++ sample ++ after
        let src := Spec.Lexical.utf8_text text
        let fields ← match Initial.run grammar src (ranks.fuel src) .modifier ctx pos with
          | .hit n stop tr => do
            unless stop == n.span.stop && tr.tokens.length == 1 do throw (IO.userError text)
            let trace := tr.tokens.map fun t => (t.goal.name, t.row)
            pure [("tree", ← treeJson src n), ("trace", toJson trace),
              ("marks", toJson (tr.marks.map markJson))]
          | .fail .miss => pure [("tree", Json.null), ("trace", .arr #[]), ("marks", .arr #[])]
          | _ => throw (IO.userError s!"Unexpected modifier failure in {text}")
        cases := cases.push (Json.mkObj ([("name", .str s!"modifierFollow{cases.size}.{ext}"),
          ("text", .str text), ("scope", .str scope), ("pos", toJson pos)] ++ fields))
  return cases

private def qualifiedCases : IO (Array Json) := do
  let refs := [("A", ".B;"), ("A", ".B.C;"), ("A.B", ".C<T>;"),
    ("π.𐐀", ". /*π*/ 𐐀;"), ("A", ".class;"), ("number", ".default;"),
    ("A", ".\\u0069f;"), ("A", ".\\u{61};"), ("A", ".\nB.C;"),
    ("A", ". /*π\n*/ __x;"), ("A", ".<T>;"), ("A.B", ". /*π*/ <C.D,>;"),
    ("A", "\n.<T>;"), ("A", "<T>;"), ("A.B", ";")]
  let errors := [("A", ".#x;"), ("A", ". /*π*/ ;"), ("A", ". /*π*/ "),
    ("A", ".\ntype Q = B;"), ("A", ". /*")]
  let privateNames := [("obj", ".#x;"), ("obj", ". /*π*/ #\\u{61};")]
  let mut cases := #[]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("qualified." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for (probe, head, samples) in [(false, "type T = ", refs ++ errors),
        (true, "type T = ", refs), (true, "", privateNames)] do
      let ctx := if probe then root.enter .typeProbe else root
      for (stem, tail) in samples do
        let before := head ++ stem
        let pos := before.toUTF8.size
        let text := before ++ " /*🍐*/ " ++ tail
        let src := Spec.Lexical.utf8_text text
        let fields ← match Initial.run grammar src (ranks.fuel src) .qualified_name ctx pos with
          | .hit n stop tr => do
            unless stop == n.span.stop && tr.tokens.length == 2 do throw (IO.userError text)
            let trace := tr.tokens.map fun t => (t.goal.name, t.row)
            pure [("tree", ← treeJson src n), ("trace", toJson trace),
              ("marks", toJson (tr.marks.map markJson))]
          | .fail .miss => pure [("tree", Json.null), ("trace", .arr #[]), ("marks", .arr #[])]
          | .fail (.syntaxError p) => pure [("start", toJson p), ("error", .str "syntaxError")]
          | .fail (.lexical d) => pure [("start", toJson d.offset), ("error", .str d.kind.name)]
          | _ => throw (IO.userError s!"Unexpected qualified name failure in {text}")
        cases := cases.push (Json.mkObj ([("name", .str s!"qualified{cases.size}.{ext}"),
          ("text", .str text), ("probe", .bool probe), ("pos", toJson pos)] ++ fields))
  return cases

private def jumpCases : IO (Array Json) := do
  let mut cases := #[]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("jump." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    let scope := if kind.ambient then "ambient" else "ordinary"
    let probe := if kind.ambient then "ambientProbe" else "typeProbe"
    for (word, escaped) in [("break", "br\\u0065ak"), ("continue", "c\\u{6f}ntinue"),
        ("debugger", "d\\u0065bugger")] do
      let jump := word != "debugger"
      let labels := if jump then [" /*π*/ 𐐀;", " __x", " \\u{78}\nnext;", " async /*π*/ ;",
        " await;", " yield;", " x\n;"] else []
      let good := [";", " /*π*/ ;", "\r\n;", " // end", " /*π\n*/ next;", "\nnext;", "able;"] ++ labels
      let badStop := if jump then " x next;" else " next;"
      let main := good.map (fun tail => (word ++ tail, 0)) ++
        [(escaped, 1260), (word ++ badStop, 1005), (word ++ " /*", 1010),
         (word ++ " 1;", if jump then 1003 else 1005)]
      let nested := if kind.ambient then [] else functions.map fun (fn, name, head) =>
        let special := if jump then [(word ++ " yield;", if fn.isGenerator then 1003 else 0),
          (word ++ " await;", if fn.isAsync then 1003 else 0)] else []
        (name, root.enter (.functionBody fn), head ++ " f(){", "}",
          [(word ++ ";", 0), (word ++ " /*π*/ ", 0)] ++ special)
      for (context, ctx, before, after, samples) in [
          (scope, root, "", "", main),
          (scope, root, "{", "}", [(word ++ " /*π*/ ", 0)]),
          (probe, root.enter .typeProbe, "", "", [(escaped, 1260), (word ++ badStop, 1005)])] ++ nested do
        let pos := before.toUTF8.size
        for (sample, code) in samples do
          let text := before ++ " /*🍐*/ " ++ sample ++ after
          let src := Spec.Lexical.utf8_text text
          let run := Initial.run grammar src (ranks.fuel src)
          let result : Initial.Reply Node := match word with
            | "break" => run .break_statement ctx pos
            | "continue" => run .continue_statement ctx pos
            | _ => run .debugger_statement ctx pos
          let fields ← match result with
            | .hit n stop tr => do
              unless stop == n.span.stop && (code == 0 || ctx.flags.typeProbe) do throw (IO.userError text)
              let trace := tr.tokens.map fun t => (t.goal.name, t.row)
              pure [("tree", ← treeJson src n), ("trace", toJson trace),
                ("marks", toJson (tr.marks.map markJson))]
            | .fail .miss => pure [("tree", Json.null), ("trace", .arr #[]), ("marks", .arr #[])]
            | .fail (.syntaxError p) => pure [("start", toJson p), ("error", .str "syntaxError")]
            | .fail (.lexical d) => pure [("start", toJson d.offset), ("error", .str d.kind.name)]
            | _ => throw (IO.userError s!"Unexpected jump failure in {text}")
          cases := cases.push (Json.mkObj ([("name", .str s!"jump{cases.size}.{ext}"), ("text", .str text),
            ("context", .str context), ("word", .str word), ("pos", toJson pos), ("code", toJson code)] ++ fields))
  return cases

private def exportNamespaceCases : IO (Array Json) := do
  let hits := ["export as namespace Lib;", "export /*π*/ as\nnamespace 𐐀 /*π*/ ;",
    "export\nas namespace __x // end", "export as namespace async\r\n;",
    "export as namespace \\u{78} /*π\n*/ type T = number;", "export as namespace \\u004e"]
  let misses := ["import * as N from 'm';", "export {};", "export * as N from 'm';"]
  let relaxed := [("expor\\u0074 as namespace A;", 1260), ("export a\\u{73} namespace B;", 1260),
    ("export as namespac\\u0065 C;", 1260), ("export as namespace D /*π*/ next;", 1005)]
  let failures := [("export as /*π*/ Lib;", 1005), ("export as namespace ;", 1003),
    ("export as namespace /*π*/ ", 1003), ("export as namespace class;", 1359),
    ("export as namespace #x;", 18016), ("export as /*", 1010),
    ("export as namespace /*", 1010), ("export as namespace X /*", 1010)]
  let mut cases := #[]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("exportNamespace." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    let samples := (hits ++ misses).map (·, 0) ++ relaxed ++ failures
    for (probe, before, after, inputs) in [(false, "", "", samples), (true, "", "", samples),
        (false, "namespace Ω {", "}", [("export as namespace X /*π*/ ", 0)])] do
      let ctx := if probe then root.enter .typeProbe else root
      let pos := before.toUTF8.size
      for (sample, code) in inputs do
        let text := before ++ " /*🍐*/ " ++ sample ++ after
        let src := Spec.Lexical.utf8_text text
        let fields ← match Initial.run grammar src (ranks.fuel src) .namespace_export_declaration ctx pos with
          | .hit n stop tr => do
            unless stop == n.span.stop && (code == 0 || (probe && relaxed.contains (sample, code))) do
              throw (IO.userError text)
            let trace := tr.tokens.map fun t => (t.goal.name, t.row)
            pure [("tree", ← treeJson src n), ("trace", toJson trace),
              ("marks", toJson (tr.marks.map markJson))]
          | .fail .miss => pure [("tree", Json.null), ("trace", .arr #[]), ("marks", .arr #[])]
          | .fail (.syntaxError p) => pure [("start", toJson p), ("error", .str "syntaxError")]
          | .fail (.lexical d) => pure [("start", toJson d.offset), ("error", .str d.kind.name)]
          | _ => throw (IO.userError s!"Unexpected namespace export failure in {text}")
        cases := cases.push (Json.mkObj ([("name", .str s!"exportNamespace{cases.size}.{ext}"),
          ("text", .str text), ("probe", .bool probe), ("pos", toJson pos), ("code", toJson code)] ++ fields))
  return cases

private def jsxMemberCases : IO (Array Json) := do
  let names := ["A", "this", "default", "my-tag", "ns-a:π-𐐀", "this:path",
    "svg /*π*/ :\n my-tag", "this.C", "this.Form.Input", "UI.Form.Input",
    "my-tag.class", "𐐀 /*🍐*/ . A.\n__x", "A. /*π*/ default", "A.B.C.D.E"]
  let tag : JsxPartSite := ⟨.jsx_tag_name, id, .expression, "const v = <", "/>;", names⟩
  let member : JsxPartSite := ⟨.jsx_member_name, id, .expression, tag.before, tag.after, names⟩
  let closing : JsxPartSite := ⟨.jsx_closing_element, id, .expression, "const v = <A>", "</A>;",
    ["<B/>", "{x}", "🍐"]⟩
  let pairs := names.map fun key =>
    { closing with
      before := tag.before ++ key ++ ">🍐"
      after := "===x;"
      samples := ["</" ++ key ++ " /*π*/ >"] }
  let valid := [tag, member, closing, { tag with samples := [">x</>"], after := ";" }] ++ pairs
  let dots := [(1003, ["A.", "A. /*π*/ #x", "A.B. #x", "A.\n x y"]),
    (17021, ["A.\\u0061", "this.B.\\u{43}"]), (1010, ["A. /*", "A.B /*"])]
  let failures := dots.flatMap fun (code, samples) =>
    [({ tag with samples }, code), ({ member with samples }, code)]
  let errors := failures ++ [
    ({ tag with samples := ["\\u0041", "svg:\\u{62}"] }, 17021),
    ({ closing with samples := ["🍐}"] }, 1381), ({ closing with samples := ["🍐>"] }, 1382),
    ({ closing with after := ";", samples := ["</>", "</A.>"] }, 1003),
    ({ closing with after := ";", samples := ["</A<T>>", "</A /*π*/ x>"] }, 1005),
    ({ closing with after := ";", samples := ["</\\u0041>", "</A.\\u0062>"] }, 17021)]
  let mut cases := #[]
  for (site, code) in valid.map (·, 0) ++ errors do
    let pos := site.before.toUTF8.size
    for part in site.samples do
      let text := site.before ++ part ++ site.after
      let src := Spec.Lexical.utf8_text text
      let parse := fun mode => Initial.run grammar src (ranks.fuel src) site.rule
        (Initial.Context.root mode) pos
      let .fail .miss := parse .ts | throw (IO.userError s!"JSX rule enabled in TS for {text}")
      let fields ← match parse .tsx with
        | .hit value stop tr => do
          unless code == 0 && stop == pos + part.toUTF8.size do throw (IO.userError text)
          let trace := tr.tokens.map fun t => (t.goal.name, t.row)
          pure [("tree", ← treeJson src (site.node value)), ("trace", toJson trace),
            ("marks", toJson (tr.marks.map markJson))]
        | .fail .miss => pure [("tree", Json.null), ("trace", .arr #[]), ("marks", .arr #[])]
        | .fail (.syntaxError p) => pure [("start", toJson p), ("error", .str "syntaxError")]
        | .fail (.lexical d) => pure [("start", toJson d.offset), ("error", .str d.kind.name)]
        | _ => throw (IO.userError s!"Unexpected JSX name failure in {text}")
      cases := cases.push (Json.mkObj ([("name", .str s!"jsxMember{cases.size}.tsx"), ("text", .str text),
        ("rule", .str site.rule.name), ("pos", toJson pos), ("code", toJson code)] ++ fields))
  return cases

private def entityCases : IO (Array Json) := do
  let chain := String.intercalate "." (List.replicate 65 "x")
  let refs := ["A", "__x;", "A.B.C;", "A.B<C.D>;", "A<T>;", "A.<T>;",
    "A\n.<T>;", "A.B /*π*/ . /*🍐*/ <C.D,>;", "π /*🍐*/ .\n 𐐀 . __x<T>;",
    "number.class.default;", "A.\\u0069f.\\u{61};", "\\u{10400}.π;",
    "A. /*π\n*/ B.C;", chain ++ ".<T>;"]
  let queries := ["if;", "class.default;", "this.import.new;", "await.yield;",
    "#x;", "#\\u{61}.name;", "π.𐐀.<X<Y>>;"]
  let misses := ["0;", "'s';", "(A);", "[];", "{ x: A };"]
  let failures := [("A.", 1003), ("A.B. /*π*/ ", 1003), ("A. /*π*/ ;", 1003),
    ("A.B.#x;", 1003), ("A.\ntype Q = B;", 1003), ("A.<<T>(x:T)=>T>;", 1003),
    ("/*", 1010), ("A. /*", 1010), ("A.B.C /*", 1010)]
  let mut cases := #[]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("entity." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for (probe, before, samples) in [
        (false, "type Ω =", (refs ++ misses).map (·, 0) ++ failures),
        (false, "type Ω = typeof", queries.map (·, 0)),
        (true, "type Ω =", [("A.class;", 0), ("A.B /*π*/ .<T>;", 0), ("0;", 0)])] do
      let ctx := if probe then root.enter .typeProbe else root
      let pos := before.toUTF8.size
      for (sample, code) in samples do
        let text := before ++ " /*🍐*/ " ++ sample
        let src := Spec.Lexical.utf8_text text
        let fields ← match Initial.run grammar src (ranks.fuel src) .entity_name ctx pos with
          | .hit n stop tr => do
            unless code == 0 && n.span.stop ≤ stop && stop ≤ src.length do throw (IO.userError text)
            let trace := tr.tokens.map fun t => (t.goal.name, t.row)
            pure [("tree", ← treeJson src n), ("stop", toJson stop), ("trace", toJson trace),
              ("marks", toJson (tr.marks.map markJson))]
          | .fail .miss => pure [("tree", Json.null), ("trace", .arr #[]), ("marks", .arr #[])]
          | .fail (.syntaxError p) => pure [("start", toJson p), ("error", .str "syntaxError")]
          | .fail (.lexical d) => pure [("start", toJson d.offset), ("error", .str d.kind.name)]
          | _ => throw (IO.userError s!"Unexpected entity name failure in {text}")
        cases := cases.push (Json.mkObj ([("name", .str s!"entity{cases.size}.{ext}"),
          ("text", .str text), ("probe", .bool probe), ("pos", toJson pos), ("code", toJson code)] ++ fields))
  return cases

private def specifierCases : IO (Array Json) := do
  let common := [
    ("value", ["x", "type", "as", "from", "ty\\u0070e", "fr\\u006fm", "__π", "#x"]),
    ("alias", ["x as y", "as as type", "default as d", "type as X", "type as as",
      "type \\u0061s X", "type as \\u{61}s", "'type' as X", "'🍐' as 𐐀", "#x as #y"]),
    ("type", ["type T", "type as", "type type", "ty\\u0070e U", "type \\u0061s", "type #x"]),
    ("type_alias", ["type T as U", "type as as Y", "type as as as", "type as \\u0061s T",
      "type /*π*/ as\n as /*🍐*/ 𐐀", "type 'a\\x2Eb' as V", "type default as __x"])]
  let exported := [
    ("value", ["'🍐'", "default", "await"]),
    ("alias", ["'x' as 'y'", "x as default", "type as 'T'"]),
    ("type", ["type 'as'", "type class"]),
    ("type_alias", ["type X as class", "type as as 'k'", "type 'x' as 'π'"])]
  let invalidLocals := ["default", "'🍐'", "x as 'y'", "type as 'T'", "type 'as'",
    "type class", "type X as class", "type as as 'k'", "type 'x' as 'π'"]
  let failures := [("x as", 1003), ("type T as /*π*/", 1003), ("x as 0", 1003),
    ("x \\u0061s y", 1260), ("type T \\u{61}s U", 1260),
    ("x as /*", 1010), ("type as as /*", 1010), ("x as \"broken", 1002)]
  let mut cases := #[]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("specifier." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for importing in [true, false] do
      let ctx := if importing then root else root.enter .exportBody
      let word := if importing then "import" else "export"
      let before := word ++ " {π,"
      let pos := before.toUTF8.size
      let good := common ++ (if importing then [] else exported)
      let bad := failures ++ (if importing then invalidLocals.map (·, 1003) else [])
      let hits := good.flatMap fun (label, values) => values.map (fun v => (label, v, 0))
      for (label, sample, code) in hits ++ [("miss", "", 0)] ++ bad.map (fun (v, c) => ("error", v, c)) do
        let text := before ++ " /*🍐*/ " ++ sample ++ " } from 'm';"
        let src := Spec.Lexical.utf8_text text
        let run := Initial.run grammar src (ranks.fuel src)
        let result : Initial.Reply Node :=
          if importing then run .import_specifier ctx pos else run .export_specifier ctx pos
        let fields ← match result with
          | .hit n stop tr => do
            unless stop == n.span.stop && stop == (before ++ " /*🍐*/ " ++ sample).toUTF8.size do
              throw (IO.userError text)
            let trace := tr.tokens.map fun t => (t.goal.name, t.row)
            pure [("tree", ← treeJson src n), ("trace", toJson trace),
              ("marks", toJson (tr.marks.map markJson))]
          | .fail .miss => pure [("tree", Json.null), ("trace", .arr #[]), ("marks", .arr #[])]
          | .fail (.syntaxError p) => pure [("start", toJson p), ("error", .str "syntaxError")]
          | .fail (.lexical d) => pure [("start", toJson d.offset), ("error", .str d.kind.name)]
          | _ => throw (IO.userError s!"Unexpected specifier failure in {text}")
        cases := cases.push (Json.mkObj ([("name", .str s!"specifier{cases.size}.{ext}"),
          ("text", .str text), ("rule", .str (word ++ "_specifier")), ("label", .str label),
          ("pos", toJson pos), ("code", toJson code)] ++ fields))
  return cases

private def namedListCases : IO (Array Json) := do
  let long := String.intercalate ", " ((List.range 32).map fun i => s!"name{i}")
  let good := ["{}", "{ /*🍐*/\n }", "{x}", "{x,}", "{x, y, z}",
    "{ π /*a*/, // b\n'🍐' as 𐐀 , /*c*/ type U as V /*d*/, /*e*/ }",
    "{type, type as, type as X, type as as, type as as Y, type T, type T as W}",
    "{from, from as f, fr\\u006fm, ty\\u0070e U, #x as #y,}", "{" ++ long ++ "}"]
  let bad := [("{", 1005), ("{x,", 1005), ("{x /*π*/ y}", 1005), ("{x,,y}", 1003),
    ("{x, y as /*🍐*/ }", 1003), ("{x, type T \\u0061s y}", 1260), ("{x, /*", 1010),
    ("{x, from /*", 1010), ("{π, \"broken", 1002)]
  let mut cases := #[]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("list." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for importing in [true, false] do
      let ctx := if importing then root else root.enter .exportBody
      let word := if importing then "import" else "export"
      let rule := "named_" ++ word ++ "s"
      let pos := word.toUTF8.size
      let before := word ++ " /*🍐*/ "
      let extra := if importing then [("{x, default}", 1003), ("{x as 'y'}", 1003)]
        else [("{'🍐', x as default, type 'x' as 'y', await}", 0)]
      for (sample, code) in (good.map (·, 0)) ++ [("* as N", 0)] ++ bad ++ extra do
        let text := before ++ sample ++ " from 'm';"
        let src := Spec.Lexical.utf8_text text
        let read : Nat → Initial.Reply Node := fun depth =>
          let run := Initial.run grammar src depth
          if importing then run .named_imports ctx pos else run .named_exports ctx pos
        let fields ← match read 5 with
          | .hit n stop tr => do
            unless stop == n.span.stop && stop == (before ++ sample).toUTF8.size do
              throw (IO.userError s!"Bad list boundary in {text}")
            let .fail .exhausted := read 4 | throw (IO.userError s!"Bad list depth in {text}")
            let trace := tr.tokens.map fun t => (t.goal.name, t.row)
            pure [("tree", ← treeJson src n), ("trace", toJson trace),
              ("marks", toJson (tr.marks.map markJson))]
          | .fail .miss => pure [("tree", Json.null), ("trace", .arr #[]), ("marks", .arr #[])]
          | .fail (.syntaxError p) => pure [("start", toJson p), ("error", .str "syntaxError")]
          | .fail (.lexical d) => pure [("start", toJson d.offset), ("error", .str d.kind.name)]
          | _ => throw (IO.userError s!"Unexpected list failure in {text}")
        cases := cases.push (Json.mkObj ([("name", .str s!"namedList{cases.size}.{ext}"),
          ("text", .str text), ("rule", .str rule), ("pos", toJson pos), ("code", toJson code)] ++ fields))
  return cases

private def clauseCases : IO (Array Json) := do
  let bindings := ["{}", "{π, type X as Y,}", "* as ns", "* /*π*/ as\n 𐐀"]
  let phases := ["X", "from", "type", "defer", "type from", "defer from", "type type",
    "type, {T}", "defer, * as ns", "X, {Y, type Z}", "X, /*π*/ * as ns",
    "type\nT", "type {X, type Y}", "type * as ns", "t\\u0079pe /*π*/ T",
    "defer X", "defer {x}", "defer * as ns", "d\\u0065fer\n* as N"]
  let failures := [("{π, type T as }", 1003), ("{x,,y}", 1003), ("{x, /*", 1010),
    ("{x \\u0061s y}", 1260), ("* as /*", 1010)]
  let badImports := failures ++ [("*", 1005), ("* as if", 1359), ("{default}", 1003)]
  let suffix := " from 'm';"
  let mut cases := #[]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("clause." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for (rule, before, after, samples) in [
        ("named_bindings", "import X,", suffix, bindings.map (·, 0) ++ badImports),
        ("named_bindings", "import", suffix, [("X", 0)]),
        ("export_clause", "export", suffix, bindings.map (·, 0) ++ failures ++
          [("*", 0), ("* as #p", 0), ("{await, x as default}", 0), ("* as 0", 1003)]),
        ("export_clause", "export type", suffix, [("* as '🍐'", 0), ("{X}", 0), ("*", 0)]),
        ("import_clause", "import", suffix, (bindings ++ phases).map (·, 0) ++ badImports ++
          [("X,B", 1005), ("X, * as if", 1359), ("type {default}", 1003),
           ("defer /*", 1010), ("type /*", 1010), ("defer from /*", 1010)]),
        ("import_clause", "import", " from source();", [("type", 0)]),
        ("import_clause", "import", " = A.B;", [("type", 0), ("defer", 0), ("type from", 0)]),
        ("import_clause", "import", ";", [("'m'", 0), ("defer 'm'", 0)])] do
      let pos := before.toUTF8.size
      for (sample, code) in samples do
        let head := before ++ " /*🍐*/ " ++ sample
        let text := head ++ after
        let src := Spec.Lexical.utf8_text text
        let result : Initial.Reply Node :=
          if rule == "import_clause" then Initial.run grammar src 7 .import_clause root pos
          else if rule == "named_bindings" then Initial.run grammar src 6 .named_bindings root pos
          else Initial.run grammar src 6 .export_clause (root.enter .exportBody) pos
        let fields ← match result with
          | .hit n stop tr => do
            unless stop == n.span.stop && stop == head.toUTF8.size do throw (IO.userError text)
            let trace := tr.tokens.map fun t => (t.goal.name, t.row)
            pure [("tree", ← treeJson src n), ("trace", toJson trace),
              ("marks", toJson (tr.marks.map markJson))]
          | .fail .miss => pure [("tree", Json.null), ("trace", .arr #[]), ("marks", .arr #[])]
          | .fail (.syntaxError p) => pure [("start", toJson p), ("error", .str "syntaxError")]
          | .fail (.lexical d) => pure [("start", toJson d.offset), ("error", .str d.kind.name)]
          | _ => throw (IO.userError s!"Unexpected {rule} result in {text}")
        cases := cases.push (Json.mkObj ([("name", .str s!"clause{cases.size}.{ext}"),
          ("text", .str text), ("rule", .str rule), ("pos", toJson pos), ("code", toJson code)] ++ fields))
  return cases

private def modifierListCases : IO (Array Json) := do
  let allWords := "const in out static readonly async declare public private protected " ++
    "accessor abstract override export default interface extends U = V"
  let params := [("x:T", 0), ("public readonly x:T", 0), ("public ...xs: T[]", 0),
    ("static\n{x}: T", 0), ("public r\\u0065adonly x:T", 1260), ("/*", 1010)]
  let heads := ["export const enum E { A }", "export const /*π\n*/ enum E { A }", "export const x = 1;",
    "export default abstract class C {}", "export default async function f() {}",
    "export default\ninterface I {}", "export @d class C {}", "export type T = number;",
    "export default x;", "export type {x};", "export * from 'm';"]
  let types := [allWords, "out", "static", "out out T", "const const T", "in /*π*/ out T",
    "out export default\ninterface", "static static", "static st\\u0061tic extends T",
    "out static readonly static extends T", "static /*π\n*/ T", "out\nextends U"]
  let members := ["static {}", "static /*π\n*/ {}", "public static {}", "static\nx;",
    "static static() {}", "public static readonly x;", "public static async *f() {}",
    "readonly /*π\n*/ x;", "const x;", "accessor #x;", "private 'x';", "public 1;"]
  let mut cases := #[]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("list." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    let ambient := ext == "d.ts"
    let scope := if ambient then "ambient" else "root"
    let probe := if ambient then "ambientProbe" else "typeProbe"
    let outer := (root.enter (.functionBody .asyncGenerator)).enter (.parameters .generator)
    let ordinary := [
      (scope, root, "", "", heads.map (·, 0)),
      (scope, root, "function f(", ") {}", params),
      (probe, root.enter .typeProbe, "function f(", ") {}", [("public r\\u0065adonly x:T", 1260)])]
    let special := [
      ("permitConst", root.enter .typeParameterModifiers, "type A<", "> = T;",
        types.map (·, 0) ++ [("o\\u0075t T", 1260), ("out st\\u0061tic T", 1260),
          ("out static r\\u0065adonly T", 1260)]),
      ("stopStatic", root.enter .classModifiers, "class C {", " }", members.map (·, 0)),
      ("stopStatic", root.enter .classModifiers, "class C { @d", " }", [("public static x;", 0)]),
      ("asyncGeneratorOuterAwait", outer.enter .parameterModifiers, "async function* f(){function* g(",
        ") {}}", [("public readonly x:T", 0)])]
    for (scope, ctx, before, after, samples) in ordinary ++ (if ambient then [] else special) do
      let pos := before.toUTF8.size
      for (sample, code) in samples do
        let text := before ++ " /*🍐*/ " ++ sample ++ after
        let src := Spec.Lexical.utf8_text text
        let read := fun d => Initial.run grammar src d .modifier_list ctx pos
        let .fail .exhausted := read 1 | throw (IO.userError s!"Bad modifier list depth in {text}")
        let fields ← match read 2 with
          | .hit xs stop tr => do
            unless xs.span == ⟨pos, stop⟩ && !xs.values.isEmpty && !xs.trailingComma do
              throw (IO.userError s!"Bad modifier list in {text}")
            let items ← itemsJson xs fun n _ => treeJson src n
            let trace := tr.tokens.map fun t => (t.goal.name, t.row)
            pure [("tree", items), ("trace", toJson trace), ("marks", toJson (tr.marks.map markJson))]
          | .fail .miss => pure [("tree", Json.null), ("trace", .arr #[]), ("marks", .arr #[])]
          | .fail (.syntaxError p) => pure [("start", toJson p), ("error", .str "syntaxError")]
          | .fail (.lexical d) => pure [("start", toJson d.offset), ("error", .str d.kind.name)]
          | _ => throw (IO.userError s!"Unexpected modifier list failure in {text}")
        cases := cases.push (Json.mkObj ([("name", .str s!"modifierList{cases.size}.{ext}"),
          ("text", .str text), ("scope", .str scope), ("pos", toJson pos), ("code", toJson code)] ++ fields))
  return cases

private def driverYieldCases : IO (Array Json) := do
  let operators ← assignmentOps.mapM operatorText
  let common := ["yield", "yield x", "yield* x", "yield yield", "yield\nx", "yield /*π\n*/ x",
    "yield [x]", "yield +x", "yield /x/g", "yield import('m')", "x", "[,,a,...b,]", "(a,b)",
    "x=>x", "async x=>x", "x=>{class C{}}", "<T,>(x:T)=>x", "<T,>(x)=>x", "async <T,>(x)=>x",
    "f = <const T,>(x)=>x", "((x))", "((x)=>x)",
    "function(){} += x", "async function* f(){} ||= x", "class C{} += x",
    "(x, y,) => x + y", "async (x) => await x", "(x): T => x", "(x)=>{class C{}}", "(x)=>x?.y",
    "obj.π /*🍐*/ = x += y **= z", "x = y + z * q ** t > u && v ? w : q = r",
    "f = x => async y => await y", "f = x => {class C{}}", "f = (x) => x", "f = async <T,>(x:T)=>x",
    "f = (x: T) => x", "f = async (x) => {class C{}}", "f = () => (x) => x"] ++
    operators.map (fun op => "x " ++ op ++ " y")
  let nested := ["yield * yield", "yield /*π*/ *\n yield", "yield yield\nx",
    "yield /*π*/ yield /*🍐*/ yield", "yield* yield yield", "yield yield* yield",
    "yield* yield* yield", "yield* yield x", "yield* [x]", "yield {a:1}",
    "yield yield yield yield", "yield* yield yield* yield", "yield yield yield x",
    String.intercalate " " (List.replicate 33 "yield")]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    for (fn, context, head) in functions.take 2 do
      let ctx := (Initial.Context.forFile kind false).enter (.functionBody fn)
      let before := head ++ " f(){return"
      let pos := before.toUTF8.size
      for input in common ++ (if fn == .generator then nested else []) do
        let text := before ++ " /*🍐*/ " ++ input ++ ";}"
        let src := Spec.Lexical.utf8_text text
        let read := Initial.run (incremental driverRules) src 64
        for direct in [true, false] do
          let rule := if direct then Rule.yield_expression else .assignment_expression
          let parsed : Initial.Reply Node :=
            if direct then read .yield_expression ctx pos else read .assignment_expression ctx pos
          let (tree, trace, marks) ← match parsed with
            | .hit n stop tr => do
              unless n.span.stop == stop do throw (IO.userError s!"Bad yield range in {text}")
              pure (← treeJson src n, tr.tokens.map fun t => (t.goal.name, t.row), tr.marks.map markJson)
            | .fail .miss => pure (Json.null, [], [])
            | .fail .exhausted => pure (Json.mkObj [("error", .str "exhausted")], [], [])
            | _ => throw (IO.userError s!"Unexpected {rule.name} failure in {text}")
          cases := cases.push (Json.mkObj [("name", .str s!"driverYield{cases.size}.{ext}"),
            ("text", .str text), ("context", .str context), ("pos", toJson pos), ("rule", .str rule.name),
            ("tree", tree), ("trace", toJson trace), ("marks", toJson marks)])
  return cases

private def driverChoiceCases : IO (Array Json) := do
  let bindings := ["x", "π", "as", "a\\u{62}", "[]", "[a,,...b]", "{key:name}", "!x;"]
  let statements := [";", "{}", "const x=1;", "type T = number;", "if(x);", "L: ;", "break;",
    "continue;", "return;", "throw x;", "with(x);", "debugger;", "while(x);", "switch(x){}",
    "try{}finally{}", "x;"]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    for (fn, context, head) in functions do
      let ctx := (Initial.Context.forFile kind false).enter (.functionBody fn)
      for binding in [true, false] do
        let rule := if binding then Rule.binding_name else .statement
        for input in (if binding then bindings else statements) ++ ["/*"] do
          let declared := binding && input != "!x;"
          let before := head ++ " f(){" ++ (if declared then "var" else "")
          let pos := before.toUTF8.size
          let ending := if input == "/*" then "" else if declared then " = src;}" else "}"
          let text := before ++ " /*🍐*/ " ++ input ++ ending
          let src := Spec.Lexical.utf8_text text
          let read := Initial.run (incremental driverRules) src 2
          let parsed : Initial.Reply Node :=
            if binding then read .binding_name ctx pos else read .statement ctx pos
          let (tree, trace, marks) ← match parsed with
            | .hit n stop tr => do
              unless n.span.stop == stop do throw (IO.userError s!"Bad {rule.name} range in {text}")
              pure (← treeJson src n, tr.tokens.map fun t => (t.goal.name, t.row), tr.marks.map markJson)
            | .fail .miss => pure (Json.null, [], [])
            | .fail (.pending r) => pure (Json.mkObj [("pending", .str r.name)], [], [])
            | .fail .exhausted => pure (Json.mkObj [("error", .str "exhausted")], [], [])
            | .fail (.lexical d) =>
              pure (Json.mkObj [("error", .str d.kind.name), ("offset", toJson d.offset)], [], [])
            | _ => throw (IO.userError s!"Unexpected {rule.name} failure in {text}")
          cases := cases.push (Json.mkObj [("name", .str s!"driverChoice{cases.size}.{ext}"),
            ("text", .str text), ("context", .str context), ("pos", toJson pos), ("rule", .str rule.name),
            ("tree", tree), ("trace", toJson trace), ("marks", toJson marks)])
  return cases

private def driverElementCases : IO (Array Json) := do
  let common := ["x", "π, y", "a\\u{62}", ",", ", , ...xs", "... /*π*/ xs",
    "[]", "{key:name}", "...[x]", "...{key:name}", "x = y", "...xs = y", "x = yield",
    "x = y=>y", "...xs = async y=>y", "x = (y)", "...xs = (y)", "x = y=>{class C{}}",
    "/*", "... /*", "x /*", "x = /*"]
  let nested := ["x = yield /*π*/, y", "...xs = yield", "x = yield yield",
    "x = yield /*π*/ * yield", "x = yield yield yield", "x = yield* y",
    "x = yield yield yield yield", "x = " ++ String.intercalate " " (List.replicate 32 "yield")]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    for (fn, context, head) in functions do
      let ctx := ((Initial.Context.forFile kind false).enter (.functionBody fn)).enter .allowIn
      let before := head ++ " f(){var ["
      let pos := before.toUTF8.size
      for input in common ++ (if ctx.flags.yieldContext then nested else []) do
        let text := before ++ " /*🍐*/ " ++ input ++ (if input.endsWith "/*" then "" else "] = src;}")
        let src := Spec.Lexical.utf8_text text
        let parsed : Initial.Reply Node :=
          Initial.run (incremental driverRules) src 64 .binding_element ctx pos
        let (tree, trace, marks) ← match parsed with
          | .hit n stop tr => do
            let value ← treeJson src n
            let omitted := n.kind == .omittedExpression
            if omitted then
              unless n.span == ⟨pos, pos⟩ && decide (pos < stop) do throw (IO.userError text)
            else
              unless n.kind == .bindingElement && n.span.stop == stop do throw (IO.userError text)
            let tree := if omitted then Json.arr #[value, toJson stop] else value
            pure (tree, tr.tokens.map fun t => (t.goal.name, t.row), tr.marks.map markJson)
          | .fail .exhausted => pure (Json.mkObj [("error", .str "exhausted")], [], [])
          | .fail (.lexical d) =>
            pure (Json.mkObj [("error", .str d.kind.name), ("offset", toJson d.offset)], [], [])
          | _ => throw (IO.userError s!"Unexpected binding element failure in {text}")
        cases := cases.push (Json.mkObj [("name", .str s!"driverElement{cases.size}.{ext}"),
          ("text", .str text), ("context", .str context), ("pos", toJson pos),
          ("tree", tree), ("trace", toJson trace), ("marks", toJson marks)])
  return cases

private def driverNodeReply (src : Source) (answer : Initial.Reply Node)
    (expected : Option Full.Kind := none) (typeProbe := false) (inAttribute := false) : IO Json := do
  let (tree, trace, marks) ← match answer with
    | .hit n stop tr => do
      if expected.any (· != n.kind) || n.span.stop != stop then
        throw (IO.userError "Invalid driver node span or kind")
      let tree ← treeJsonAt src (fun _ => false) inAttribute typeProbe n
      pure (tree, tr.tokens.map fun t => (t.goal.name, t.row), tr.marks.map markJson)
    | .fail .miss => pure (Json.null, [], [])
    | .fail (.pending r) => pure (Json.mkObj [("pending", .str r.name)], [], [])
    | .fail .exhausted => pure (Json.mkObj [("error", .str "exhausted")], [], [])
    | .fail (.syntaxError p) =>
      pure (Json.mkObj [("error", .str "syntaxError"), ("offset", toJson p)], [], [])
    | .fail (.lexical d) =>
      pure (Json.mkObj [("error", .str d.kind.name), ("offset", toJson d.offset)], [], [])
    | .fail .noProgress => throw (IO.userError "Driver rule made no progress")
  return Json.mkObj [("tree", tree), ("trace", toJson trace), ("marks", toJson marks)]

private def driverTypeOperatorCases : IO (Array Json) := do
  let ordinary := ["number", "keyof number", "unique symbol", "readonly string[]",
    "keyof /*π*/ readonly number[]", "infer T", "keyof infer T", "readonly number![]"].map
      (·, 0, "") ++ [("keyof T", 0, ""), ("keyof number[string]", 0, ""),
        ("k\\u0065yof string", 1260, ""), ("keyof /*", 1010, ""), ("/*", 1010, "")]
  let probes := ["keyof /*π*/ >>=", "readonly |", "unique &", "keyof ,"].map (·, 0, "recover") ++
    [("unique symbol", 0, ""), ("readonly number[]", 0, "")]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    let before := "type F ="
    let pos := before.toUTF8.size
    for (context, ctx, inputs) in [("ordinary", root, ordinary), ("typeProbe", root.enter .typeProbe, probes)] do
      for (input, code, target) in inputs do
        let text := before ++ " /*🍐*/ " ++ input ++ (if input.endsWith "/*" then "" else ";")
        let src := Spec.Lexical.utf8_text text
        let read := fun (g : Initial.Grammar Value) (d : Nat) =>
          driverNodeReply src (Initial.run g src d .type_operator ctx pos) none ctx.flags.typeProbe
        cases := cases.push (Json.mkObj [("name", .str s!"driverTypeOperator{cases.size}.{ext}"),
          ("text", .str text), ("context", .str context), ("pos", toJson pos),
          ("input", .str input), ("code", toJson code), ("target", .str target),
          ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64),
          ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverImportReply (src : Source) (answer : Initial.Reply Node) (probe : Bool)
    (rule : Rule) : IO Json := do
  if rule != .import_type_attributes then
    let expected := match rule with
      | .attribute_entry => Kind.importAttribute
      | .import_attributes => .importAttributes
      | _ => .importType
    return ← driverNodeReply src answer (some expected) probe
  match answer with
  | .fail why => driverNodeReply src (.fail why)
  | .hit value stop tr =>
    unless value.kind == .importAttributes && decide (value.span.stop ≤ stop) do
      throw (IO.userError "Invalid import options range")
    let node ← treeJsonAt src (fun _ => false) false probe value
    let trace := tr.tokens.map fun t => (t.goal.name, t.row)
    return Json.mkObj [("tree", Json.arr #[node, toJson stop]), ("trace", toJson trace),
      ("marks", toJson (tr.marks.map markJson))]

private def driverImportTypeCases : IO (Array Json) := do
  let base := "type F ="
  let arg := base ++ " import('m'"
  let inner := arg ++ ", {"
  let entry := inner ++ " with:{"
  let ordinary : List (Rule × String × String × String × String × Nat) :=
    [(.import_type, base, "import('m')", ";", "", 0),
     (.import_type, base, "import('m')<>", ";", "", 0),
     (.import_type, base, "typeof\nimport('m').ns.F<number,>", ";", "", 0),
     (.import_type, base, "import('m').F<import('n').X>", ";", "", 0),
     (.import_type, base, "typeof import('m',{with:{type:'json'}}).F", ";", "", 0),
     (.import_type, base, "import('m', {assert:{'resolution-mode':'import',},})", ";", "", 0),
     (.import_type, base, "typeof value", ";", "miss", 0),
     (.import_type, base, "import()", ";", "", 1110),
     (.import_type, base, "type\\u006ff import('m')", ";", "", 1260),
     (.import_type, base, "import('m', {with:{type: /*π*/ }})", ";", "", 1109),
     (.import_type, base, "import('m', {with:{ /*🍐*/ 0:'json'}})", ";", "", 1478),
     (.import_type_body, base, "import('m').ns.X. /*π*/ <number>", ";", "", 0),
     (.import_type_body, base, "import('m', {with:{\nclass:true, #x:42}})", ";", "", 0),
     (.import_type_body, base, "number", ";", "earlyMiss", 0),
     (.import_type_body, base, "imp\\u006frt('m')", ";", "early", 1260),
     (.import_type_body, base, "import('m'", ";", "", 1005),
     (.import_type_body, base, "import /*", "", "early", 1010),
     (.import_type_attributes, arg, ", {with:{type:'json',},}", ");", "", 0),
     (.import_type_attributes, arg, ", {assert:{}}", ");", "", 0),
     (.import_type_attributes, arg, "", ");", "earlyMiss", 0),
     (.import_type_attributes, arg, ", {other:{}}", ");", "early", 1005),
     (.import_attributes, inner, "with:{class:true, #x:42}", "});", "", 0),
     (.import_attributes, inner, "assert:{\n}", "});", "", 0),
     (.import_attributes, inner, "with {}", "});", "early", 1005),
     (.import_attributes, inner, "w\\u0069th:{}", "});", "early", 1260),
     (.attribute_entry, entry, "type:x = y", "}});", "", 0),
     (.attribute_entry, entry, "'resolution-mode':'import'", "}});", "", 0),
     (.attribute_entry, entry, "", "}});", "miss", 0),
     (.attribute_entry, entry, "type 'json'", "}});", "", 1005),
     (.attribute_entry, entry, "type: /*π*/", "}});", "", 1109),
     (.attribute_entry, entry, "x:b=>{}", "}});", "block", 0)]
  let probes : List (Rule × String × String × String × String × Nat) :=
    [(.import_type, base, "typeof import('m').f<number>", ";", "", 0),
     (.import_type_body, base, "import('m')", ";", "", 0),
     (.import_type_attributes, arg, ", {with:{", "", "missing", 0),
     (.import_attributes, inner, "with:{\n}", "});", "", 0),
     (.attribute_entry, entry, "π:1", "}});", "", 0)]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for (context, ctx, inputs) in [("ordinary", root, ordinary), ("typeProbe", root.enter .typeProbe, probes)] do
      for (rule, before, input, after, target, code) in inputs do
        let text := before ++ " /*🍐*/ " ++ input ++ after
        let pos := before.toUTF8.size
        let src := Spec.Lexical.utf8_text text
        let read := fun (g : Initial.Grammar Value) (d : Nat) =>
          let reply := match rule with
            | .import_type => Initial.run g src d .import_type ctx pos
            | .import_type_body => Initial.run g src d .import_type_body ctx pos
            | .import_type_attributes => Initial.run g src d .import_type_attributes ctx pos
            | .import_attributes => Initial.run g src d .import_attributes ctx pos
            | _ => Initial.run g src d .attribute_entry ctx pos
          driverImportReply src reply ctx.flags.typeProbe rule
        cases := cases.push (Json.mkObj [("name", .str s!"driverImportType{cases.size}.{ext}"),
          ("text", .str text), ("context", .str context), ("pos", toJson pos),
          ("rule", .str rule.name), ("code", toJson code), ("target", .str target),
          ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64),
          ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverTypePredicateCases : IO (Array Json) := do
  let simple := ["x is number", "π /*x*/ is string", "this is boolean", "asserts is false",
      "x is number | string", "x is typeof f"].map (·, "") ++ [("x is T", ""), ("this", "miss"),
      ("x /*\n*/ is number", "miss"), ("x is /*", "lex"), ("x /*", "lex"),
      ("this \\u0069s string", "escape")]
  let assertion := ["asserts this", "asserts x", "asserts /*π*/ x is void",
      "asserts this is number", "asserts π\nis false"].map (·, "") ++
    [("asserts x is T", ""), ("asserts\nx", "look"), ("asserts /*", "look"),
      ("/*", "look"), ("asserts x /*", "lex"), ("asserts #x", "reject"), ("asserts if", "reserved"),
      ("ass\\u0065rts x", "escape")]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    let before := "type F = (x) =>"
    let pos := before.toUTF8.size
    for (rule, ordinary, probes) in [
        (Rule.type_predicate, simple, [("x is", "hole"), ("this is string", "")]),
        (.asserts_predicate, assertion, [("asserts #x", "private"), ("asserts this is", "hole")])] do
      for (context, ctx, inputs) in [("ordinary", root, ordinary), ("typeProbe", root.enter .typeProbe, probes)] do
        for (input, target) in inputs do
          let after := if input.endsWith "/*" then "" else if target == "hole" then " /*π*/ >>=" else ";"
          let text := before ++ " /*🍐*/ " ++ input ++ after
          let src := Spec.Lexical.utf8_text text
          let read := fun (g : Initial.Grammar Value) (d : Nat) =>
            let reply := if rule == .type_predicate then Initial.run g src d .type_predicate ctx pos
              else Initial.run g src d .asserts_predicate ctx pos
            driverNodeReply src reply (some .typePredicate) ctx.flags.typeProbe
          cases := cases.push (Json.mkObj [("name", .str s!"driverTypePredicate{cases.size}.{ext}"),
            ("text", .str text), ("context", .str context), ("pos", toJson pos), ("rule", .str rule.name),
            ("input", .str input), ("target", .str target), ("full", ← read grammar (ranks.fuel src)),
            ("driver", ← read (incremental driverRules) 64), ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverSignatureCases : IO (Array Json) := do
  let groups : List (Rule × String × List String) := [
    (.this_parameter, "function f(", ["this);", "th\\u0069s);", "\\u{74}his /*a*/ );", "this : T);",
      "this: );", "this /*", "this: /*", "x);", "/*"]),
    (.annotation, "function f(x", [");", ": T);", ": F<π>);", ": );", ": ,", ": ]", ": :",
      ": =", ": =>", ": /*π*/ >>=", ": }", ": /*", "/*"]),
    (.return_annotation, "const f = (x)", [": T => x;", ": x is T => x;", "=> x;", ": /*", "/*"]),
    (.signature_return, "function f()", [";", ": T;", ": this is T;", ": x is T;", ": /*", "/*"]),
    (.signature_return, "type F = (x: T)", ["=> T;", "=> x is T;", "=> /*"]),
    (.type_or_predicate, "function f():", ["T;", "this is T;", "x is T;", "asserts x is T;",
      "asserts is T;", "x /*\n*/ is;", "yield is T;", "await is T;", "x /*", "/*"])]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for (rule, prefixText, inputs) in groups do
      let extra := if rule == .annotation || rule == .this_parameter then [("typeProbe", root.enter .typeProbe)]
        else if rule == .type_or_predicate then [("asyncGenerator", root.enter (.functionBody .asyncGenerator))]
        else []
      for (context, ctx) in ("ordinary", root) :: extra do
        let nested := context == "asyncGenerator"
        let before := (if nested then "async function* g(){ " else "") ++ prefixText
        let pos := before.toUTF8.size
        for input in inputs do
          let text := before ++ " /*🍐*/ " ++ input ++ (if nested && !input.endsWith "/*" then " }" else "")
          let src := Spec.Lexical.utf8_text text
          let read := fun (g : Initial.Grammar Value) (d : Nat) =>
            let run := Initial.run g src d
            let reply : Initial.Reply Node := match rule with
              | .this_parameter => run .this_parameter ctx pos
              | .annotation => run .annotation ctx pos
              | .return_annotation => run .return_annotation ctx pos
              | .signature_return => run .signature_return ctx pos
              | _ => run .type_or_predicate ctx pos
            driverNodeReply src reply (typeProbe := ctx.flags.typeProbe)
          cases := cases.push (Json.mkObj [("name", .str s!"driverSignature{cases.size}.{ext}"),
            ("text", .str text), ("context", .str context), ("pos", toJson pos), ("rule", .str rule.name),
            ("input", .str input), ("full", ← read grammar (ranks.fuel src)),
            ("driver", ← read (incremental driverRules) 64), ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverParameterCases : IO (Array Json) := do
  let valid := ["", "this", "th\\u0069s", "x", "𐐀 /*π*/ ?", "x? = 1", "...args", "...[x, y]",
    "[x = 1, , y] = a", "{x: y, z}", "public ...args", "@d[x]?", "@a.b /*🍐*/ @d() readonly x",
    "static static", "static export @d readonly static", "export @d readonly static protected x",
    "x = (x) => x"]
  let errors := [("...this", 1359), ("...#x", 18009), ("... /*🍐*/", 1003), ("public this", 1433),
    ("public #p", 18009), ("@d /*🍐*/", 1003), ("publ\\u0069c x", 1260), ("x = /*🍐*/", 1109),
    ("/*", 1010), ("... /*", 1010), ("x = /*", 1010)]
  let annotated := [("this: T", 0), ("public this: T", 1433), ("@d this:", 1110),
    ("public x?: T = 1", 0), ("@a @d?.[x] y", 0), ("public x = f<T>()", 0),
    ("x = x => {class C{}}", 0)]
  let probe := ["...", "...#p", "... /*π*/ ? : =", "public this"]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for (fn, context, head) in functions do
      for outer in [false, true] do
        let parent := if outer then root.enter (.functionBody .asyncFunction) else root
        let params := parent.enter (.parameters fn)
        let before := (if outer then "async function outer(){" else "") ++ head ++ " f("
        let pos := before.toUTF8.size
        let common := [("@d public x = await +y", 0), ("@d x = yield +y", 0),
          ("@await x", if outer then 1109 else 0)]
        let base := !outer && context == "ordinary"
        let all := if base then common ++ valid.map (·, 0) ++ errors ++ annotated else common
        let more := if base then [("typeProbe", params.enter .typeProbe, probe.map (·, 0))] else []
        let scope := context ++ (if outer then "OuterAwait" else "")
        for (label, ctx, inputs) in (scope, params, all) :: more do
          for (input, code) in inputs do
            let after := if input.endsWith "/*" then "" else if outer then ");}" else ");"
            let text := before ++ " /*🍐*/ " ++ input ++ after
            let src := Spec.Lexical.utf8_text text
            let read := fun (g : Initial.Grammar Value) (d : Nat) =>
              driverNodeReply src (Initial.run g src d .parameter ctx pos) (some .parameter) ctx.flags.typeProbe
            cases := cases.push (Json.mkObj [("name", .str s!"driverParameter{cases.size}.{ext}"),
              ("text", .str text), ("context", .str label), ("pos", toJson pos), ("input", .str input),
              ("code", toJson code), ("full", ← read grammar (ranks.fuel src)),
              ("driver", ← read (incremental driverRules) 64), ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverKeyCases : IO (Array Json) := do
  let keys := ["", "π", "default", "\\u0069f", "#x", "#𐐀", "0x1_F", "0b1_1n",
    "'\\u{1F350}'", "[k]", "[ /*π*/ a + b ]", "[(k)]", "/*", "[ /*"]
  let before := "class Δ {"
  let pos := before.toUTF8.size
  let mut cases := #[]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let ctx := (Initial.Context.forFile kind false).enter (.classBody false)
    for key in keys do
      let text := before ++ " /*🍐*/ " ++ key ++ (if key.endsWith "/*" then "" else ";}")
      let src := Spec.Lexical.utf8_text text
      let read := Initial.run (incremental driverRules) src
      let property := read 64 .property_name ctx pos
      let computed := read 64 .computed_name ctx pos
      let full := Initial.run grammar src (ranks.fuel src) .property_name ctx pos
      cases := cases.push (Json.mkObj [("name", .str s!"driverKey{cases.size}.{ext}"),
        ("text", .str text), ("pos", toJson pos), ("full", ← driverNodeReply src full),
        ("property", ← driverNodeReply src property), ("computed", ← driverNodeReply src computed)])
  return cases

private def driverArrayCases : IO (Array Json) := do
  let deep := String.join (List.replicate 22 "[") ++ "x" ++ String.join (List.replicate 22 "]")
  let common := ["x", "{}", "[]", "[ /*π*/ ]", "[,]", "[,,]", "[π,]", "[x,,...xs]",
    "[a\\u{62}, /*🍐*/ , \n c /*π*/ ]", "[... /*π*/ xs]", "[, [x,], , ...ys]",
    "[...[x,y]]", "[[[]]]", "[{key:name}]", "[[{}]]", "[, x=y]", "[...xs=y]", "[[x=y]]",
    "[x=y=z]", "[x=a=>a]", "[, x=(y)]", deep]
  let nested := ["[x=yield]", "[x=yield yield,]", "[, x=yield* y]", "[[x=yield]]",
    "[[x=yield yield]]", "[x=yield yield yield]"]
  let errors := [("[x...xs]", 1005), ("[...]", 1003), ("[x=]", 1109),
    ("/*", 1010), ("[x, /*", 1010), ("[, ... /*", 1010), ("[x /*", 1010)]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    for (fn, context, head) in functions do
      let ctx := (Initial.Context.forFile kind false).enter (.functionBody fn)
      let before := head ++ " f(){var"
      let pos := before.toUTF8.size
      let valid := common ++ (if ctx.flags.yieldContext then nested else [])
      for (input, code) in valid.map (·, 0) ++ errors do
        let text := before ++ " /*🍐*/ " ++ input ++ (if code == 1010 then "" else " = src;}")
        let src := Spec.Lexical.utf8_text text
        let run := fun (g : Initial.Grammar Value) (depth : Nat) =>
          driverNodeReply src (Initial.run g src depth .array_binding_pattern ctx pos) (some .arrayBindingPattern)
        cases := cases.push (Json.mkObj [("name", .str s!"driverArray{cases.size}.{ext}"),
          ("text", .str text), ("context", .str context), ("pos", toJson pos), ("code", toJson code),
          ("full", ← run grammar (ranks.fuel src)), ("driver", ← run (incremental driverRules) 64)])
  return cases

private def driverObjectCases : IO (Array Json) := do
  let deep := String.join (List.replicate 22 "{a:") ++ "x" ++ String.join (List.replicate 22 "}")
  let common := ["x", "[]", "{}", "{ /*🍐*/ }", "{x}", "{a\\u{62}, π,}", "{x = y}",
    "{key: value}", "{x: [a,,...b]}", "{nested:{a}}", "{if: x, 'π':y}", "{[k]: x}",
    "{...xs}", "{a, /*π*/ ...rest}", "{ /*π*/ x /*🍐*/ : /*x*/ 𐐀}", "{key: x = y}",
    "{... /*π*/ obj: rest}", "{async}", "{'\\u{1F350}': p}", "{0x1_F: a}", "{12n: b}",
    "{a: {b: {c}}}", "{x:[x=y]}", "{x: {y: [z]}}", "{x, [k]: z}", "{...x = y}",
    "{x = y = z}", "{key: x = async a=>a}", "{[(k)]: v}", "{x = (y)}", deep]
  let nested := ["{x = yield}", "{x: v = yield yield}", "{a: x = yield* yield}",
    "{...x = yield}", "{x = yield yield yield}", "{x: y = yield* z}",
    "{[yield]: x}", "{[yield, /*🍐*/ yield]: x}", "{[yield yield]: x}", "{[yield]: x = yield}",
    "{[" ++ String.intercalate " " (List.replicate 32 "yield") ++ "]: x}"]
  let errors := [("/*", 1010), ("{ /*", 1010), ("{x:}", 1003), ("{x=}", 1109),
    ("{x /*", 1010), ("{... /*", 1010), ("{x: /*", 1010), ("{x= /*", 1010),
    ("{x: v=}", 1109), ("{if:}", 1003)]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    for (fn, context, head) in functions do
      let ctx := (Initial.Context.forFile kind false).enter (.functionBody fn)
      let before := head ++ " f(){var"
      let pos := before.toUTF8.size
      let opening := before ++ " /*🍐*/ "
      let valid := common ++ (if ctx.flags.yieldContext then nested else [])
      for (input, code) in valid.map (·, 0) ++ errors do
        let text := opening ++ input ++ (if code == 1010 then "" else " = src;}")
        let src := Spec.Lexical.utf8_text text
        let run := fun (g : Initial.Grammar Value) (depth : Nat) =>
          driverNodeReply src (Initial.run g src depth .object_binding_pattern ctx pos) (some .objectBindingPattern)
        let property ← if input.startsWith "{" then do
          let p := opening.toUTF8.size + 1
          let read := fun (g : Initial.Grammar Value) (depth : Nat) =>
            driverNodeReply src (Initial.run g src depth .binding_property (ctx.enter .allowIn) p)
              (some .bindingElement)
          pure (Json.mkObj [("pos", toJson p), ("full", ← read grammar (ranks.fuel src)),
            ("driver", ← read (incremental driverRules) 64)])
        else pure Json.null
        cases := cases.push (Json.mkObj [("name", .str s!"driverObject{cases.size}.{ext}"),
          ("text", .str text), ("context", .str context), ("pos", toJson pos), ("code", toJson code),
          ("full", ← run grammar (ranks.fuel src)), ("driver", ← run (incremental driverRules) 64),
          ("property", property)])
  return cases

private def driverCursorNode (src : Source) (answer : Initial.Reply Node) : IO Json := do
  match answer with
  | .fail why => driverNodeReply src (.fail why)
  | .hit n stop tr =>
    if n.span.stop > stop then throw (IO.userError "Expression span exceeded its cursor")
    let value ← treeJsonAt src (fun _ => false) false true n
    let tree := if n.span.stop == stop then value else Json.arr #[value, toJson stop]
    let trace := tr.tokens.map fun t => (t.goal.name, t.row)
    return Json.mkObj [("tree", tree), ("trace", toJson trace),
      ("marks", toJson (tr.marks.map markJson))]

private def driverContainerCursorCases : IO (Array Json) := do
  let samples := [
    (Rule.spread_element, "[", "...x as .y", "]"),
    (.array_element, "[", "x as .y", "]"),
    (.argument, "f(", "...x as .y", ")"),
    (.property, "({", "...x as .y", "})"),
    (.binding_element, "let [", "a = x as .y", "] = o"),
    (.binding_property, "let {", "a = x as .y", "} = o"),
    (.binding_property, "let {", "k: a = x as .y", "} = o"),
    (.parameter, "function f(", "a = x as .y", ") {}"),
    (.jsdoc_function_type, "type T = ", "function(): .y", ""),
    (.jsdoc_function_type, "type T = ", "function( /*π*/ ): .b", ""),
    (.type_reference, "type T = ", "F<function(): .y, number>", ""),
    (.attribute_entry, "type T = import('m', { with: {", "k: x as .y", "} })"),
    (.array_literal, "", "[x as .y,, ...z as .b]", ""),
    (.array_binding_pattern, "let ", "[a = x as .y,, b = z as .b]", " = o"),
    (.object_binding_pattern, "let ", "{a = x as .y, k: b = z as .b}", " = o")]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let ctx := (Initial.Context.forFile kind false).enter .typeProbe
    for (r, before, input, after) in samples do
      let text := before ++ input ++ after ++ ";"
      let pos := before.toUTF8.size
      let src := Spec.Lexical.utf8_text text
      let read := fun (g : Initial.Grammar Value) (d : Nat) =>
        let call := Initial.run g src d
        driverCursorNode src (match r with
          | .spread_element => call .spread_element ctx pos
          | .array_element => call .array_element ctx pos
          | .argument => call .argument ctx pos
          | .property => call .property ctx pos
          | .binding_element => call .binding_element ctx pos
          | .binding_property => call .binding_property ctx pos
          | .parameter => call .parameter ctx pos
          | .jsdoc_function_type => call .jsdoc_function_type ctx pos
          | .type_reference => call .type_reference ctx pos
          | .attribute_entry => call .attribute_entry ctx pos
          | .array_literal => call .array_literal ctx pos
          | .array_binding_pattern => call .array_binding_pattern ctx pos
          | _ => call .object_binding_pattern ctx pos)
      cases := cases.push (Json.mkObj [("name", .str s!"driverContainer{cases.size}.{ext}"),
        ("text", .str text), ("pos", toJson pos), ("stop", toJson (pos + input.toUTF8.size)),
        ("rule", .str r.name), ("full", ← read grammar (ranks.fuel src)),
        ("driver", ← read (incremental driverRules) 64)])
  return cases

private def driverExpressionCursorCases : IO (Array Json) := do
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let ctx := (Initial.Context.forFile kind false).enter .typeProbe
    let expressions := ["x as .y", "x satisfies .y", "x as .y + z", "x as .y == z as .b",
      "f?.[x as .y](...z as .b)", "f?.(x as .y).p", "f(x as .y)[z as .b]",
      "x as .y, z", "x = z as .b", "x ? z as .y : z as .b", "(x as .y)",
      "x => z as .b", "(x): .y => z as .b", "`a${x as .y}b`"]
    let samples := expressions.map (Rule.expression, "", ·) ++
      [(.template_literal_type, "type T =", " `a${ .y}b`"), (.arrow_function, "", "(x): .y => x")] ++
      (if ext == "ts" then [(.type_assertion, "", "< .y>x")] else [])
    for (r, before, input) in samples do
      let text := before ++ input ++ ";"
      let pos := before.toUTF8.size
      let src := Spec.Lexical.utf8_text text
      let read := fun (g : Initial.Grammar Value) (d : Nat) =>
        let call := Initial.run g src d
        driverCursorNode src (match r with
          | .template_literal_type => call .template_literal_type ctx pos
          | .type_assertion => call .type_assertion ctx pos
          | .arrow_function => call .arrow_function ctx pos
          | _ => call .expression ctx pos)
      cases := cases.push (Json.mkObj [("name", .str s!"driverCursor{cases.size}.{ext}"),
        ("text", .str text), ("pos", toJson pos), ("rule", .str r.name),
        ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64)])
  return cases

private def driverTypeAliasCases : IO (Array Json) := do
  let aliases := ["type A = intrinsic", "type B = intrinsic.X", "type C = (intrinsic)",
    "type type = interface;", "type X = [number?]", "type 𐐀 /*🍐*/ <T extends U = V,> = F<T, U>;",
    "type X = import('m').T", "type F<T,>=T", "type S = T\n type U = S;"].map (·, 0) ++
    [("type T = ;", 1110), ("type T number;", 1005), ("type X = intrinsic<T>", 1005),
      ("type X = intrinsic | T", 1005), ("type X = intr\\u0069nsic", 1260), ("t\\u0079pe X = T", 1260)]
  let bodies := [" intrinsic;", " intrinsic .X;", " (intrinsic)", " /*π*/ T | string",
    " F<number>;", " readonly T[];"].map (·, 0) ++ [(" intr\\u0069nsic;", 1260), (" ;", 1110)]
  let mut cases := #[]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for (body, inputs) in [(true, bodies), (false, aliases)] do
      let before := if body then "type A =" else ""
      let pos := before.toUTF8.size
      let samples := inputs.map (fun (text, code) => (text, code, false)) ++
        [(if body then " .X;" else "type A = .X;", 0, true)]
      for (input, code, probe) in samples do
        let text := before ++ input
        let ctx := if probe then root.enter .typeProbe else root
        let src := Spec.Lexical.utf8_text text
        let read := fun (g : Initial.Grammar Value) (d : Nat) =>
          let reply := if body then Initial.run g src d .type_alias_body ctx pos
            else Initial.run g src d .type_alias_declaration ctx pos
          if probe then driverCursorNode src reply else driverNodeReply src reply
        cases := cases.push (Json.mkObj [("name", .str s!"driverAlias{cases.size}.{ext}"),
          ("text", .str text), ("body", toJson body), ("pos", toJson pos),
          ("code", toJson code), ("probe", toJson probe),
          ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64),
          ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverExpressionCases : IO (Array Json) := do
  let deep := String.intercalate " " (List.replicate 32 "yield")
  let common := ["x", "yield", "yield, yield", "yield x", "x, /*π*/ obj.value",
    "x * y + z << t === u & v ^ w | a && b || c", "(x)", "/*"]
  let nested := ["yield * yield, yield", "yield /*π*/, yield yield, /*🍐*/ yield*yield",
    "yield yield yield", "yield yield yield yield", "yield, yield yield yield yield",
    "yield, obj.value", "yield, yield* x", "yield, (x)", deep, "yield, " ++ deep, "yield, /*"]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    for (fn, context, head) in functions do
      let ctx := (Initial.Context.forFile kind false).enter (.functionBody fn)
      let before := head ++ " f(){return"
      let pos := before.toUTF8.size
      for input in common ++ (if ctx.flags.yieldContext then nested else []) do
        let text := before ++ " /*🍐*/ " ++ input ++ (if input.endsWith "/*" then "" else ";}")
        let src := Spec.Lexical.utf8_text text
        let read := Initial.run (incremental driverRules) src 64
        let full := Initial.run grammar src (ranks.fuel src) .expression ctx pos
        let mut levels := #[]
        if input == "x" then
          let read := Initial.run (incremental driverRules) src 64
          let replies : List (Rule × Initial.Reply Node) := [
            (.relational, read .relational ctx pos),
            (.equality, read .equality ctx pos),
            (.bitwise_and, read .bitwise_and ctx pos),
            (.bitwise_xor, read .bitwise_xor ctx pos),
            (.bitwise_or, read .bitwise_or ctx pos),
            (.logical_and, read .logical_and ctx pos),
            (.logical_or, read .logical_or ctx pos)]
          for (rule, reply) in replies do
            levels := levels.push (Json.arr #[.str rule.name, ← driverNodeReply src reply])
        cases := cases.push (Json.mkObj [("name", .str s!"driverExpression{cases.size}.{ext}"),
          ("text", .str text), ("context", .str context), ("pos", toJson pos),
          ("full", ← driverNodeReply src full), ("driver", ← driverNodeReply src (read .expression ctx pos)),
          ("levels", .arr levels)])
  return cases

private def templateDriverInputs (typed tagged generator : Bool) : List (String × Nat) :=
  let base := [("/*", 1010), ("`🍐", 1160)]
  if typed then base ++ [("T", 0), ("`literal`", 0), ("`a${T}b`", 0), ("`a${number}b`", 0),
    ("`🍐${ /*π*/ T /*🍐*/ }${U}`", 0), ("`\\8${T}`", 1488), ("`${}`", 1110)]
  else
    let invalid := if tagged then 0 else 1488
    let deep := String.intercalate " " (List.replicate 32 "yield")
    let common := [("+x", 0), ("``", 0), ("`🍐\\u{1f350}\\n`", 0), ("`\\8`", invalid),
      ("`\\8${x}`", invalid), ("`a${x}b`", 0), ("`🍐${ /*π*/ x.y /*🍐*/ }${z}`", 0),
      ("`${(x)}`", 0), ("`${x}${(x)}`", 0), ("`${}`", 1109)]
    let nested := [("`${yield}`", 0), ("`${yield, /*π*/ yield}`", 0),
      ("`\\u{1f350}${ /*🍐*/ yield /*π*/ }b${yield* yield}${yield, yield}é`", 0),
      ("`${yield}a${obj.value}b${yield}`", 0), ("`${yield}${yield yield yield yield}`", 0),
      ("`${yield}${" ++ deep ++ "}`", 0),
      ("`${yield}\\9${yield}🍐\\8`", invalid), ("`${yield}🍐\\8`", invalid),
      ("`${yield}🍐", 1160), ("`${yield", 1005)]
    base ++ common ++ (if generator then nested else [])

private def driverTemplateCases : IO (Array Json) := do
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    for rule in [Rule.template_expression, .tagged_template, .template_literal_type] do
      let typed := rule == .template_literal_type
      let tagged := rule == .tagged_template
      let spanRule := if typed then Rule.template_type_span
        else if tagged then .tagged_template_span else .template_span
      for (fn, context, head) in (if typed then functions.take 1 else functions) do
        let root := Initial.Context.forFile kind false
        let ctx := if typed then root else root.enter (.functionBody fn)
        let before := if typed then "type A =" else head ++ " f(){return" ++ (if tagged then " tag" else "")
        let pos := before.toUTF8.size
        for (input, code) in templateDriverInputs typed tagged ctx.flags.yieldContext do
          let after := if [1010, 1160, 1005].contains code then "" else if typed then ";" else ";}"
          let text := before ++ " /*🍐*/ " ++ input ++ after
          let src := Spec.Lexical.utf8_text text
          let read := fun (g : Initial.Grammar Value) (d : Nat) (p : Nat) (direct : Bool) =>
            let run := Initial.run g src d
            if direct then
              if typed then run .template_type_span ctx p
              else if tagged then run .tagged_template_span ctx p else run .template_span ctx p
            else
              if typed then run .template_literal_type ctx p
              else if tagged then run .tagged_template ctx p else run .template_expression ctx p
          let full : Initial.Reply Node := read grammar (ranks.fuel src) pos false
          let mut spans := #[]
          if let .hit _ _ tr := full then
            for m in tr.marks do
              if m.rule == spanRule && (m.label == "expression" || m.label == "type") then
                spans := spans.push (Json.mkObj [("pos", toJson m.start),
                  ("full", ← driverNodeReply src (read grammar (ranks.fuel src) m.start true)),
                  ("driver", ← driverNodeReply src (read (incremental driverRules) 64 m.start true))])
          cases := cases.push (Json.mkObj [("name", .str s!"driverTemplate{cases.size}.{ext}"),
            ("text", .str text), ("context", .str context), ("rule", .str rule.name),
            ("pos", toJson pos), ("code", toJson code), ("spans", .arr spans),
            ("full", ← driverNodeReply src full),
            ("driver", ← driverNodeReply src (read (incremental driverRules) 64 pos false))])
  return cases

private def driverEntryReply (src : Source) (pos : Nat) (answer : Initial.Reply Node) : IO Json := do
  if let .hit n stop tr := answer then
    if n.kind == .omittedExpression then
      unless n.span == ⟨pos, pos⟩ && decide (pos < stop) do
        throw (IO.userError "Invalid elision range")
      let trace := tr.tokens.map fun t => (t.goal.name, t.row)
      return Json.mkObj [("tree", .arr #[← treeJson src n, toJson stop]),
        ("trace", toJson trace), ("marks", toJson (tr.marks.map markJson))]
  driverNodeReply src answer

private def deepOperand := String.intercalate " " (List.replicate 33 "yield")

private def driverEntryCases : IO (Array Json) := do
  let common := ["x", "(x)", "...(x)", "obj.value", "... /*π*/ xs", "yield", "...yield", ",", " /*π*/ , ,x"]
  let nested := ["yield yield", "yield* yield", "yield yield yield", "...yield* yield",
    "...yield yield yield", "yield* x", "...yield x", "yield yield yield yield",
    "...yield yield yield yield", deepOperand, "..." ++ deepOperand]
  let errors := [("/*", 1010), ("... /*", 1010), ("...", 1109)]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    for (fn, context, head) in functions do
      let ctx := (Initial.Context.forFile kind false).enter (.functionBody fn)
      let valid := common ++ (if ctx.flags.yieldContext then nested else [])
      for rule in [Rule.array_element, .argument, .spread_element] do
        for (input, code) in valid.map (·, 0) ++ errors do
          let call := rule == .argument && !input.contains ','
          let before := head ++ " f(){return " ++ (if call then "g(" else "[")
          let pos := before.toUTF8.size
          let after := if code == 1010 then "" else if call then ");}" else "];}"
          let text := before ++ " /*🍐*/ " ++ input ++ after
          let src := Spec.Lexical.utf8_text text
          let read := fun (g : Initial.Grammar Value) (d : Nat) =>
            let run := Initial.run g src d
            driverEntryReply src pos (if rule == .argument then run .argument ctx pos
              else if rule == .array_element then run .array_element ctx pos else run .spread_element ctx pos)
          cases := cases.push (Json.mkObj [("name", .str s!"driverEntry{cases.size}.{ext}"),
            ("text", .str text), ("context", .str context), ("rule", .str rule.name),
            ("pos", toJson pos), ("code", toJson code), ("full", ← read grammar (ranks.fuel src)),
            ("driver", ← read (incremental driverRules) 64)])
  return cases

private def driverItemsReply (src : Source) (pos : Nat) (answer : Initial.Reply (Items Node)) : IO Json := do
  match answer with
  | .fail why => driverNodeReply src (.fail why)
  | .hit xs stop tr =>
    unless xs.span == ⟨pos, stop⟩ do throw (IO.userError "Invalid list range")
    let items ← itemsJson xs fun n _ => treeJson src n
    let trace := tr.tokens.map fun t => (t.goal.name, t.row)
    return Json.mkObj [("tree", items), ("trace", toJson trace), ("marks", toJson (tr.marks.map markJson))]

private def driverJsxCases : IO (Array Json) := do
  let sites : List (Rule × String × String × String × List String) :=
    [(.jsx_element, "ordinary", "", "", ["<A><A></A></A>", "<A><>text</></A>",
       "<this.C></this.C>", "<C<T>></C>", "<A raw='\\u{41}' cooked= '\\u{41}'/>",
       "<A p=<B/> q=<><C/></> r=<D></D>/>", "<A>\n \t<B/>\r\n</A>"]),
     (.jsx_opening_element, "ordinary", "", "x</A>", ["<A>", "<A<number> π>"]),
     (.jsx_self_closing_element, "ordinary", "", "", ["<UI.Form.Input/>", "<A/>", "<my-tag hidden />"]),
     (.jsx_fragment, "ordinary", "", "", ["<></>", "<>🍐{x}<B/></>"]),
     (.jsx_attribute, "ordinary", "<A", "/>", [" hidden", " xml:lang='en'", " raw='\\u{41}'"]),
     (.jsx_attributes, "ordinary", "<A", "/>", ["", " a {...props} b={x}", " p=<B/>"]),
     (.jsx_attribute_value, "jsxAttribute", "<A p=", "/>",
       ["'v'", "'\\u{41}'", " '\\u{41}'", "'π🍐'", "{x}", "<B/>", "<>🍐</>"]),
     (.jsx_spread_attribute, "ordinary", "<A", "/>", [" {...props}", " {...x,y}"]),
     (.jsx_expression, "jsxChild", "<A>", "</A>", ["{}", "{/*π*/}", "{value}"]),
     (.jsx_spread_child, "jsxChild", "<A>", "</A>", ["{...xs}"]),
     (.jsx_child, "jsxChild", "<A>", "</A>", ["text", "\n ", "{x}", "{...x}", "<B/>", "<>π</>"]),
     (.jsx_children, "jsxChild", "<A>", "</A>", ["", "text<B/>{...xs}{}<>🍐</>"])]
  let failures := [("<A><B></A>", 17008), ("<C><B></A>", 0), ("<UI.A></UI.B>", 17002),
    ("<A>", 17008), ("<A p=bad/>", 1145), ("<A>{...}</A>", 1109), ("<A>🍐}</A>", 1381)]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for (rule, context, before, suffix, values) in sites do
      let ctx := match context with
        | "jsxAttribute" => root.enter (.jsx .attribute)
        | "jsxChild" => root.enter (.jsx (.child []))
        | _ => root
      let errors := if ext == "tsx" && rule == .jsx_element then failures else []
      let inputs := if ext == "tsx" then values else values.take 1
      for (input, code) in inputs.map (·, 0) ++ errors do
        let outer := "const v ="
        let pos := (outer ++ before).toUTF8.size
        let text := outer ++ before ++ input ++ suffix
        let src := Spec.Lexical.utf8_text text
        let read := fun (g : Initial.Grammar Value) (d : Nat) =>
          let run := Initial.run g src d
          match rule with
          | .jsx_element => driverNodeReply src (run .jsx_element ctx pos)
          | .jsx_fragment => driverNodeReply src (run .jsx_fragment ctx pos)
          | .jsx_opening_element => driverNodeReply src (run .jsx_opening_element ctx pos)
          | .jsx_self_closing_element => driverNodeReply src (run .jsx_self_closing_element ctx pos)
          | .jsx_child => driverNodeReply src (run .jsx_child ctx pos)
          | .jsx_children => driverItemsReply src pos (run .jsx_children ctx pos)
          | .jsx_attribute => driverNodeReply src (run .jsx_attribute ctx pos)
          | .jsx_attributes => driverNodeReply src (run .jsx_attributes ctx pos)
          | .jsx_attribute_value =>
            driverNodeReply src (run .jsx_attribute_value ctx pos) (inAttribute := true)
          | .jsx_expression => driverNodeReply src (run .jsx_expression ctx pos)
          | .jsx_spread_attribute => driverNodeReply src (run .jsx_spread_attribute ctx pos)
          | .jsx_spread_child => driverNodeReply src (run .jsx_spread_child ctx pos)
          | _ => throw (IO.userError rule.name)
        let baseline ← if ext == "tsx" && !(errors.any (·.1 == input)) then
          driverNodeReply src (Initial.run grammar src (ranks.fuel src) .assignment_expression root outer.toUTF8.size)
        else pure Json.null
        cases := cases.push (Json.mkObj [("name", .str s!"driverJsx{cases.size}.{ext}"),
          ("text", .str text), ("context", .str context), ("pos", toJson pos), ("rule", .str rule.name),
          ("input", .str input), ("code", toJson code), ("baseline", baseline),
          ("full", ← read grammar (ranks.fuel src)),
          ("driver", ← read (incremental driverRules) 64), ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverDecoratorCases : IO (Array Json) := do
  let common := ["@d", "@ /*π*/ ns.δ()", "@d(v[k])", "@(d[k])", "@(x + y * z)", "@d((x))",
    "@d<T>()", "@d?.[x]"]
  let stacked := ["@a.b /*🍐*/ @d()", "@d\n@ /*π*/ e.f @g(1)", "@a @d?.[x]", "@a @d<T>()"]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for (fn, context, head) in functions do
      let outer := root.enter (.functionBody fn)
      let words := [("@await", if outer.flags.awaitContext then 1109 else 0),
        ("@yield", if outer.flags.yieldContext then 1109 else 0)]
      for rule in [Rule.decorator_expression, .decorator, .decorator_list] do
        let expr := rule == .decorator_expression
        let list := rule == .decorator_list
        let binding := if context == "ordinary" then ["@d[x]:T"] else []
        let valid := common ++ binding ++ (if list then stacked else [])
        let errors := [("@ /*π*/ ;", 1109), ("@ /*π*/", 1109), ("@ /*", 1010)] ++
          (if expr then [] else [("", 0), ("/*", 1010)]) ++
          (if list then [("@a @ /*π*/ ;", 1109), ("@a @ /*", 1010)] else [])
        for (input, code) in valid.map (·, 0) ++ words ++ errors do
          let param := input == "@d[x]:T"
          let ctx := if param then (root.enter (.parameters .ordinary)).enter .parameterModifiers else outer
          let before := head ++ (if param then " f(" else " f(){")
          let lead := " /*🍐*/ "
          let pos := (before ++ (if expr then lead ++ "@" else "")).toUTF8.size
          let after := if param then ");" else if input.endsWith "/*" || input.endsWith "*/" then ""
            else if input.endsWith ";" then "}" else " class C{}}"
          let text := before ++ lead ++ input ++ after
          let src := Spec.Lexical.utf8_text text
          let read := fun (g : Initial.Grammar Value) (d : Nat) =>
            let run := Initial.run g src d
            if list then driverItemsReply src pos (run .decorator_list ctx pos)
            else driverNodeReply src (if expr then run .decorator_expression ctx pos else run .decorator ctx pos)
          cases := cases.push (Json.mkObj [("name", .str s!"driverDecorator{cases.size}.{ext}"),
            ("text", .str text), ("context", .str context), ("pos", toJson pos), ("rule", .str rule.name),
            ("input", .str input), ("code", toJson code), ("full", ← read grammar (ranks.fuel src)),
            ("driver", ← read (incremental driverRules) 64), ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverLiteralCases : IO (Array Json) := do
  let common := ["x", "[]", "[\n]", "[ /*π*/ ]", "[ /*\n*/ , ,]", "[x]", "[(x)]", "[π,]",
    "[x, ...obj.value]", "[...x, ...y,]", "[,,x,,]"]
  let nested := ["[yield]", "[yield /*π*/, ...yield,]", "[,,yield, yield* yield,...yield yield]",
    "[yield, obj.x]", "[yield, yield yield yield yield]", "[yield, ...yield yield yield yield]", "[" ++ deepOperand ++ "]"]
  let errors := [("/*", 1010), ("[ /*", 1010), ("[, /*", 1010), ("[... /*", 1010), ("[...]", 1109)]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    for (fn, context, head) in functions do
      let ctx := (Initial.Context.forFile kind false).enter (.functionBody fn)
      let before := head ++ " f(){return"
      let pos := before.toUTF8.size
      let opening := before ++ " /*🍐*/ "
      let valid := common ++ (if ctx.flags.yieldContext then nested else [])
      let bad := errors ++ (if ctx.flags.yieldContext then [("[yield", 1005)] else [])
      for (input, code) in valid.map (·, 0) ++ bad do
        let text := opening ++ input ++ (if code == 1010 || code == 1005 then "" else ";}")
        let src := Spec.Lexical.utf8_text text
        let read := fun (g : Initial.Grammar Value) (d : Nat) =>
          driverNodeReply src (Initial.run g src d .array_literal ctx pos) (some .arrayLiteralExpression)
        let items ← if input.startsWith "[" then do
          let p := opening.toUTF8.size + 1
          let list := fun (g : Initial.Grammar Value) (d : Nat) =>
            driverItemsReply src p (Initial.run g src d .array_elements ctx p)
          pure (Json.mkObj [("pos", toJson p), ("full", ← list grammar (ranks.fuel src)),
            ("driver", ← list (incremental driverRules) 64)])
        else pure Json.null
        cases := cases.push (Json.mkObj [("name", .str s!"driverLiteral{cases.size}.{ext}"),
          ("text", .str text), ("context", .str context), ("pos", toJson pos), ("code", toJson code),
          ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64),
          ("items", items)])
  return cases

private def driverDelimitedReply (src : Source) (answer : Initial.Reply Delimited)
    (typeProbe : Bool := false) : IO Json := do
  match answer with
  | .fail why => driverNodeReply src (.fail why)
  | .hit value stop tr =>
    unless value.span.stop == stop do throw (IO.userError "Invalid delimited range")
    let items ← itemsJson value.items fun n _ => do
      treeJsonAt src (fun _ => false) false typeProbe n
    let tree := Json.mkObj [("span", rangeJson value.span), ("items", items)]
    let trace := tr.tokens.map fun t => (t.goal.name, t.row)
    return Json.mkObj [("tree", tree), ("trace", toJson trace), ("marks", toJson (tr.marks.map markJson))]

private def driverVariableCases : IO (Array Json) := do
  let statements := ["var x, y = 1, z;", "var ;", "let x!: number, y=1;", "let x=1,;",
    "let\nx=1;", "const [x, , y] = a;", "const {x:y} = value;", "const x=1",
    "using x = acquire();", "using {p} = r;", "await using x = open();",
    "await\nusing x = open();", "var name\nnext;"]
  let misses := ["let(x);", "const enum E {}", "using(x);", "using[x];",
    "using\nr = open();", "await using\nr = open();", "let /*", "/*"]
  let vars := ["x;", "x!: number;", "x: string = 'π';", "[a, b] = xs;", "{x:y} = rec;"]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for (rule, before, inputs) in [
        (Rule.variable_declaration, "let", vars.map (·, "tree") ++ [(";", "miss")]),
        (.declaration_list, "", ["var x, y = 2;", "let x!: number;", "const x=1,;",
          "using x = a;", "await using y = b;", "var ;"].map (·, "tree")),
        (.declaration_list, "for (", [("let of xs);", "missing"), ("const x of xs);", "loop")]),
        (.using_declaration, "", [("using x = a;", "tree"), ("let x;", "miss")]),
        (.await_using_declaration, "", [("await using x = a;", "tree"),
          ("await\nusing x = a;", "tree"), ("await x;", "miss")]),
        (.variable_statement, "", statements.map (·, "tree") ++ misses.map (·, "miss") ++
          [("let x = ;", "syntax"), ("var x /*", "lexical")])] do
      let noIn := before == "for ("
      let ctx := if noIn then root.enter .disallowIn else root
      let pos := before.toUTF8.size
      for (input, outcome) in inputs do
        let text := before ++ " /*🍐*/ " ++ input
        let src := Spec.Lexical.utf8_text text
        let read := fun (g : Initial.Grammar Value) (d : Nat) =>
          match rule with
          | .variable_declaration =>
            driverNodeReply src (Initial.run g src d .variable_declaration ctx pos) (some .variableDeclaration)
          | .declaration_list =>
            driverNodeReply src (Initial.run g src d .declaration_list ctx pos) (some .variableDeclarationList)
          | .using_declaration =>
            driverNodeReply src (Initial.run g src d .using_declaration ctx pos) (some .variableDeclarationList)
          | .await_using_declaration =>
            driverNodeReply src (Initial.run g src d .await_using_declaration ctx pos) (some .variableDeclarationList)
          | _ =>
            driverNodeReply src (Initial.run g src d .variable_statement ctx pos) (some .variableStatement)
        cases := cases.push (Json.mkObj [("name", .str s!"driverVariable{cases.size}.{ext}"),
          ("text", .str text), ("context", .str (if noIn then "ordinaryNoIn" else "ordinary")),
          ("pos", toJson pos), ("rule", .str rule.name), ("outcome", .str outcome),
          ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64),
          ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverTypeParameterCases : IO (Array Json) := do
  let valid := ["", "T", "𐐀", "o\\u0075t", "in T", "out U", "const V", "const in out W",
    "in /*🍐*/ out /*π*/ T", "static static", "T extends +1", "T extends -x", "T extends ++x",
    "T extends delete x", "T extends /x/g", "T extends -1", "T extends number = string"]
  let errors := [("const #x", 18016), ("const 1", 1003), ("o\\u0075t T", 1260),
    ("T ext\\u0065nds U", 1260), ("T extends +", 1109), ("T extends +x**y", 17006), ("/*", 1010)]
  let typed := ["T extends U", "T extends !x", "T = V",
    "T extends A<B> = C", "const in out T extends +1 = X"]
  let singles := valid.map (·, 0, "") ++ errors.map (fun (s, n) => (s, n, "")) ++
    typed.map (·, 0, "")
  let lists := ["", "<>", "< /*🍐*/ >", "<T>", "<T,>", "<T,U,V>", "<await, yield>",
    "<in T, out U, in out V, const W>", "<out, in out, out out, out out T>", "<const const T>",
    "<const T,>", "<T, in U, out V,>", "<T extends +1>", "<out T>", "<const T>",
    "< /*π*/ 𐐀, \\u0055, n\\u0075mber /*🍐*/ , /*π*/ >", "<T extends +1, U extends ~x,>"]
  let issues := [("<,>", 1139), ("<T,,U>", 1139), ("<in>", 1359), ("<const\nT>", 1359),
    ("<T U>", 1005), ("<static static T>", 1005), ("<\\u0069n T>", 1260), ("<T, /*", 1010)]
  let many := lists.map (·, 0, "") ++ issues.map (fun (s, n) => (s, n, "")) ++
    [("<T, U extends F<X>,>", 0, ""), ("<T, U = X>", 0, ""),
     ("<T=,U>", 1110, ""), ("<T = number>", 0, "")]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for (context, ctx, one, group) in [
        ("ordinary", root, singles, many),
        ("asyncGenerator", root.enter (.functionBody .asyncGenerator),
          [("const T extends await x", 0, ""), ("in await", 1003, "")],
          [("<in T, const U extends await x,>", 0, ""), ("<yield>", 1139, ""),
           ("<T extends F<await,yield> = await, U = yield>", 0, "")]),
        ("typeProbe", root.enter .typeProbe, [("const T extends +1", 0, "")],
          [("<in out T, const U,>", 0, ""), ("<T = X>", 0, "")])] do
      let nested := context == "asyncGenerator"
      for (rule, inputs) in [(Rule.type_parameter, one), (.type_parameters, group)] do
        let single := rule == .type_parameter
        let before := (if nested then "async function* f(){" else "") ++ "type A" ++
          (if single then "<" else "")
        let pos := before.toUTF8.size
        for (input, code, target) in inputs do
          let after := if code == 1010 then "" else
            (if single then ">" else "") ++ "=T;" ++ (if nested then "}" else "")
          let text := before ++ " /*🍐*/ " ++ input ++ after
          let src := Spec.Lexical.utf8_text text
          let read := fun (g : Initial.Grammar Value) (d : Nat) =>
            if single then driverNodeReply src (Initial.run g src d .type_parameter ctx pos)
              (some .typeParameter) ctx.flags.typeProbe
            else driverDelimitedReply src (Initial.run g src d .type_parameters ctx pos) ctx.flags.typeProbe
          let headAt := fun d => if single then pure Json.null else driverDelimitedReply src
            (Initial.run (incremental driverRules) src d .generic_arrow_head ctx pos) ctx.flags.typeProbe
          cases := cases.push (Json.mkObj [("name", .str s!"driverTypeParameter{cases.size}.{ext}"),
            ("text", .str text), ("context", .str context), ("pos", toJson pos), ("rule", .str rule.name),
            ("input", .str input), ("code", toJson code), ("target", .str target),
            ("head", ← headAt 64), ("headShallow", ← headAt 1),
            ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64),
            ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverDocPrefixCases : IO (Array Json) := do
  let questions := ["?number", "?number[]", "? x.y", "? ?number", "?number | string"].map (·, "") ++
    [("? | string", "unknown"), ("number", "miss")]
  let bangs := ["!number", "!new", "!keyof<number>", "!readonly", "!infer", "!unique",
    "! /*π*/ string", "!?number", "!T"].map (·, "") ++ [("number", "miss")]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    let before := "type F ="
    let pos := before.toUTF8.size
    for (context, ctx) in [("ordinary", root), ("typeProbe", root.enter .typeProbe)] do
      for (rule, entries) in [(Rule.jsdoc_question_type, questions), (.jsdoc_non_nullable_type, bangs)] do
        for (input, target) in entries do
          let text := before ++ " /*🍐*/ " ++ input ++ ";"
          let src := Spec.Lexical.utf8_text text
          let read := fun (g : Initial.Grammar Value) (d : Nat) =>
            let answer : Initial.Reply Node :=
              if rule == .jsdoc_question_type then Initial.run g src d .jsdoc_question_type ctx pos
              else Initial.run g src d .jsdoc_non_nullable_type ctx pos
            driverNodeReply src answer none ctx.flags.typeProbe
          cases := cases.push (Json.mkObj [("name", .str s!"driverDocPrefix{cases.size}.{ext}"),
            ("text", .str text), ("context", .str context), ("pos", toJson pos),
            ("rule", .str rule.name), ("target", .str target),
            ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64),
            ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverPostfixTypeCases : IO (Array Json) := do
  let suffixes := ["number", "string[]", "true[ /*π*/ ][]", "boolean /*🍐*/ ?",
    "number!", "number![]?", "string!!", "0x1f[]",
    "number[string]", "number[][string][]", "string[ /*π*/ boolean! ]?"].map (·, "") ++
    ["number\n!", "number /*\n*/ []", "number? -1", "number? ((T))", "number? 0x"].map (·, "stop")
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    let before := "type F ="
    let pos := before.toUTF8.size
    for (context, ctx) in [("ordinary", root), ("typeProbe", root.enter .typeProbe)] do
      for (input, target) in suffixes do
        let text := before ++ " /*🍐*/ " ++ input ++ ";"
        let src := Spec.Lexical.utf8_text text
        let read := fun (g : Initial.Grammar Value) (d : Nat) =>
          driverNodeReply src (Initial.run g src d .postfix_type ctx pos) none ctx.flags.typeProbe
        cases := cases.push (Json.mkObj [("name", .str s!"driverPostfixType{cases.size}.{ext}"),
          ("text", .str text), ("context", .str context), ("pos", toJson pos),
          ("input", .str input), ("target", .str target),
          ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64),
          ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverJSDocCases : IO (Array Json) := do
  let signatures := [("number", "miss", 0), ("function", "bare", 0), ("f\\u0075nction", "bare", 0),
    ("function()", "empty", 0), ("function\n( /*π*/ ): number[]", "returns", 0),
    ("function(this:T, new:U, ...V=, T=,)", "typed", 0), ("function(number): void", "typed", 0),
    ("function(number\n* | string)", "stars", 0), ("function(T |\n* F<\n* U>)", "stars", 0),
    ("function(...\n* U)", "stars", 0), ("function(T\n* , U\n* )", "stars", 0),
    ("function(T\n* =, U)", "stars", 0), ("function(function(\n* T))", "stars", 0),
    ("function(function(T=\n* , U))", "stars", 0), ("function(T=\n* , U)", "error", 1005),
    ("function(number\n* * | string)", "error", 1005), ("function(T |\n* 1__2)", "error", 6189),
    ("function(this)", "error", 1005), ("f\\u0075nction()", "escape", 1260)]
  let lists := [("()", "empty", 0), ("( /*🍐*/ )", "empty", 0), ("(this:T)", "typed", 0),
    ("(new /*π*/ T)", "error", 1005)]
  let parameters := [("", "miss", 0), ("number", "typed", 0), ("this:T", "typed", 0),
    ("new:U", "typed", 0), ("...V=", "typed", 0), ("this", "named", 1005)]
  let typed := ["number", "T=", "...U", "...T=", "module:pkg.T", "x is number"].map (·, "typed", 0)
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let ctx := Initial.Context.forFile kind false
    for (rule, pre, post, inputs) in [(Rule.jsdoc_function_type, "type F =", ";", signatures),
        (.jsdoc_parameters, "type F = function", ";", lists),
        (.jsdoc_parameter, "type F = function(", ");", parameters),
        (.jsdoc_parameter_type, "type F = function(", ",);", typed)] do
      let pos := pre.toUTF8.size
      for (input, target, code) in inputs do
        let text := pre ++ " /*🍐*/ " ++ input ++ post
        let src := Spec.Lexical.utf8_text text
        let read := fun (g : Initial.Grammar Value) (d : Nat) =>
          if rule == .jsdoc_parameters then
            driverDelimitedReply src (Initial.run g src d .jsdoc_parameters ctx pos)
          else if rule == .jsdoc_parameter then
            driverNodeReply src (Initial.run g src d .jsdoc_parameter ctx pos) (some .parameter)
          else if rule == .jsdoc_parameter_type then
            driverNodeReply src (Initial.run g src d .jsdoc_parameter_type ctx pos)
          else driverNodeReply src (Initial.run g src d .jsdoc_function_type ctx pos)
        cases := cases.push (Json.mkObj [("name", .str s!"driverJSDoc{cases.size}.{ext}"),
          ("text", .str text), ("rule", .str rule.name), ("pos", toJson pos), ("target", .str target),
          ("code", toJson code), ("full", ← read grammar (ranks.fuel src)),
          ("driver", ← read (incremental driverRules) 64), ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverInferCases : IO (Array Json) := do
  let ordinary := [("number", "miss"), ("infer T", "name"), ("infer /*π*/ 𐐀", "name"),
    ("infer U extends number", "constraint"), ("infer U\nextends string", "constraint"),
    ("infer T extends number ? 1 : 2", "rollback"), ("infer /*", "lexical")]
  let probes := [("infer π", "name"), ("infer", "missing"), ("infer U extends string", "constraint")]
  let before := "type F ="
  let pos := before.toUTF8.size
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for (context, ctx, inputs) in [("ordinary", root, ordinary), ("typeProbe", root.enter .typeProbe, probes)] do
      for (input, target) in inputs do
        let after := if target == "missing" then " /*π*/ ," else if target == "lexical" then "" else ";"
        let text := before ++ " /*🍐*/ " ++ input ++ after
        let src := Spec.Lexical.utf8_text text
        let read := fun (g : Initial.Grammar Value) (d : Nat) =>
          driverNodeReply src (Initial.run g src d .infer_type ctx pos) (some .inferType) ctx.flags.typeProbe
        cases := cases.push (Json.mkObj [("name", .str s!"driverInfer{cases.size}.{ext}"),
          ("text", .str text), ("context", .str context), ("pos", toJson pos), ("target", .str target),
          ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64),
          ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverTypeEntryCases : IO (Array Json) := do
  let words := ["any", "unknown", "string", "number", "bigint", "symbol", "boolean",
    "undefined", "never", "object", "void"]
  let mixed := ["42", "-12n", "number[][]", "number[string]", "number[] | string & boolean",
    "(number extends string ? 1 : 0)[]", "number extends boolean\n? 1 : 0",
    "number extends string ? boolean extends void ? 1 : 2 : object extends symbol ? 3 : 4",
    "number extends infer U extends string ? 1 : 0",
    "number extends infer U extends (string extends boolean ? 1 : 0) ? 2 : 3",
    "infer U extends number ? 1 : 0", "infer U extends number", "infer U\nextends number"]
  let ordinary := (words ++ mixed ++ ["number.member"]).map (·, 0, "") ++ [
    ("number extends string", 1005, ""), ("number extends string ? 1 /*π*/ 2", 1005, ""),
    ("number ext\\u0065nds string ? 1 : 2", 1260, ""), ("n\\u0075mber", 1260, ""),
    ("number extends /*", 1010, "")]
  let functions := ["() => number", "new () => string", "abstract new() => number[]",
    "(x: number) => string", "<T,>(arg: string) => number"].map (·, 0, "")
  let probes := [("number extends", 0, "holes"), ("n\\u0075mber", 0, "escape"),
    ("number extends infer U extends string ? 1 : 0", 0, "")]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for rule in [Rule.type, .conditional_type] do
      let all := if rule == .type then ordinary ++ functions else ordinary
      let nested := if rule == .type then
          [("asyncGenerator", root.enter (.functionBody .asyncGenerator), "async function* f(){let x:",
            ";}", [("infer yield", 0, ""), ("number extends infer await ? 1 : 0", 0, "")])]
        else []
      for (context, ctx, before, suffix, inputs) in [
          ("ordinary", root, "type F =", ";", all),
          ("typeProbe", root.enter .typeProbe, "type F =", ";", probes),
          ("ordinaryBound", root.enter .conditionalBound, "type F = number extends", " ? 1 : 0;",
            [("infer U extends string", 0, ""), ("keyof number[]", 0, "")])] ++ nested do
        let pos := before.toUTF8.size
        for (input, code, target) in inputs do
          let after := if input.endsWith "/*" then "" else if target == "holes" then " /*π*/ ," else suffix
          let text := before ++ " /*🍐*/ " ++ input ++ after
          let src := Spec.Lexical.utf8_text text
          let read := fun (g : Initial.Grammar Value) (d : Nat) =>
            if rule == .type then driverNodeReply src (Initial.run g src d .type ctx pos)
              none ctx.flags.typeProbe
            else driverNodeReply src (Initial.run g src d .conditional_type ctx pos)
              none ctx.flags.typeProbe
          let depth := fun d => if rule == .type && input == "number" then read (incremental driverRules) d
            else pure Json.null
          cases := cases.push (Json.mkObj [("name", .str s!"driverTypeEntry{cases.size}.{ext}"),
            ("text", .str text), ("context", .str context), ("pos", toJson pos), ("rule", .str rule.name),
            ("input", .str input), ("code", toJson code), ("target", .str target),
            ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64),
            ("shallow", ← read (incremental driverRules) 1), ("seven", ← depth 7), ("eight", ← depth 8)])
  return cases

private def driverMemberSignatures (rule : Rule) : IO (Array Json) := do
  let mut cases := #[]
  for row in ← signatureCases rule do
    let .ok name := row.getObjValAs? String "name" | throw (IO.userError "signature name")
    let .ok text := row.getObjValAs? String "text" | throw (IO.userError name)
    let some kind := FileKind.ofName name | throw (IO.userError name)
    let ctx := Initial.Context.forFile kind false
    let pos := (if text.startsWith "interface" then "interface F {" else "type F = {").toUTF8.size
    let src := Spec.Lexical.utf8_text text
    let read := Initial.run (incremental driverRules) src 64
    let answer : Initial.Reply Node := match rule with
      | .accessor_signature => read .accessor_signature ctx pos
      | .index_signature => read .index_signature ctx pos
      | .named_signature => read .named_signature ctx pos
      | _ => read .call_signature ctx pos
    let driver ← driverNodeReply src answer
    let result := (row.setObjVal! "pos" (toJson pos)).setObjVal! "driver" driver
    if rule == .index_signature then
      let ps ← driverDelimitedReply src (Initial.run grammar src (ranks.fuel src) .index_parameters ctx pos)
      let actual ← driverDelimitedReply src (read .index_parameters ctx pos)
      cases := cases.push ((result.setObjVal! "fullParams" ps).setObjVal! "driverParams" actual)
    else if rule == .named_signature then
      let shallow ← driverNodeReply src (Initial.run (incremental driverRules) src 1 .named_signature ctx pos)
      cases := cases.push (result.setObjVal! "shallow" shallow)
    else cases := cases.push result
  return cases

private def driverAccessorEdges : IO (Array Json) := do
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    for (input, route) in [("get()", "miss"), ("set?:T", "miss"), ("get x()\n{}", "block"),
        ("set x(v)\n{}", "block"), ("get /*", "miss"), ("g\\u0065t x(): .y;", "probe")] do
      let before := "type F = {"
      let text := before ++ input ++ " }"
      let src := Spec.Lexical.utf8_text text
      let pos := before.toUTF8.size
      let root := Initial.Context.forFile kind false
      let ctx := if route == "probe" then root.enter .typeProbe else root
      let read := fun (g : Initial.Grammar Value) (d : Nat) =>
        driverNodeReply src (Initial.run g src d .accessor_signature ctx pos)
          (typeProbe := ctx.flags.typeProbe)
      cases := cases.push (Json.mkObj [("name", .str s!"accessorEdge{cases.size}.{ext}"),
        ("text", .str text), ("route", .str route), ("pos", toJson pos),
        ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64),
        ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverCallableCases : IO (Array Json) := do
  let functions := ["() => number", "(...args) => void", "(readonly x) => number",
    "(π?) => number", "([x,,y], {z})=>void"].map (·, 0, "hit") ++
    ["(this: T) => void", "(public readonly x: T) => T", "<T,>(x,)=>T",
    "<T>(x:T)=>T", "<const T, U extends T>(x)=>U"].map (·, 0, "hit") ++
    ["number", "(x)"].map (·, 0, "miss") ++ ["(public x)", "(/*", "(x) /*"].map (·, 0, "decline") ++
    [("(x) => x is number", 0, "hit"), ("()", 1005, ""), ("<T>", 1005, ""),
     ("<T>(x)", 1005, ""), ("(x = )=>T", 1109, ""), ("/*", 1010, "")]
  let functionProbes := ["([x])=>T", "({x})=>T", "(readonly x)=>T"].map (·, 0, "hit") ++
    ["([x=])=>T", "({x=})=>T", "([x, {y=}])=>T"].map (·, 0, "missingName") ++
    ["(public ...x)=>T", "(public x)", "(x) /*"].map (·, 0, "decline") ++
    ["()", "() =>", "<T>", "([x]) =>", "({x}) =>", "(readonly x) =>"].map (·, 0, "recover") ++
    [("<T,>(x,)=>", 0, "split"), ("(x) => x is T", 0, "hit")]
  let constructors := [("new () => void", 0, "hit")] ++
    ["abstract new<T>(x:T)=>T", "new (public ...xs) => T",
    "new <T,>([x]) => T"].map (·, 0, "hit") ++ ["abstract", "() => number"].map (·, 0, "miss") ++
    ["abstract /*", "\\u0061bstract X", "public new"].map (·, 0, "decline") ++
    ["n\\u0065w () => T", "abstract n\\u0065w() => T", "abstr\\u{61}ct new() => T"].map (·, 1260, "") ++
    [("abstract\nnew (x) => x is string", 0, "hit"), ("new (x)", 1005, ""),
     ("new <T>", 1005, ""), ("new Foo", 1005, ""), ("new /*", 1010, ""), ("/*", 1010, "")]
  let constructorProbes := ["new=>", "new () =>", "abstract new<T>()"].map (·, 0, "recover") ++
    [("new <T>", 0, "split"), ("new (x)=>T", 0, "hit"), ("new (x)=>x is T", 0, "hit")]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for (rule, ordinary, probes) in [(Rule.function_type, functions, functionProbes),
        (.constructor_type, constructors, constructorProbes)] do
      for (context, ctx, inputs) in [("ordinary", root, ordinary), ("typeProbe", root.enter .typeProbe, probes)] do
        let before := "type F ="
        let pos := before.toUTF8.size
        for (input, code, target) in inputs do
          let after := if input.endsWith "/*" then "" else if target == "recover" then " /*π*/ ,"
            else if target == "split" then " /*π*/ >>=" else ";"
          let text := before ++ " /*🍐*/ " ++ input ++ after
          let src := Spec.Lexical.utf8_text text
          let read := fun (g : Initial.Grammar Value) (d : Nat) =>
            if rule == .function_type then driverNodeReply src (Initial.run g src d .function_type ctx pos)
              (some .functionType) ctx.flags.typeProbe
            else driverNodeReply src (Initial.run g src d .constructor_type ctx pos)
              (some .constructorType) ctx.flags.typeProbe
          cases := cases.push (Json.mkObj [("name", .str s!"driverCallable{cases.size}.{ext}"),
            ("text", .str text), ("context", .str context), ("pos", toJson pos), ("rule", .str rule.name),
            ("input", .str input), ("code", toJson code), ("target", .str target),
            ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64),
            ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverClassDefinitionCases : IO (Array Json) := do
  let common := ["class {}", "class C{}", "class implements {}", "class implements I {}",
    "class C<T> extends B<T> implements I, J { ; x; }", "class 𐐀 { @d /*🍐*/ x?: T; }",
    "class C {static\n{} constructor(){} m(){} x;}", "class C { x:T; [k: string]:T; }"]
  let expressions := ["@d class C {}", "class extends mixin(B)<T> implements I, J {}",
    "class {x=class {}}"]
  let bodies := ["{}", "{ /*🍐*/ }", "{; ;;}", "{static {} constructor(){} m(){} x;}",
    "{@d static async *m<T>(x:T){yield x}}", "{x\ny\nz}", "{get x(){} set x(v){}}"]
  let groups : List (Rule × String × Option Bool × List (String × String × Nat)) :=
    [(.class_declaration, "", none, common.map (·, "tree", 0) ++
      [("interface C {}", "miss", 0), ("class C", "error", 1005),
       ("class C { x y }", "error", 1434), ("class C {", "error", 1005)]),
     (.class_declaration, "export", some false,
      [("class C<T> extends B<T> { [k]=v; m(x:T){return x;} }", "tree", 0)]),
     (.class_declaration, "export default", some true, [("class {}", "tree", 0)]),
     (.class_expression, "let f =", none, (common ++ expressions).map (·, "tree", 0) ++
      [("x", "miss", 0), ("@d x", "rollback", 0), ("class C", "error", 1005)]),
     (.class_body, "class K", none, bodies.map (·, "tree", 0) ++
      [("extends Base {}", "miss", 0), ("{", "error", 1005), ("{ x y }", "error", 1434)])]
  let mut cases := #[]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for (rule, pre, exported, inputs) in groups do
      let ctx := if rule == .class_body then root.enter (.classBody false)
        else root.enter (.declarationHead exported false)
      let context := (if ext == "d.ts" then "ambient" else "ordinary") ++
        (match exported with | none => "" | some true => "DeclDefault" | some false => "DeclExport")
      let pos := pre.toUTF8.size
      for (input, outcome, code) in inputs do
        let text := pre ++ " /*🍐*/ " ++ input
        let src := Spec.Lexical.utf8_text text
        let read := fun (g : Initial.Grammar Value) (d : Nat) =>
          if rule == .class_body then driverDelimitedReply src (Initial.run g src d .class_body ctx pos)
          else if rule == .class_declaration then
            driverNodeReply src (Initial.run g src d .class_declaration ctx pos) (some .classDeclaration)
          else driverNodeReply src (Initial.run g src d .class_expression ctx pos) (some .classExpression)
        cases := cases.push (Json.mkObj [("name", .str s!"driverClassDefinition{cases.size}.{ext}"),
          ("text", .str text), ("pos", toJson pos), ("rule", .str rule.name),
          ("context", .str context), ("outcome", .str outcome), ("code", toJson code),
          ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64),
          ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverDeclarationCases : IO (Array Json) := do
  let exported := ["export const x = 1;", "export type T = number;", "export interface I {}",
    "export enum E {X}", "export namespace N {}", "export import F = A.B;",
    "export declare function f():T;", "export default function(){}",
    "export async function* f(){}", "export default class {}", "@d export class C {}",
    "export default @d class C {}", "export default abstract class C {}"]
  let localCases := ["let x = 1;", "declare const a:T;", "async function f(){}",
    "function f(){}", "class C{}", "declare class C{}", "const enum E {A}",
    "declare namespace N{}", "module M{}", "declare module 'pkg' {}",
    "import 'pkg';", "import Q = require('pkg');", "export {x};", "export * from 'pkg';",
    "export default x;", "export = x;", "export as namespace Lib;"]
  let mut cases := #[]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let ctx := Initial.Context.forFile kind false
    let context := if ext == "d.ts" then "ambient" else "ordinary"
    for ex in [true, false] do
      let success := if ex then exported else exported ++ localCases
      let misses := if ex then ["export default x;", "export * from 'pkg';",
        "@d class C{}", "declare const x:T;", "async function f(){}"]
        else ["import.meta", "import('pkg')", "async\nfunction f(){}", "type\nT=number"]
      let inputs := success.map (·, "tree") ++ misses.map (·, "miss") ++
        [("export class C", "error"), ("export function f(", "error")]
      for (input, outcome) in inputs do
        let text := " /*🍐*/ " ++ input
        let src := Spec.Lexical.utf8_text text
        let read := fun (g : Initial.Grammar Value) (d : Nat) =>
          if ex then driverNodeReply src (Initial.run g src d .exported_declaration ctx 0)
          else driverNodeReply src (Initial.run g src d .declaration ctx 0)
        let rule := if ex then Rule.exported_declaration else Rule.declaration
        cases := cases.push (Json.mkObj [("name", .str s!"driverDeclaration{cases.size}.{ext}"),
          ("text", .str text), ("pos", toJson 0), ("rule", .str rule.name),
          ("context", .str context), ("outcome", .str outcome),
          ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64),
          ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverInterfaceCases : IO (Array Json) := do
  let declarations := ["interface I {}", "interface 𐐀<T,> { value:T; get item():T; set item(x:T) }",
    "interface X extends A<T>, B<T>{x:T}", "interface X extends A<B<T>> {}",
    "interface X extends A\n<T> {}", "interface X extends A<T>\n{}",
    "interface I extends implements.X {}", "interface I extends A extends B {}",
    "interface I extends {}", "interface I extends A, {}", "interface I implements A {}",
    "interface X extends mixin(B)<T> implements I, J {}"].map (·, "", 0) ++
      [("interface I extends {} {}", "", 0), ("interface I extends {}, A {}", "", 0),
       ("interface I { get x(){} }", "", 0), ("interface I{", "", 1005),
       ("interface I", "", 1005), ("type T = string;", "miss", 0)]
  let clauses := ["extends A<T>, B<T> {}", "implements I, J {}", "extends {}", "extends A, {}"].map
    (·, "", 0) ++ [("{}", "miss", 0)]
  let elements := ["A<T>, B {}", "A<T> {}", "a.B {}", "implements.X {}", "F<number> {}"].map
    (·, "", 0) ++ [("{}", "miss", 0), ("{} {}", "", 0)]
  let mut cases := #[]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let ctx := Initial.Context.forFile kind false
    for (name, before, inputs) in [("interface_declaration", "", declarations),
        ("heritage_clause", "interface I", clauses), ("heritage_element", "interface I extends", elements)] do
      for (input, pending, code) in inputs do
        let text := before ++ " /*🍐*/ " ++ input
        let pos := before.toUTF8.size
        let src := Spec.Lexical.utf8_text text
        let read := fun (g : Initial.Grammar Value) (d : Nat) =>
          driverNodeReply src (match name with
            | "heritage_element" => Initial.run g src d .heritage_element ctx pos
            | "heritage_clause" => Initial.run g src d .heritage_clause ctx pos
            | _ => Initial.run g src d .interface_declaration ctx pos)
        cases := cases.push (Json.mkObj [("name", .str s!"driverInterface{cases.size}.{ext}"),
          ("text", .str text), ("rule", .str name), ("pos", toJson pos),
          ("pending", .str pending), ("code", toJson code),
          ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64),
          ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverTypeReferenceCases : IO (Array Json) := do
  let ordinary := ["F", "A.B.class", "number.member", "n\\u0075mber.\\u0069f", "A.< >",
      "A.π /*x*/ . /*y*/ <number>", "F<boolean, string,>", "F<number[] | string>",
      "A.B< (number), false >"].map (·, 0, "") ++
    [("F<T>", 0, ""), ("A.<T>", 0, ""), ("F\n<number>", 0, "line"),
      ("(number)", 0, "miss"), ("F.#x", 1003, ""), ("F.(", 1003, ""), ("F<if>", 1005, ""),
      ("F<number", 1005, ""), ("F<,>", 1110, ""), ("F. /*", 1010, "")]
  let probes := [("F.", 0, "dot"), ("F< , number>", 0, "hole"), ("F<number", 0, "close"),
    ("A.B<string>", 0, "")]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    let before := "type F ="
    let pos := before.toUTF8.size
    for (context, ctx, inputs) in [("ordinary", root, ordinary), ("typeProbe", root.enter .typeProbe, probes)] do
      for (input, code, target) in inputs do
        let text := before ++ " /*🍐*/ " ++ input ++ (if input.endsWith "/*" then "" else ";")
        let src := Spec.Lexical.utf8_text text
        let read := fun (g : Initial.Grammar Value) (d : Nat) =>
          driverNodeReply src (Initial.run g src d .type_reference ctx pos)
            (some .typeReference) ctx.flags.typeProbe
        cases := cases.push (Json.mkObj [("name", .str s!"driverTypeReference{cases.size}.{ext}"),
          ("text", .str text), ("context", .str context), ("pos", toJson pos),
          ("input", .str input), ("code", toJson code), ("target", .str target),
          ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64),
          ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverNamespaceCases : IO (Array Json) := do
  let cases := ["namespace N {}", "namespace A. /*🍐*/ B.default {;}", "module M {}",
    "module A.B { debugger; }", "module 'm';", "module '*.css'", "module 'm'\n{ ; }",
    "global {}", "global\n{;}", "module '\\u{61}' {}", "namespace A.B.C {}"].map (·, 0) ++
    [("namespace 'm' {}", 1003), ("namespace A. /*🍐*/ {}", 1003), ("module M;", 1005)]
  let mut rows := #[]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let ctx := Initial.Context.forFile kind false
    for (text, code) in cases do
      let src := Spec.Lexical.utf8_text text
      let answer := Initial.run grammar src (ranks.fuel src) .module_declaration ctx 0
      let mut children := #[]
      let starts := match answer with
        | .hit _ _ tr => tr.marks.filter fun (m : Initial.Mark) =>
          [Rule.namespace_body, .ambient_module, .global_augmentation, .module_block].contains m.rule
        | .fail _ => []
      for m in starts do
        let read := fun (g : Initial.Grammar Value) (d : Nat) =>
          let call := Initial.run g src d
          let p := m.start
          match m.rule with
          | .namespace_body => call .namespace_body ctx p
          | .ambient_module => call .ambient_module ctx p
          | .global_augmentation => call .global_augmentation ctx p
          | _ => call .module_block ctx p
        children := children.push (Json.mkObj [("rule", .str m.rule.name), ("pos", toJson m.start),
          ("full", ← driverNodeReply src (read grammar (ranks.fuel src))),
          ("driver", ← driverNodeReply src (read (incremental driverRules) 64)),
          ("shallow", ← driverNodeReply src (read (incremental driverRules) 1))])
      let run := fun d => Initial.run (incremental driverRules) src d .module_declaration ctx 0
      rows := rows.push (Json.mkObj [("name", .str s!"driverNamespace{rows.size}.{ext}"),
        ("text", .str text), ("code", toJson code), ("pos", toJson 0), ("children", .arr children),
        ("full", ← driverNodeReply src answer (some .moduleDeclaration)),
        ("driver", ← driverNodeReply src (run 64)), ("shallow", ← driverNodeReply src (run 1))])
  return rows

private def driverEnumCases : IO (Array Json) := do
  let samples := ["enum E {}", "enum\nE { /*🍐*/ }", "enum E { A, B = 2, }",
    "enum E { [k], 1, 2n, 'quoted', if, def\\u0061ult = f(x), }",
    "enum E { [a + b] = x in y, X = 1 + 2 + 3 }", "enum E { A, /*🍐*/ #p }",
    "enum E { A = -1, B = ns.f(A) }"].map (·, 0) ++
    [("enum E { , }", 1132), ("enum E { A,, B }", 1132), ("enum {}", 1003),
      ("enum E { A B }", 1357), ("enum E { A = /*🍐*/ }", 1109), ("en\\u0075m E {}", 1260)]
  let mut cases := #[]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    let groups := [("", "", root, samples), ("", "", root.enter .typeProbe, [("enum E{ A=x as .Y, B }", 0)])] ++
      (if kind.ambient then [] else [("async function* f(){", "}", root.enter (.functionBody .asyncGenerator),
        [("enum E { await = yield, yield = await, [await] = f(yield) }", 0)])])
    for (before, after, ctx, inputs) in groups do
      for (input, code) in inputs do
        let text := before ++ input ++ after
        let src := Spec.Lexical.utf8_text text
        let pos := before.toUTF8.size
        let read := fun (g : Initial.Grammar Value) (d : Nat) =>
          Initial.run g src d .enum_declaration ctx pos
        let full := read grammar (ranks.fuel src)
        let reply := fun a => driverNodeReply src a none ctx.flags.typeProbe
        let starts : List Nat := match full with
          | .hit _ _ tr => (tr.marks.filter (·.rule == .enum_member)).map (·.start)
          | .fail _ => if code == 1109 then ["enum E {".toUTF8.size] else []
        let mut members := #[]
        for p in starts do
          let one := fun (g : Initial.Grammar Value) (d : Nat) =>
            reply (Initial.run g src d .enum_member (ctx.enter .type) p)
          members := members.push (Json.mkObj [("pos", toJson p),
            ("full", ← one grammar (ranks.fuel src)), ("driver", ← one (incremental driverRules) 64),
            ("shallow", ← one (incremental driverRules) 1)])
        cases := cases.push (Json.mkObj [("name", .str s!"driverEnum{cases.size}.{ext}"),
          ("text", .str text), ("code", toJson code), ("pos", toJson pos),
          ("probe", toJson ctx.flags.typeProbe), ("members", .arr members),
          ("full", ← reply full), ("driver", ← reply (read (incremental driverRules) 64)),
          ("shallow", ← reply (read (incremental driverRules) 1))])
  return cases

private def driverStatementCases : IO (Array Json) := do
  let groups : List (Rule × List (String × String × Nat)) :=
    [(.return_statement, ["return;", "return", "return /*🍐\n*/ x;", "return a, b;",
      "return x in y;", "return\n;"].map (·, "tree", 0) ++
      [("throw x;", "miss", 0), ("return /*", "early", 1010)]),
     (.throw_statement, ["throw e;", "throw e", "throw\nx;", "throw\n;", "throw /*\n*/ e;"].map
       (·, "tree", 0) ++ [("throw;", "late", 1109), ("return;", "miss", 0)]),
     (.expression_statement, ["x;", "x /*π*/ + y;", "x\ny;", "x in y;"].map (·, "tree", 0) ++
       ["label /*π*/ : x;", "label\n: ;", "class C{}", "function f(){}", "{}", "@d class C{}"].map
       (·, "miss", 0) ++ [("/*", "early", 1010)]),
     (.with_statement, [("with (x);", "tree", 0), ("with (x in y) ;", "tree", 0),
       ("with (x) debugger;", "tree", 0), ("x;", "miss", 0)]),
     (.labelled_statement, [("outer: ;", "tree", 0), ("outer\n: ;", "tree", 0),
       ("outer: break outer;", "tree", 0), ("x;", "childMiss", 0)]),
     (.if_statement, ["if (x);", "if (x in y) ; else ;", "if (x); /*π*/ else ;"].map
       (·, "tree", 0) ++ [("if (x) return;", "tree", 0),
       ("if(x);else throw x;", "tree", 0), ("if (x {}", "late", 1005),
       ("if (x) if (y) ; else ;", "tree", 0), ("x;", "miss", 0)])]
  let mut cases := #[]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let ctx := Initial.Context.forFile kind false
    for (rule, samples) in groups do
      for (input, outcome, code) in samples do
        let text := " /*🍐*/ " ++ input
        let src := Spec.Lexical.utf8_text text
        let read := fun (g : Initial.Grammar Value) (d : Nat) =>
          match rule with
          | .return_statement => driverNodeReply src (Initial.run g src d .return_statement ctx 0)
          | .throw_statement => driverNodeReply src (Initial.run g src d .throw_statement ctx 0)
          | .with_statement => driverNodeReply src (Initial.run g src d .with_statement ctx 0)
          | .labelled_statement => driverNodeReply src (Initial.run g src d .labelled_statement ctx 0)
          | .expression_statement => driverNodeReply src (Initial.run g src d .expression_statement ctx 0)
          | _ => driverNodeReply src (Initial.run g src d .if_statement ctx 0)
        cases := cases.push (Json.mkObj [("name", .str s!"driverStatement{cases.size}.{ext}"),
          ("text", .str text), ("pos", toJson 0), ("rule", .str rule.name),
          ("outcome", .str outcome), ("code", toJson code), ("full", ← read grammar (ranks.fuel src)),
          ("driver", ← read (incremental driverRules) 64), ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverLoopCases : IO (Array Json) := do
  let declarations := ["let of xs);", "let of of xs);", "var a,b in xs);", "const x of xs);",
    "using x of xs);", "using of=0;;);", "using of: T;;);", "using of;;);", "await using x of values);"]
  let exprs := ["using of xs);", "k in xs);", "p ? a in b : c;;);", "k = (a in b); k; k++);"]
  let loops := ["for (;;);", "for await (const [k,v] of xs);", "for (k in a, b);",
    "for (let x=(a in b); x; x++);", "for (x = p ? a in b : c;;);", "for (x of items);"] ++
    (declarations ++ exprs).map ("for (" ++ ·)
  let groups : List (Rule × String × List (String × String × Nat)) :=
    [(.while_statement, "", ["while (p);", "while (x in y) ;"].map (·, "tree", 0) ++
      [("x;", "miss", 0), ("while x;", "early", 1005), ("while (x;", "late", 1005)]),
     (.do_statement, "", ["do ; while (p);", "do ; while (p)", "do ; while (p)x;",
       "do ; while (p)\nx;"].map (·, "tree", 0) ++
       [("while (x);", "miss", 0), ("do ; while (x;", "late", 1005)]),
     (.for_binding, "for (", declarations.map (·, "tree", 0) ++
       exprs.map (·, "miss", 0) ++ [("using\nx of xs);", "miss", 0), ("using of /*", "miss", 0)]),
     (.for_init, "for (", (declarations ++ exprs).map (·, "tree", 0) ++ [(";;);", "empty", 0)]),
     (.for_statement, "", loops.map (·, "tree", 0) ++ [("x;", "miss", 0),
       ("for await (x in y);", "late", 1005), ("for (x of a,b);", "late", 1005),
       ("for (let x!: T;;);", "late", 1005), ("for (x; y);", "late", 1005),
       ("for /*", "early", 1010)]),
     (.iteration_statement, "", ["while (p);", "do ; while (p);", "for (;;);"].map
       (·, "tree", 0) ++ [("x;", "empty", 0)])]
  let mut cases := #[]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let ctx := Initial.Context.forFile kind false
    for (rule, pre, samples) in groups do
      let pos := pre.toUTF8.size
      for (input, outcome, code) in samples do
        let text := pre ++ " /*🍐*/ " ++ input
        let src := Spec.Lexical.utf8_text text
        let read := fun (g : Initial.Grammar Value) (d : Nat) =>
          match rule with
          | .while_statement => driverNodeReply src (Initial.run g src d .while_statement ctx pos)
          | .do_statement => driverNodeReply src (Initial.run g src d .do_statement ctx pos)
          | .for_binding => driverNodeReply src (Initial.run g src d .for_binding ctx pos)
          | .for_init => driverNodeReply src (Initial.run g src d .for_init ctx pos)
          | .for_statement => driverNodeReply src (Initial.run g src d .for_statement ctx pos)
          | _ => driverNodeReply src (Initial.run g src d .iteration_statement ctx pos)
        cases := cases.push (Json.mkObj [("name", .str s!"driverLoop{cases.size}.{ext}"),
          ("text", .str text), ("pos", toJson pos), ("rule", .str rule.name),
          ("outcome", .str outcome), ("code", toJson code), ("full", ← read grammar (ranks.fuel src)),
          ("driver", ← read (incremental driverRules) 64), ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverControlCases : IO (Array Json) := do
  let groups : List (Rule × String × String × List String) :=
    [(.switch_statement, "", "", ["switch (x) {}", "switch (x in y) { case 1: ; default: break; }",
        "switch(x) { default: case 2: case 3: x++; }", "switch(x){case 0: class C{}}",
        "x;", "switch (x) ;", "switch /*"]),
     (.case_block, "switch (x)", "", ["{ /*π*/ }", "{ case x: default: ; }",
        "{ case 1: ; case 2: break; default: }", "{default: class C{}}"]),
     (.case_clause, "switch (x) {", " /*π*/ }", ["case x:", "case x in y: ;",
        "case x, y: throw z;", "case 1: class C{}"]),
     (.default_clause, "switch (x) {", " /*π*/ }", ["default:", "default: break;"]),
     (.try_statement, "", "", ["try {} catch {}", "try { throw x; } finally { ; }",
        "try {} catch (e: number) {} finally {}", "try { switch(x) {} } catch({x}) { throw x; }",
        "try {} catch {} finally {class C{}}", "try {} ;", "try {} catch {} /*", "x;"]),
     (.catch_clause, "try{}", "", ["catch {}", "catch(e) { throw e; }",
        "catch ({x}) {}", "catch(e: number) {}", "catch /*"]),
     (.finally_clause, "try{}", "", ["finally {}", "finally /*π*/ {\n ; }", "finally {class C{}}"])]
  let mut cases := #[]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let ctx := Initial.Context.forFile kind false
    for (rule, before, after, samples) in groups do
      let pos := before.toUTF8.size
      for input in samples do
        let text := before ++ " /*🍐*/ " ++ input ++ after
        let src := Spec.Lexical.utf8_text text
        let read := fun (g : Initial.Grammar Value) (d : Nat) =>
          match rule with
          | .case_clause => driverNodeReply src (Initial.run g src d .case_clause ctx pos)
          | .default_clause => driverNodeReply src (Initial.run g src d .default_clause ctx pos)
          | .case_block => driverNodeReply src (Initial.run g src d .case_block ctx pos)
          | .switch_statement => driverNodeReply src (Initial.run g src d .switch_statement ctx pos)
          | .catch_clause => driverNodeReply src (Initial.run g src d .catch_clause ctx pos)
          | .finally_clause => driverNodeReply src (Initial.run g src d .finally_clause ctx pos)
          | _ => driverNodeReply src (Initial.run g src d .try_statement ctx pos)
        cases := cases.push (Json.mkObj [("name", .str s!"driverControl{cases.size}.{ext}"),
          ("text", .str text), ("input", .str input), ("pos", toJson pos), ("rule", .str rule.name),
          ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64),
          ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverBlockCases : IO (Array Json) := do
  let mut cases := #[]
  let groups : List (Rule × List String) :=
    [(.block, ["{}", "{\n}", "{ /*π*/ ; /*🍐*/ }", "{; x++;}", "{\n if(x) y(); else z(); }",
      "{L: while(x) break L;}", "{debugger\nthrow x;}", "{; class C{}}", "x;", "{/*", "{} /*"]),
     (.file, ["", ";;", "let x=1; x++; /*π*/", "/*"]),
     (.statement_list, ["", "\n", ";;", " x++; if (y);", "let x=1; x++;", "class C{}"]),
     (.statement_list_item, [";", "debugger;", "L: ;", "if(x) return; else throw x;", "class C{}"]),
     (.statement, ["{}", "if(x){;}else ;", "with(x) debugger;", "return x;", "class C{}"]),
     (.declaration, ["class C{}", "interface I{}", "type T = number;", "enum E{}", "x;"])]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let ctx := Initial.Context.forFile kind false
    for (rule, inputs) in groups do
      let outer := " /*🍐*/ "
      for input in inputs do
        let inside := rule == .statement_list || rule == .statement_list_item ||
          (rule == .file && input == ";;")
        let before := if inside then outer ++ "{" else ""
        let pos := before.toUTF8.size
        let text := before ++ outer ++ input ++ (if inside then " /*π*/ }" else "")
        let src := Spec.Lexical.utf8_text text
        let read := fun (g : Initial.Grammar Value) (d : Nat) =>
          match rule with
          | .file => driverItemsReply src pos (Initial.run g src d .file ctx pos)
          | .statement_list => driverItemsReply src pos (Initial.run g src d .statement_list ctx pos)
          | .statement_list_item => driverNodeReply src (Initial.run g src d .statement_list_item ctx pos)
          | .statement => driverNodeReply src (Initial.run g src d .statement ctx pos)
          | .declaration => driverNodeReply src (Initial.run g src d .declaration ctx pos)
          | _ => driverNodeReply src (Initial.run g src d .block ctx pos)
        cases := cases.push (Json.mkObj [("name", .str s!"driverBlock{cases.size}.{ext}"),
          ("text", .str text), ("input", .str input), ("pos", toJson pos), ("rule", .str rule.name),
          ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64),
          ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverModuleCases : IO (Array Json) := do
  let accepted := fun (xs : List String) => xs.map (fun x => (x, "tree", false, 0))
  let groups : List (Rule × String × List (String × String × Bool × Nat)) :=
    [(.assert_clause, "import 'm'", accepted ["assert {};", "assert {type:'json',};"] ++
       [("with {};", "miss", true, 0), ("assert {k 1};", "error", false, 1005)]),
     (.module_attributes, "import 'm'", accepted ["with {};", "assert {type:'json'};",
        "\nwith {\n'x':1, x:f(y), #k:'a',};"] ++
       [(";", "miss", false, 0), ("with {x:};", "error", false, 1109),
        ("w\\u0069th {};", "error", true, 1260)]),
     (.module_specifier, "import X from", [("'🍐';", "tree", true, 0),
       ("source();", "tree", false, 0), (";", "miss", false, 0)]),
     (.external_module_reference, "import M =", accepted ["require('m');", "require(x, y);"] ++
       [("require.X;", "miss", true, 0), ("require '", "miss", true, 0),
        ("requ\\u0069re('m');", "error", true, 1260), ("require();", "error", false, 1109),
        ("require('m', x);", "error", false, 1005)]),
     (.module_reference, "import M =", accepted ["A;", "A. /*🍐*/ B.C;", "require.X;",
        "require('m');", "require(x,y);"] ++ [("A.<T>x;", "dot", false, 1005),
        ("A.class;", "error", false, 1359), ("A.#x;", "error", false, 1003),
        ("A.;", "error", false, 1003)]),
     (.import_equals_declaration, "", accepted ["import A = B;", "import A = B. /*🍐*/ C.D;",
        "import X = require.X;", "import M = require(x, y);", "import type from = require('m');",
        "import type = A;", "import defer = A.B;", "import type T = M.\\u0054;"] ++
       [("import('m');", "miss", true, 0), ("import.meta;", "miss", true, 0),
        ("import defer * as M from 'm';", "miss", true, 0), ("import T from 'm';", "miss", false, 0),
        ("import A, {X} from 'm';", "miss", false, 0), ("import X = A.<T>x;", "error", false, 1005),
        ("import X = require();", "error", false, 1109)]),
     (.import_declaration, "", accepted ["import 'm'", "import 'm'\nwith {type:'json'};",
        "import 'm' assert {}", "import X from source()", "import type from 'm';",
        "import type from from 'm';", "import t\\u0079pe /*🍐*/ T from 'm';",
        "import defer 'm';", "import defer from 'm';", "import defer * as ns from 'm';",
        "import type {X, type Y} from 'm';", "import {} from 'm';",
        "import X, {Y, Z as W,} from 'm' assert {type:'json'};"] ++
       [("import('m');", "miss", true, 0), ("import.meta;", "miss", true, 0),
        ("import X fr\\u006fm 'm';", "error", false, 1260),
        ("import * from 'm';", "error", false, 1005),
        ("import 'm' with {k:1;}", "error", false, 1005)]),
     (.export_declaration, "", accepted ["export {};", "export type {T};", "export {await};",
        "export {x, x as default, type T, type X as Y,};",
        "export {X} from 'm' with {type:'json', 'k':f(x)};", "export type {Y} from 'm' assert {k:'v'};",
        "export * from 'm';", "export type * from 'm';", "export * as ns from 'm';",
        "export type * as '🍐' from 'm';", "export * as #x from 'm' with {};"] ++
       [("export default x;", "miss", true, 0), ("export type Name = string;", "miss", true, 0),
        ("export t\\u0079pe {T};", "error", true, 1260), ("export *;", "error", false, 1005),
        ("export * as N;", "error", false, 1005), ("export {x as };", "error", false, 1003),
        ("export * from 'm' w\\u0069th {};", "error", false, 1260)]),
     (.export_default, "", accepted ["export default x;", "export default await load('m')",
        "export default x < y;"] ++ [("export = x;", "miss", true, 0),
        ("export default function f(){}", "miss", true, 0),
        ("export default async function f(){}", "miss", true, 0),
        ("export default abstract class C{}", "miss", true, 0),
        ("export default ;", "error", false, 1109)]),
     (.export_assignment, "", accepted ["export = x;", "export = f(x);", "export = x > y;",
        "export = x => {class C{}};"] ++
       [("export default x;", "miss", true, 0), ("export = ;", "error", false, 1109)])]
  let mut cases := #[]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let ctx := Initial.Context.forFile kind false
    for (rule, pre, samples) in groups do
      let pos := pre.toUTF8.size
      for (input, outcome, early, code) in samples do
        let text := pre ++ " /*🍐*/ " ++ input
        let src := Spec.Lexical.utf8_text text
        let read := fun (g : Initial.Grammar Value) (d : Nat) =>
          match rule with
          | .assert_clause => driverNodeReply src (Initial.run g src d .assert_clause ctx pos)
          | .module_attributes => driverNodeReply src (Initial.run g src d .module_attributes ctx pos)
          | .module_specifier => driverNodeReply src (Initial.run g src d .module_specifier ctx pos)
          | .external_module_reference =>
            driverNodeReply src (Initial.run g src d .external_module_reference ctx pos)
          | .module_reference =>
            let answer := Initial.run g src d .module_reference ctx pos
            if outcome == "dot" then driverCursorNode src answer else driverNodeReply src answer
          | .import_equals_declaration =>
            driverNodeReply src (Initial.run g src d .import_equals_declaration ctx pos)
          | .import_declaration => driverNodeReply src (Initial.run g src d .import_declaration ctx pos)
          | .export_declaration => driverNodeReply src (Initial.run g src d .export_declaration ctx pos)
          | .export_default => driverNodeReply src (Initial.run g src d .export_default ctx pos)
          | _ => driverNodeReply src (Initial.run g src d .export_assignment ctx pos)
        cases := cases.push (Json.mkObj [("name", .str s!"driverModule{cases.size}.{ext}"),
          ("text", .str text), ("pos", toJson pos), ("rule", .str rule.name),
          ("outcome", .str outcome), ("early", toJson early), ("code", toJson code),
          ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64),
          ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverTypeQueryCases : IO (Array Json) := do
  let ordinary := ["typeof f", "typeof f<>", "typeof A.B<string,>", "typeof A\n.<number>",
      "typeof this", "typeof if", "typeof #lead.class", "typeof t\\u0068is.\\u0069f",
      "typeof A /*🍐*/ . B /*π*/ <boolean>", "typeof g<typeof x, typeof Y.Z>"].map (·, 0, "") ++
    [("typeof f<T>", 0, ""), ("typeof f\n<number>", 0, "line"),
      ("typeof f << T", 0, "shift"), ("typeof import('m').X", 0, "miss"),
      ("number", 0, "miss"), ("typeof .X", 1003, "early"), ("typeof [1]", 1003, "early"),
      ("type\\u006ff A.B", 1260, "early"), ("typeof /*", 1010, "early"),
      ("typeof A.#y", 1003, ""), ("typeof A<,>", 1110, ""), ("typeof A<if>", 1005, "")]
  let probes := [("typeof", 0, "hole"), ("typeof  .X<number>", 0, "hole"),
    ("typeof  .<number>", 0, "hole"), ("typeof A.B<string>", 0, "")]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    let before := "type F ="
    let pos := before.toUTF8.size
    for (context, ctx, inputs) in [("ordinary", root, ordinary), ("typeProbe", root.enter .typeProbe, probes)] do
      for (input, code, target) in inputs do
        let text := before ++ " /*🍐*/ " ++ input ++ (if input.endsWith "/*" then "" else ";")
        let src := Spec.Lexical.utf8_text text
        let read := fun (g : Initial.Grammar Value) (d : Nat) =>
          driverNodeReply src (Initial.run g src d .type_query ctx pos) (some .typeQuery) ctx.flags.typeProbe
        cases := cases.push (Json.mkObj [("name", .str s!"driverTypeQuery{cases.size}.{ext}"),
          ("text", .str text), ("context", .str context), ("pos", toJson pos),
          ("input", .str input), ("code", toJson code), ("target", .str target),
          ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64),
          ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverTupleElementCases : IO (Array Json) := do
  let common := ["number?", "number | string?", "(number | string)?", "[true?, false]", "T?"].map
    (·, 0, "")
  let rest := [("...string[]", 0, ""), ("... /*π*/ T[]", 0, "")]
  let labels := ["π /*a*/ ? : number", "name: string?", "...rest: boolean[]",
      "label: ...number[]", "\\u{70}: string", "...rest: T[]"].map (·, 0, "")
  let labelHoles := [("x?:", 0, "hole"), ("...args:", 0, "hole")]
  let dots := [("...", 0, "hole")]
  let entries := [
    (Rule.tuple_element, common ++ rest ++ labels, labelHoles ++ dots),
    (.tuple_element_type, common ++ rest, dots),
    (.optional_type, common, [("number?", 0, "")]),
    (.rest_type, rest ++ [("number", 0, "miss")], dots),
    (.named_tuple_member, labels ++ [("number?", 0, "miss"), ("...x? /*", 1010, "")], labelHoles)]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    let before := "type F = ["
    let pos := before.toUTF8.size
    for (rule, ordinary, probes) in entries do
      for (context, ctx, inputs) in [("ordinary", root, ordinary ++ [("/*", 1010, "")]),
          ("typeProbe", root.enter .typeProbe, probes)] do
        for (input, code, target) in inputs do
          let text := before ++ " /*🍐*/ " ++ input ++ (if input.endsWith "/*" then "" else "];")
          let src := Spec.Lexical.utf8_text text
          let read := fun (g : Initial.Grammar Value) (d : Nat) =>
            let answer : Initial.Reply Node := match rule with
              | .tuple_element => Initial.run g src d .tuple_element ctx pos
              | .tuple_element_type => Initial.run g src d .tuple_element_type ctx pos
              | .optional_type => Initial.run g src d .optional_type ctx pos
              | .rest_type => Initial.run g src d .rest_type ctx pos
              | _ => Initial.run g src d .named_tuple_member ctx pos
            driverNodeReply src answer none ctx.flags.typeProbe
          cases := cases.push (Json.mkObj [("name", .str s!"driverTupleElement{cases.size}.{ext}"),
            ("text", .str text), ("context", .str context), ("pos", toJson pos), ("rule", .str rule.name),
            ("input", .str input), ("code", toJson code), ("target", .str target),
            ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64),
            ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverMappedPartCases : IO (Array Json) := do
  let constraints := ["K in T", "π in keyof A.B", "K in T[number]", "K in T | U"].map (·, 0) ++
    [("K in", 1110), ("K in /*", 1010)]
  let names := ["as K", "as string", "as A.B<T>", "as `get${K}`", ""].map (·, 0) ++
    [("as", 1110), ("as /*", 1010)]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for (rule, before, ordinary, probes) in [
        (Rule.mapped_type_parameter, "type F = { [", constraints, [("K in string", 0)]),
        (.remap, "type F = { [K in T", names, [("as K", 0), ("", 0)])] do
      let pos := before.toUTF8.size
      for (context, ctx, inputs) in [("ordinary", root, ordinary),
          ("typeProbe", root.enter .typeProbe, probes)] do
        for (input, code) in inputs do
          let text := before ++ " /*🍐*/ " ++ input ++ (if input.endsWith "/*" then "" else "]: number }")
          let src := Spec.Lexical.utf8_text text
          let read := fun (g : Initial.Grammar Value) (d : Nat) =>
            let answer : Initial.Reply Node := match rule with
              | .mapped_type_parameter => Initial.run g src d .mapped_type_parameter ctx pos
              | _ => Initial.run g src d .remap ctx pos
            driverNodeReply src answer none ctx.flags.typeProbe
          cases := cases.push (Json.mkObj [("name", .str s!"driverMappedPart{cases.size}.{ext}"),
            ("text", .str text), ("context", .str context), ("pos", toJson pos), ("rule", .str rule.name),
            ("input", .str input), ("code", toJson code), ("full", ← read grammar (ranks.fuel src)),
            ("driver", ← read (incremental driverRules) 64), ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverTypeMemberCases : IO (Array Json) := do
  let mut cases := #[]
  let singles := ["x?: T;", "readonly x: number", "readonly [k: string]: U;", "get π(): string,",
    "set π(v: string);", "m?<T>(x:T,):T;", "(): T;", "new(): T;", "x: T = y;", "[k]: T",
    "readonly [x=>{}]: T;"]
  let lists := ["", "/*", "x: T /*π\n*/ m():U", "x; readonly y: number, get z(): T; set z(v:T)"]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for rule in [Rule.type_member, .type_member_list] do
      let list := rule == .type_member_list
      let ordinary := (singles ++ if list then lists else [""]).map (·, 0) ++
        [("x:T y:U", 1005), ("x:", 1110)]
      let context := if ext == "d.ts" then "ambient" else "ordinary"
      let probe := if ext == "d.ts" then "ambientProbe" else "typeProbe"
      for (scope, ctx, inputs) in [(context, root, ordinary),
          (probe, root.enter .typeProbe, [("x?: T;", 0), ("readonly [k: string]: number", 0)])] do
        for (input, code) in inputs do
          let before := "type F = {"
          let pos := before.toUTF8.size
          let text := before ++ " /*🍐*/ " ++ input ++ (if input == "/*" then "" else " /*π*/ };")
          let src := Spec.Lexical.utf8_text text
          let read := fun (g : Initial.Grammar Value) (d : Nat) =>
            if list then driverItemsReply src pos (Initial.run g src d .type_member_list ctx pos)
            else driverNodeReply src (Initial.run g src d .type_member ctx pos)
          cases := cases.push (Json.mkObj [("name", .str s!"driverTypeMember{cases.size}.{ext}"),
            ("text", .str text), ("context", .str scope), ("pos", toJson pos), ("rule", .str rule.name),
            ("input", .str input), ("code", toJson code), ("full", ← read grammar (ranks.fuel src)),
            ("driver", ← read (incremental driverRules) 64), ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverPrimaryTypeCases : IO (Array Json) := do
  let groups := ["(T)", "((T))", "(A | B)", "( /*π*/ () => T )"].map (·, 0, "") ++
    [("(T", 1005, ""), ("(/*", 1010, ""), ("(number)", 0, "")]
  let tuples := ["[]", "[ /*π*/ ]", "[-1n]", "[number, boolean?, ...string[]]",
      "[π?: number, ...rest: string[],]", "[T]", "[(T)]", "[x?: T, ...rest: U[],]"].map (·, 0, "") ++
    [("[ /*π*/ ,T]", 1110, ""), ("[T,,U]", 1110, ""),
     ("[number,,string]", 1110, ""), ("[/*", 1010, "")]
  let tupleProbes := ["[ , ]", "[ , /*π*/ , ]", "[ , ,", "[ , T]", "[ , number]"].map (·, 0, "")
  let mapped := ["{ [K in T] }", "{ readonly [K in keyof T]?: T[K] }",
    "{ +readonly [π in T]-?: U }", "{ - /*π*/ readonly [K in T as K]+?: V }"].map
      (·, 0, "") ++
    [("{ +readonly /*π*/ ]", 1005, ""), ("{ -readonly /*", 1010, ""),
     ("{ [K in ]:T }", 1110, ""), ("{ [K in T as ]:T }", 1110, "")]
  let objects := ["{}", "{ /*π*/ }", "{ x:T; y?: U }", "{ readonly [k: string]: T }"].map
      (·, 0, "") ++ [("{x:}", 1110, ""), ("{ /*", 1010, "")]
  let atoms := ["any", "unknown", "string", "number", "bigint", "symbol", "boolean", "undefined",
    "never", "object", "void", "true", "false", "null", "0x1f", "12n", "- /*π*/ 1", "-2n",
    "'🍐'", "`π`"].map (·, 0, "") ++
    ["this", "this is number", "asserts x", "asserts this is string"].map (·, 0, "") ++
    ["typeof f", "typeof f<number>", "typeof A.B<string>"].map (·, 0, "") ++
    ["typeof import('m').X", "import('m').X", "*"].map (·, 0, "") ++
    ["this is T", "T", "number.member", "asserts x is T",
      "F<number>", "A.<T>", "A.B.π", "F<G<T>>", "?number", "!keyof<number>", "function"].map
      (·, 0, "") ++
    [("`a${T}b`", 0, ""), ("n\\u0075mber", 1260, "")]
  let lexical := [("/*", 1010, "")]
  let look := ["/*", "{ /*", "{+ /*", "{ readonly [ /*", "{ [K /*"].map (·, 0, "look")
  let entries := [
    (Rule.parenthesized_type, groups ++ lexical ++ [("[]", 0, "miss")], [("(T)", 0, "")]),
    (.tuple_type, tuples ++ lexical ++ [("{}", 0, "miss")], tupleProbes),
    (.mapped_type, mapped ++ look ++ [("{}", 0, "miss"), ("{ readonly [k: string]: T }", 0, "miss")],
      [("{ +readonly [π in T]-?: U }", 0, "")]),
    (.type_literal, objects ++ lexical ++ [("[]", 0, "miss")], [("{}", 0, "")]),
    (.primary_type, atoms ++ groups ++ tuples ++ mapped ++ objects ++ lexical,
      tupleProbes ++ [("n\\u0075mber", 0, ""), ("number.member", 0, "")])]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for (rule, ordinary, probes) in entries do
      for (context, ctx, inputs) in [("ordinary", root, ordinary), ("typeProbe", root.enter .typeProbe, probes)] do
        let before := "type F ="
        let pos := before.toUTF8.size
        for (input, code, target) in inputs do
          let after := if input.endsWith "/*" then "" else if input.endsWith "," then " /*π*/ >>=" else ";"
          let text := before ++ " /*🍐*/ " ++ input ++ after
          let src := Spec.Lexical.utf8_text text
          let read := fun (g : Initial.Grammar Value) (d : Nat) =>
            let answer : Initial.Reply Node := match rule with
              | .parenthesized_type => Initial.run g src d .parenthesized_type ctx pos
              | .tuple_type => Initial.run g src d .tuple_type ctx pos
              | .mapped_type => Initial.run g src d .mapped_type ctx pos
              | .type_literal => Initial.run g src d .type_literal ctx pos
              | _ => Initial.run g src d .primary_type ctx pos
            driverNodeReply src answer none ctx.flags.typeProbe
          cases := cases.push (Json.mkObj [("name", .str s!"driverPrimaryType{cases.size}.{ext}"),
            ("text", .str text), ("context", .str context), ("pos", toJson pos), ("rule", .str rule.name),
            ("input", .str input), ("code", toJson code), ("target", .str target),
            ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64),
            ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverRecoveredPrimary (src : Source) (answer : Initial.Reply Node) : IO Json := do
  match answer with
  | .fail why => driverNodeReply src (.fail why)
  | .hit n stop tr =>
    let tree ← treeJsonAt src (fun _ => false) false true n
    let trace := tr.tokens.map fun t => (t.goal.name, t.row)
    return Json.mkObj [("tree", .arr #[tree, toJson stop]), ("trace", toJson trace),
      ("marks", toJson (tr.marks.map markJson))]

private def driverPrimaryRecoveryCases : IO (Array Json) := do
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let ctx := (Initial.Context.forFile kind false).enter .typeProbe
    let before := "type F ="
    let pos := before.toUTF8.size
    for input in [".", ".x", ".π.𐐀", ". x<number>", "<number>", ".<string>"] do
      let text := before ++ " /*🍐*/ " ++ input ++ ";"
      let src := Spec.Lexical.utf8_text text
      let read := fun (g : Initial.Grammar Value) (d : Nat) =>
        driverRecoveredPrimary src (Initial.run g src d .primary_type ctx pos)
      cases := cases.push (Json.mkObj [("name", .str s!"driverPrimaryRecovery{cases.size}.{ext}"),
        ("text", .str text), ("pos", toJson pos), ("input", .str input),
        ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64),
        ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverCursorWrapperCases : IO (Array Json) := do
  let entries : List (Rule × String × String) := [
    (.optional_type, "", ""), (.rest_type, " ...", ""), (.tuple_element_type, " ...", ""),
    (.tuple_element, " name:", ""), (.named_tuple_member, " ...xs:", ""),
    (.annotation, " :", ""), (.signature_return, " =>", ""),
    (.return_annotation, " : x is", ""), (.type_or_predicate, "", ""),
    (.type_or_predicate, " x is", ""), (.type_predicate, " this is", ""),
    (.asserts_predicate, " asserts x is", ""), (.function_type, " () =>", ""),
    (.constructor_type, " abstract new () =>", ""), (.parenthesized_type, " (", ")"),
    (.mapped_type_parameter, " K in", ""), (.remap, " as", ""),
    (.tuple_type, " [x:", ", number]"), (.tuple_type, " [...", " number]")]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let ctx := (Initial.Context.forFile kind false).enter .typeProbe
    let before := "type F ="
    let pos := before.toUTF8.size
    for (rule, pre, tail) in entries do
      let text := before ++ pre ++ " /*🍐*/ .Y" ++ tail ++ ";"
      let src := Spec.Lexical.utf8_text text
      let read := fun (g : Initial.Grammar Value) (d : Nat) =>
        let answer : Initial.Reply Node := match rule with
          | .optional_type => Initial.run g src d .optional_type ctx pos
          | .rest_type => Initial.run g src d .rest_type ctx pos
          | .tuple_element_type => Initial.run g src d .tuple_element_type ctx pos
          | .tuple_element => Initial.run g src d .tuple_element ctx pos
          | .named_tuple_member => Initial.run g src d .named_tuple_member ctx pos
          | .annotation => Initial.run g src d .annotation ctx pos
          | .signature_return => Initial.run g src d .signature_return ctx pos
          | .return_annotation => Initial.run g src d .return_annotation ctx pos
          | .type_or_predicate => Initial.run g src d .type_or_predicate ctx pos
          | .type_predicate => Initial.run g src d .type_predicate ctx pos
          | .asserts_predicate => Initial.run g src d .asserts_predicate ctx pos
          | .function_type => Initial.run g src d .function_type ctx pos
          | .constructor_type => Initial.run g src d .constructor_type ctx pos
          | .parenthesized_type => Initial.run g src d .parenthesized_type ctx pos
          | .mapped_type_parameter => Initial.run g src d .mapped_type_parameter ctx pos
          | .remap => Initial.run g src d .remap ctx pos
          | _ => Initial.run g src d .tuple_type ctx pos
        if tail.isEmpty && rule != .mapped_type_parameter then driverRecoveredPrimary src answer
        else driverNodeReply src answer none true
      cases := cases.push (Json.mkObj [("name", .str s!"driverCursorWrapper{cases.size}.{ext}"),
        ("text", .str text), ("pos", toJson pos), ("rule", .str rule.name),
        ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64)])
  return cases

private def driverTypeSeriesCases : IO (Array Json) := do
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for (rule, op, fnCode) in [(Rule.intersection_type, "&", 1387), (.union_type, "|", 1385)] do
      let head := "number " ++ op
      let mixed := if rule == .union_type then
          ["number[] | string & boolean", "| & number | string", "number & true | null & void"]
        else ["& []", "keyof number & readonly string[]"]
      let ordinary := (["number", op ++ " number", head ++ " string",
          op ++ " true " ++ op ++ " /*π*/ false " ++ op ++ " void"] ++ mixed).map (·, 0, "") ++
        [(head ++ " T", 0, ""), (head ++ " (T)", 0, ""),
         (head ++ " [T]", 0, ""), (head ++ " [number?]", 0, ""),
         (head ++ " /*π*/ () => string", fnCode, ""),
         (op ++ " new () => boolean", fnCode + 1, ""), ("/*", 1010, ""),
         (head ++ " /*", 1010, ""), (op ++ " /*", 1010, "")]
      let probes := [(op ++ " number", 0, ""), (op, 0, "hole"),
        (op ++ " /*π*/ " ++ op, 0, "split"), (op ++ " () =>", 0, "call"),
        (op ++ " new () =>", 0, "call")] ++
        (if rule == .intersection_type then [(op, 0, "bar")] else [("| & number", 0, "")])
      for (context, ctx, inputs) in [("ordinary", root, ordinary), ("typeProbe", root.enter .typeProbe, probes)] do
        let before := "type F ="
        let pos := before.toUTF8.size
        for (input, code, target) in inputs do
          let after := if input.endsWith "/*" then "" else if target == "bar" then " /*π*/ |"
            else if target == "split" then " /*π*/ >>="
            else if target == "hole" || target == "call" then " /*π*/ ," else ";"
          let text := before ++ " /*🍐*/ " ++ input ++ after
          let src := Spec.Lexical.utf8_text text
          let read := fun (g : Initial.Grammar Value) (d : Nat) =>
            if rule == .union_type then driverNodeReply src (Initial.run g src d .union_type ctx pos)
              none ctx.flags.typeProbe
            else driverNodeReply src (Initial.run g src d .intersection_type ctx pos) none ctx.flags.typeProbe
          cases := cases.push (Json.mkObj [("name", .str s!"driverTypeSeries{cases.size}.{ext}"),
            ("text", .str text), ("context", .str context), ("pos", toJson pos), ("rule", .str rule.name),
            ("input", .str input), ("code", toJson code), ("target", .str target),
            ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64),
            ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverParameterListCases : IO (Array Json) := do
  let valid := ["x => x", "()", "( /*π*/ )", "(x,)", "(this, x?, ...args,)", "([x,,y] = a, {z: w})",
    "(@d[x]?, public readonly y, ...args)", "(static export @d readonly static, @d export @e readonly x)",
    "(export @d readonly static protected x, 𐐀 /*🍐*/ , /*π*/ )"]
  let errors := [("(,x)", 1138), ("(x, /*π*/ ,)", 1138), ("(x y)", 1005), ("(if)", 1390),
    ("(x, ...#p)", 18009), ("(x, ...)", 1003), ("(x, public this)", 1433), ("(x = )", 1109),
    ("/*", 1010), ("(x, /*", 1010)]
  let additional := ["(x, y?: T, z)", "(x, @d?.[y] z)", "(x, y = z => {class C{}})"]
  let stalled := ["void", "null", "typeof", "new", "true", "false", "import", "|", "&",
    "'s'", "12", "34n", "*", "!", "`a`", "`a${", "<"]
  let probes := ["(", "(if)", "(x, /*π*/ ]", "(x y)", "(?, x, ? : =, y,)", "(x, ?,)",
    "(const?, default, export?, in,)", "(@d?, x)", "(@d readonly 1)", "(void, x)", "(x, !)",
    "(... /*π*/ ? : =)", "(public this)"] ++ stalled.map (fun s => "(" ++ s ++ ")")
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for (fn, context, head) in functions do
      let params := root.enter (.parameters fn)
      let common := [("(x = await +y, z = yield +w)", 0)]
      let standard := if context == "ordinary" then
        common ++ valid.map (·, 0) ++ errors ++ additional.map (·, 0) else common
      let extra := if context == "ordinary" then [
          ("typeProbe", params.enter .typeProbe, probes.map (·, 0) ++ [("(x, ? /*", 1010)]),
          ("ordinaryOuterAwait", (root.enter (.functionBody .asyncFunction)).enter (.parameters fn),
            [("(@d public x, y = await +z)", 0), ("(x, @await y)", 1109)])]
        else []
      for (label, ctx, inputs) in (context, params, standard) :: extra do
        for (input, code) in inputs do
          let nested := label == "ordinaryOuterAwait"
          let before := if input == "x => x" then "const f ="
            else (if nested then "async function outer(){" else "") ++ head ++ " f"
          let pos := before.toUTF8.size
          let after := if code == 1010 || ctx.flags.typeProbe then "" else if nested then ";}" else ";"
          let text := before ++ " /*🍐*/ " ++ input ++ after
          let src := Spec.Lexical.utf8_text text
          let read := fun (g : Initial.Grammar Value) (d : Nat) =>
            driverDelimitedReply src (Initial.run g src d .parameter_list ctx pos) ctx.flags.typeProbe
          let headAt := fun d => driverDelimitedReply src
            (Initial.run (incremental driverRules) src d .parenthesized_head ctx pos) ctx.flags.typeProbe
          cases := cases.push (Json.mkObj [("name", .str s!"driverParameterList{cases.size}.{ext}"),
            ("text", .str text), ("context", .str label), ("pos", toJson pos), ("input", .str input),
            ("code", toJson code), ("full", ← read grammar (ranks.fuel src)),
            ("head", ← headAt 64), ("headShallow", ← headAt 1),
            ("driver", ← read (incremental driverRules) 64), ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverArrowCases : IO (Array Json) := do
  let valid := ["() => 0", "(x) => x", "(x, y,) => y", "(x?) => x", "(...xs) => xs",
    "(x = y => y) => x", "([x,,y], {z: w}) => y", "(x)\n=> x", "async /*π*/ (x) => await x",
    "(x) => async (y) => await y", "async () => (x) => x", "(x) => ((x))",
    "(x: T) => x", "(x): T => x", "(x): x is T => x", "(x) => {}", "async (x) => {}",
    "(x) => {class C{}}", "(x = y => {class C{}}) => x", "<T,>(x:T) => x", "async <T,>(x:T) => x",
    "<T, in U, out V,>(x, y) => y", "<T extends +1>(x) => x", "<T = U>() => 0",
    "<T extends A<B>, U = T>(x) => x", "<T,>(x): U => x", "async <T,>() => {}",
    "<T,>(x) => <U,>(y) => x"]
  let rollback := ["(x)", "(x = y)", "(x, y)", "((x))", "([x])", "(x ? y : z)",
    "async(x)", "async /*π\n*/ (x)", "((x) => x)", "async<T>(x)"]
  let errors := [("(x) =>", 1109), ("(x: T)", 1005), ("async () => /*", 1010),
    ("<T,>(x) =>", 1109)]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    for (fn, context, head) in functions do
      let ctx := (Initial.Context.forFile kind false).enter (.functionBody fn)
      let before := head ++ " f(){return"
      let pos := before.toUTF8.size
      let common := ["(x) => yield + x", "async (x) => await x", "<T,>(x) => x",
        "async /*π*/ <const 𐐀,>(x) => await x"]
      let ts := if ext == "ts" then ["<T>(x) => x", "async <T>(x) => x", "<T>x"] else []
      let inputs := if fn == .ordinary then common ++ valid ++ rollback ++ ts else common
      for (input, code) in inputs.map (·, 0) ++ (if fn == .ordinary then errors else []) do
        let text := before ++ " /*🍐*/ " ++ input ++ (if code == 1010 then "" else ";}")
        let src := Spec.Lexical.utf8_text text
        let read := fun (g : Initial.Grammar Value) (d : Nat) =>
          driverNodeReply src (Initial.run g src d .arrow_function ctx pos) (some .arrowFunction)
        cases := cases.push (Json.mkObj [("name", .str s!"driverArrow{cases.size}.{ext}"),
          ("text", .str text), ("context", .str context), ("pos", toJson pos), ("code", toJson code),
          ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64),
          ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def commaInputs (call generator : Bool) : List (String × Nat) :=
  let plain := if call then ["()", "( /*π*/ )", "(x)", "((x))", "(π,...xs,)", "(...yield)", "(yield, obj.x)"]
    else ["{}", "{ /*π*/ }", "{x}", "{x = y}", "{[key]: v}", "{get x(){}}", "{set x(v){}}",
      "{m(){}}", "{get(){}}", "{set(){}}", "{*g(){}}", "{async f(){}}", "{async *[k](){}}",
      "{m<T>(x:T):T{return x}}", "{get [k](){return 1}}", "{set [k](v:number){}}",
      "{get: 1}", "{'π':x}", "{...xs}", "{...(x)}", "{...yield}", "{\n π: obj.x, ...xs,}"]
  let nested := if call then ["(yield)", "(yield,)", "(yield, ...yield /*π*/ )", "(...yield* yield, yield yield)",
      "(yield, yield yield yield yield)", "(yield, ...yield x)", "(" ++ deepOperand ++ ")"]
    else ["{...yield,}", "{\n ...yield /*π*/ , ...yield* yield /*🍐*/ }", "{...yield yield}",
      "{...yield, x}", "{...yield, ...obj.x}", "{...yield yield yield yield}", "{..." ++ deepOperand ++ "}"]
  let errors := if call then [("( /*", 1010), ("(... /*", 1010), ("(...)", 1109)]
    else [("{ /*", 1010), ("{... /*", 1010), ("{...}", 1109), ("{ /*π*/ @d m(){}}", 1136)]
  let late := if call then [("(yield, /*", 1010), ("(yield", 1005)]
    else [("{...yield, /*", 1010), ("{...yield", 1005), ("{...yield, /*π*/ @d x:1}", 1136)]
  ("+x" :: (plain ++ (if generator then nested else []))).map (·, 0) ++
    [("/*", 1010)] ++ errors ++ (if generator then late else [])

private def driverClassElementCases : IO (Array Json) := do
  let values := [";", "static {}", "static /*π\n*/ {}", "static() {}", "static x = 1;",
    "get [k](){return 1}", "set [k](v:number){}", "constructor(public x:T){}",
    "'constr\\u0075ctor'(){}", "'constructor'<T>(){}", "['constructor'](){}",
    "async *f<T>(x:T){yield x}", "[k:T]:U;", "[k]!:T;", "accessor #x:T;",
    "@d accessor #v = 1;", "declare x:T;", "declare m():T;", "#y? : T;",
    "x = 0", "π?:number;", "x!\n: number;", "readonly value;", "public static *g(){}"]
  let misses := ["", "/* π */"]
  let errors := [("x:T\n()", 1441), ("x y", 1434), ("x @d y", 1436)]
  let inputs := values.map (·, "tree", 0) ++ misses.map (·, "miss", 0) ++
    errors.map (fun (t, c) => (t, "error", c))
  let mut cases := #[]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let ctx := (Initial.Context.forFile kind false).enter (.classBody false)
    let pre := "class C {"
    let pos := pre.toUTF8.size
    for (input, outcome, code) in inputs do
      let text := pre ++ " /*🍐*/ " ++ input ++ " }"
      let src := Spec.Lexical.utf8_text text
      let read := fun (g : Initial.Grammar Value) (d : Nat) =>
        driverNodeReply src (Initial.run g src d .class_element ctx pos)
      let mut children := #[]
      if outcome == "tree" then
        for rule in [Rule.static_block, .constructor_declaration, .property_declaration, .auto_accessor] do
          let one := fun (g : Initial.Grammar Value) (d : Nat) =>
            let call := Initial.run g src d
            driverNodeReply src (if rule == .static_block then call .static_block ctx pos
              else if rule == .constructor_declaration then call .constructor_declaration ctx pos
              else if rule == .property_declaration then call .property_declaration ctx pos
              else call .auto_accessor ctx pos)
          children := children.push (Json.mkObj [("rule", .str rule.name), ("pos", toJson pos),
            ("full", ← one grammar (ranks.fuel src)), ("driver", ← one (incremental driverRules) 64)])
      cases := cases.push (Json.mkObj [("name", .str s!"driverClassElement{cases.size}.{ext}"),
        ("text", .str text), ("pos", toJson pos), ("children", .arr children),
        ("outcome", .str outcome), ("code", toJson code), ("full", ← read grammar (ranks.fuel src)),
        ("driver", ← read (incremental driverRules) 64), ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverCommaCases : IO (Array Json) := do
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    for (fn, context, head) in functions do
      let ctx := (Initial.Context.forFile kind false).enter (.functionBody fn)
      for call in [false, true] do
        let before := head ++ " f(){return" ++ (if call then " g" else "")
        let pos := before.toUTF8.size
        let opening := before ++ " /*🍐*/ "
        for (input, code) in commaInputs call ctx.flags.yieldContext do
          let text := opening ++ input ++ (if code == 1010 || code == 1005 then "" else ";}")
          let src := Spec.Lexical.utf8_text text
          let read := fun (g : Initial.Grammar Value) (d : Nat) =>
            if call then driverDelimitedReply src (Initial.run g src d .arguments ctx pos)
            else driverNodeReply src (Initial.run g src d .object_literal ctx pos) (some .objectLiteralExpression)
          let p := opening.toUTF8.size + 1
          let items ← if input.startsWith "{" && code != 1005 then do
            let list := fun (g : Initial.Grammar Value) (d : Nat) =>
              driverItemsReply src p (Initial.run g src d .property_list ctx p)
            pure (Json.mkObj [("pos", toJson p), ("full", ← list grammar (ranks.fuel src)),
              ("driver", ← list (incremental driverRules) 64)])
          else pure Json.null
          let property ← if input.startsWith "{" && (code == 0 || code == 1109 || input == "{ /*") then do
            let one := fun (g : Initial.Grammar Value) (d : Nat) =>
              driverNodeReply src (Initial.run g src d .property ctx p)
            pure (Json.mkObj [("pos", toJson p), ("full", ← one grammar (ranks.fuel src)),
              ("driver", ← one (incremental driverRules) 64), ("shallow", ← one (incremental driverRules) 1)])
          else pure Json.null
          let mut members := #[]
          if input.startsWith "{" && code == 0 then
            for rule in [Rule.get_accessor, .set_accessor, .method_declaration] do
              let readMember := fun (g : Initial.Grammar Value) (d : Nat) =>
                let run := Initial.run g src d
                driverNodeReply src (if rule == .get_accessor then run .get_accessor ctx p
                  else if rule == .set_accessor then run .set_accessor ctx p
                  else run .method_declaration ctx p)
              members := members.push (Json.mkObj [("rule", .str rule.name), ("pos", toJson p),
                ("full", ← readMember grammar (ranks.fuel src)),
                ("driver", ← readMember (incremental driverRules) 64)])
          cases := cases.push (Json.mkObj [("name", .str s!"driverComma{cases.size}.{ext}"),
            ("members", .arr members),
            ("text", .str text), ("context", .str context), ("pos", toJson pos), ("code", toJson code),
            ("call", .bool call), ("items", items), ("property", property), ("full", ← read grammar (ranks.fuel src)),
            ("driver", ← read (incremental driverRules) 64)])
  return cases

private def driverAccessReply (src : Source) (answer : Initial.Reply Node) : IO Json := do
  match answer with
  | .fail why => driverNodeReply src (.fail why)
  | .hit value stop tr =>
    unless decide (value.span.stop < stop) do throw (IO.userError "Missing element closing bracket")
    let trace := tr.tokens.map fun t => (t.goal.name, t.row)
    return Json.mkObj [("tree", .arr #[← treeJson src value, toJson stop]),
      ("trace", toJson trace), ("marks", toJson (tr.marks.map markJson))]

private def driverAccessCases : IO (Array Json) := do
  let common := [".x", "[x]", "[(x)]", "[ /*π*/ obj.value ]", "[π in xs]", "[x,y]", "[yield]"]
  let nested := ["[yield /*🍐*/ ]", "[yield, /*π*/ yield* yield]", "[yield, obj.x]",
    "[yield yield yield yield]", "[" ++ deepOperand ++ "]"]
  let errors := [("/*", 1010), ("[ /*", 1010), ("[", 1109), ("[]", 1011), ("[ /*π*/ ]", 1011)]
  let late := [("[yield, /*", 1010), ("[yield /*π*/ )", 1005), ("[yield /*π*/ ", 1005)]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    for (fn, context, head) in functions do
      let ctx := (Initial.Context.forFile kind false).enter (.functionBody fn)
      let before := head ++ " f(){return g"
      let pos := before.toUTF8.size
      let valid := common ++ (if ctx.flags.yieldContext then nested else [])
      let bad := errors ++ (if ctx.flags.yieldContext then late else [])
      for (input, code) in valid.map (·, 0) ++ bad do
        let eof := code == 1010 || code == 1109 || code == 1005
        let text := before ++ " /*🍐*/ " ++ input ++ (if eof then "" else ";}")
        let src := Spec.Lexical.utf8_text text
        let read := fun (g : Initial.Grammar Value) (d : Nat) (c : Initial.Context) =>
          driverAccessReply src (Initial.run g src d .element_access c pos)
        cases := cases.push (Json.mkObj [("name", .str s!"driverAccess{cases.size}.{ext}"),
          ("text", .str text), ("context", .str context), ("pos", toJson pos), ("code", toJson code),
          ("input", .str input), ("full", ← read grammar (ranks.fuel src) ctx),
          ("driver", ← read (incremental driverRules) 64 ctx),
          ("noIn", ← read (incremental driverRules) 64 (ctx.enter .disallowIn)),
          ("shallow", ← read (incremental driverRules) 1 ctx)])
  return cases

private def driverAngleCases : IO (Array Json) := do
  let lists := ["<>", "<number>", "< /*π*/ number, string,>", "<(-1), true | false>",
    "<T>", "< /*π*/ π, T,>", "<F<π>>", "<<T>()=>U>", "<<T>()=>number>", "<,>", "<, /*π*/ ,>"]
  let errors := ["/*", "< /*", "<, /*", "<, /*π*/ , /*"]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for (context, ctx) in [("ordinary", root), ("typeProbe", root.enter .typeProbe)] do
      let before := "type A = F<"
      let pos := before.toUTF8.size
      for input in ["number", "(-1)", "-2", "string | number", "T", ">", ",", "/*"] do
        let text := before ++ " /*🍐*/ " ++ input ++ (if input == ">" || input == "/*" then "" else ">;")
        let src := Spec.Lexical.utf8_text text
        let read := fun (g : Initial.Grammar Value) (d : Nat) =>
          driverNodeReply src (Initial.run g src d .type_argument ctx pos) none ctx.flags.typeProbe
        cases := cases.push (Json.mkObj [("name", .str s!"driverAngle{cases.size}.{ext}"),
          ("text", .str text), ("context", .str context), ("pos", toJson pos), ("input", .str input),
          ("rule", .str "type_argument"), ("full", ← read grammar (ranks.fuel src)),
          ("driver", ← read (incremental driverRules) 64), ("shallow", ← read (incremental driverRules) 1)])
      for rule in [Rule.type_arguments, .type_arguments_in_expression] do
        let expr := rule == .type_arguments_in_expression
        let before := if expr then "f" else "type A = F"
        let pos := before.toUTF8.size
        let suffix := if expr then "(x);" else ";"
        let other := if expr then ["<=x;", "<<=x;", "<T>+x;", "<number>+x;", "<number>`ok`;",
          "<number> * n;", "<number>\nx;", "<number>;", "<number> /*"] else ["<number ;"]
        for input in [";"] ++ lists.map (· ++ suffix) ++ errors ++ other do
          let text := before ++ " /*🍐*/ " ++ input
          let src := Spec.Lexical.utf8_text text
          let read := fun (g : Initial.Grammar Value) (d : Nat) =>
            let run := Initial.run g src d
            driverDelimitedReply src (if expr then run .type_arguments_in_expression ctx pos
              else run .type_arguments ctx pos) ctx.flags.typeProbe
          cases := cases.push (Json.mkObj [("name", .str s!"driverAngle{cases.size}.{ext}"),
            ("text", .str text), ("context", .str context), ("pos", toJson pos), ("input", .str input),
            ("rule", .str rule.name), ("full", ← read grammar (ranks.fuel src)),
            ("driver", ← read (incremental driverRules) 64), ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverStepJson (src : Source) (s : Suffix) : IO Json := do
  let values := fun (xs : Items Node) => itemsJson xs fun n _ => treeJson src n
  let entry := fun (kind : String) (types payload : Json) =>
    Json.arr #[.str kind, types, payload, toJson s.stop]
  match s.access with
  | .property n => return entry "property" .null (← treeJson src n)
  | .element n => return entry "element" .null (← treeJson src n)
  | .call args => return entry "call" .null (← values args)
  | .tagged tpl => return entry "tagged" .null (← treeJson src tpl)
  | .genericCall types args => return entry "call" (← values types) (← values args)
  | .genericTagged types tpl => return entry "tagged" (← values types) (← treeJson src tpl)
  | .nonNull => return entry "nonNull" .null .null
  | .instantiation _ => throw (IO.userError "Unexpected instantiation in optional chain")

private def driverOptionalReply {α : Type} (src : Source) (answer : Initial.Reply α)
    (project : α → Nat → IO Json) : IO Json := do
  match answer with
  | .fail why => driverNodeReply src (.fail why)
  | .hit value stop tr =>
    let trace := tr.tokens.map fun t => (t.goal.name, t.row)
    return Json.mkObj [("tree", ← project value stop), ("trace", toJson trace),
      ("marks", toJson (tr.marks.map markJson))]

private def driverOptionalAt (src : Source) (pos : Nat)
    (read : Initial.Grammar Value → Nat → IO Json) (extra : List (String × Json)) : IO Json := do
  return Json.mkObj ([("pos", toJson pos), ("full", ← read grammar (ranks.fuel src)),
    ("driver", ← read (incremental driverRules) 64),
    ("shallow", ← read (incremental driverRules) 1)] ++ extra)

private def driverOptionalCases (src : Source) (ctx : Initial.Context) (pos : Nat) : IO Json := do
  let suffix ← match Initial.scan src pos .normal ctx.mode with
    | .ok q => do
      if q.kind == .questionDot then
        driverOptionalAt src q.span.stop (fun g d =>
          driverOptionalReply src (Initial.run g src d .optional_suffix ctx q.span.stop)
            fun a stop => driverStepJson src ⟨a, stop⟩) []
      else pure Json.null
    | .error _ => pure Json.null
  driverOptionalAt src pos (fun g d =>
    driverOptionalReply src (Initial.run g src d .optional_chain ctx pos) fun c stop => do
      let steps ← (c.first :: c.rest).mapM (driverStepJson src)
      pure (Json.mkObj [("question", ← treeJson src c.questionDot),
        ("steps", toJson steps), ("stop", toJson stop)])) [("suffix", suffix)]

private def driverMemberCases : IO (Array Json) := do
  let common := ["+x", "π", "g . /*π*/ name!.x", "g.#x", "g\n!x", "super.x", "g[x]", "g[(x)]",
    "g[yield]", "g`bad\\8`", "g`x${x}`", "g<T>", "g < x", "g <= x", "g()", "g?.x", "new C",
    "g<number>", "g /*🍐*/ <number, string,>`ok`", "g<number>+x", "new C<number>(x)"]
  let nested := ["g[yield, yield].x!", "g[yield yield yield yield]", "g`a${yield}${yield,yield}`.name",
    "new C(yield)", "g[" ++ deepOperand ++ "]"]
  let calls := ["g().x", "g<T>(x)", "g<number>(x)", "g<>()", "g?.[x]", "g?.(x)", "g?.`s`",
    "g?.<number>(x)", "g?. /*π*/ <number, string,> /*🍐*/ `s${x}`", "g?.a!.b(x)[i]",
    "g?.a!![x]", "g?.a!", "g?.a!?.b", "g?.a<number>(x)", "g?.a<number>`x`", "g?.a`t`.b",
    "g?.(x => {})", "g<number>?.(x)", "g<number>?.<string>()", "g<number>?.`ok`",
    "super(x)", "import('m')", "import.meta"]
  let args := ["g(yield).x![yield](...yield)", "g(yield,)", "g(yield, x)", "g(yield)?.x"]
  let errors := [("/*", 1010), ("g /*", 1010), ("g.", 1003), ("g[]", 1011),
    ("g<,>(x)", 1110), ("g /*π*/ <number>.x", 1477)]
  let optional := [("g?.", 1003), ("g?.#x", 18030), ("g?.a!.#x", 18030), ("g?. /*", 1010),
    ("g?.[ ]", 1011), ("g?.<number>", 1005), ("g?.<number>[x]", 1003), ("g<number>?.x", 1477)]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    for (fn, context, head) in functions do
      let ctx := (Initial.Context.forFile kind false).enter (.functionBody fn)
      let before := head ++ " f(){return"
      let pos := before.toUTF8.size
      for rule in [Rule.member_expression, .left_hand_side] do
        let lhs := rule == .left_hand_side
        let valid := common ++ (if ctx.flags.yieldContext then nested else []) ++
          (if lhs then calls else []) ++ (if lhs && ctx.flags.yieldContext then args else [])
        let bad := errors ++ (if lhs then optional else []) ++
          (if ctx.flags.yieldContext then [("g[yield /*π*/ )", 1005)] else [])
        for (input, code) in valid.map (·, 0) ++ bad do
          let text := before ++ " /*🍐*/ " ++ input ++ (if code == 1010 then "" else ";}")
          let src := Spec.Lexical.utf8_text text
          let read := fun (g : Initial.Grammar Value) (d : Nat) =>
            let run := Initial.run g src d
            driverNodeReply src (if lhs then run .left_hand_side ctx pos else run .member_expression ctx pos)
          let chain ← if lhs && input.startsWith "g" then do
            let .hit _ p _ := Initial.run grammar src 1 .identifier_reference ctx pos
              | throw (IO.userError input)
            driverOptionalCases src ctx p
          else pure Json.null
          cases := cases.push (Json.mkObj [("name", .str s!"driverMember{cases.size}.{ext}"),
            ("text", .str text), ("context", .str context), ("pos", toJson pos), ("code", toJson code),
            ("input", .str input), ("rule", .str rule.name), ("chain", chain),
            ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64)])
  return cases

private def driverUnaryInputs (ctx : Initial.Context) (rule : Rule) : List (String × Nat) :=
  let tsx := ctx.mode == .tsx
  let nested := ctx.flags.yieldContext
  let examples : List String × List (String × Nat) := match rule with
    | .update_expression =>
      (["++x", "--obj.π", "x++", "x /*π*/ --", "x!\n++y", "x", "g(x)++"] ++
        (if nested then ["g[yield]++"] else []) ++ (if tsx then ["<A/>", "<></>"] else []),
       [("++", 1109), ("x /*", 1010)] ++ (if tsx then [("<A/><B/>", 2657)] else []))
    | .await_expression =>
      (["await x", "await /*π*/ typeof obj", "await 0x10", "await 1n", "await 'x'", "await\nx",
        "await /x/g", "await +x", "await(x)", "await g(x)", "x"],
       [("await /*", 1010)] ++ (if ctx.flags.awaitContext then [("await", 1109)] else []))
    | .type_assertion =>
      if tsx then (["<A/>", "x"], [])
      else (["<T>x", "<A<B>>x", "<T>!x", "x"], [("<T>", 1109)])
    | .unary_expression =>
      (["delete typeof void +-!~x", "!++x", "typeof obj.x", "void 0", "await x", "g(x)", "x"] ++
        (if tsx then ["!<A/>", "<></>"] else ["<T>x"]),
       [("!", 1109), ("typeof", 1109), ("void /*", 1010)])
    | .exponentiation_expression =>
      (["x ** y ** z", "x ** -y", "x++ ** --y", "x ** g(y)", "x"] ++
        (if nested then ["x ** (yield, yield)"] else []) ++
        (if tsx then ["<></> ** x"] else ["x ** <T>y"]),
       [("x **", 1109), ("x ** /*", 1010), ("-x ** y", 17006), ("x ** -y ** z", 17006)] ++
        (if tsx then [] else [("<T>x ** y", 17007)]))
    | .multiplicative => (["x ** y * z / π % n", "x * g(y)"], [("x *", 1109)])
    | .additive => (["x + y * z - π ** 2", "x - g(y)"], [("x +", 1109)])
    | .shift => (["x >> y >>> z", "x + y << z", "x >> g(y)"], [("x >>", 1109)])
    | .relational =>
      (["a > b >= c <= π", "x < y", "x in obj", "x in xs", "obj.x instanceof C",
        "x >> y >= z + 1", "x > g(y)", "x as T", "x satisfies T", "x\nas(T)",
        "x /*🍐\n*/satisfies(T)"],
       [("x >=", 1109), ("x instanceof", 1109), ("x as", 1110), ("x satisfies", 1110),
        ("x \\u0069n y", 1260), ("x inst\\u{61}nceof y", 1260),
        ("x a\\u0073 T", 1260), ("x sat\\u{69}sfies T", 1260)])
    | .equality => (["x > y == z !== obj.π", "x != y === z", "x == g(y)"], [("x ===", 1109)])
    | .bitwise_and => (["x & y == z & w", "x & g(y)"], [("x &", 1109)])
    | .bitwise_xor => (["x ^ y & z ^ w", "x ^ g(y)"], [("x ^", 1109)])
    | .bitwise_or => (["x | y ^ z | w", "x | g(y)"], [("x |", 1109)])
    | .logical_and => (["x && y | z && w", "x && g(y)"], [("x &&", 1109)])
    | _ => (["x || y && z || w", "x ?? y ?? z", "x || g(y)",
        "x * y + z >> t >= u === v & w ^ a | b && c || d"], [("x ||", 1109), ("x ??", 1109)])
  examples.1.map (·, 0) ++ examples.2 ++ [("", 0), ("/*", 1010)]

private def driverUnaryCases : IO (Array Json) := do
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    for (fn, context, head) in functions do
      let ctx := (Initial.Context.forFile kind false).enter (.functionBody fn)
      for rule in [Rule.update_expression, .await_expression, .type_assertion, .unary_expression,
          .exponentiation_expression, .multiplicative, .additive, .shift, .relational, .equality,
          .bitwise_and, .bitwise_xor, .bitwise_or, .logical_and, .logical_or] do
        let mut first := true
        for (input, code) in driverUnaryInputs ctx rule do
          let noIn := rule == .relational && input == "x in xs"
          let ctx := if noIn then ctx.enter .disallowIn else ctx
          let before := head ++ (if noIn then " f(){for (" else " f(){return")
          let pos := before.toUTF8.size
          let ending := if noIn then ");}" else if code == 1010 then "" else ";}"
          let text := before ++ " /*🍐*/ " ++ input ++ ending
          let src := Spec.Lexical.utf8_text text
          let read := fun (g : Initial.Grammar Value) (d : Nat) =>
            let run := Initial.run g src d
            driverNodeReply src (match rule with
              | .update_expression => run .update_expression ctx pos
              | .await_expression => run .await_expression ctx pos
              | .type_assertion => run .type_assertion ctx pos
              | .unary_expression => run .unary_expression ctx pos
              | .exponentiation_expression => run .exponentiation_expression ctx pos
              | .multiplicative => run .multiplicative ctx pos
              | .additive => run .additive ctx pos
              | .shift => run .shift ctx pos
              | .relational => run .relational ctx pos
              | .equality => run .equality ctx pos
              | .bitwise_and => run .bitwise_and ctx pos
              | .bitwise_xor => run .bitwise_xor ctx pos
              | .bitwise_or => run .bitwise_or ctx pos
              | .logical_and => run .logical_and ctx pos
              | _ => run .logical_or ctx pos)
          let shallow ← if first then read (incremental driverRules) 1 else pure Json.null
          first := false
          cases := cases.push (Json.mkObj [("name", .str s!"driverUnary{cases.size}.{ext}"),
            ("text", .str text), ("context", .str context), ("pos", toJson pos), ("code", toJson code),
            ("input", .str input), ("rule", .str rule.name), ("shallow", shallow),
            ("noIn", toJson noIn),
            ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64)])
  return cases

private def driverConditionalCases : IO (Array Json) := do
  let common : List (String × Nat) := [
    ("", 0), ("x", 0), ("x + π * y || z", 0), ("g(x) ? a : b", 0),
    ("g((x)) ? a : b", 0), ("x ? (y) : z", 0), ("x ? y : (z)", 0),
    ("x ? y : z", 0), ("x ? a in b : z", 0), ("x ? y ? a : b : z", 0), ("x ? y : z ? a : b", 0),
    ("x ?", 1109), ("x ? y", 1005), ("x ? y ? a : b", 1005),
    ("/*", 1010), ("x ? /*", 1010), ("x ? y : /*", 1010)]
  let deep := String.intercalate " " (List.replicate 32 "yield")
  let nested : List (String × Nat) := [
    ("x ? yield : yield", 0), ("x || π ? yield : yield* yield", 0),
    ("obj.π /*a*/ ? yield* yield /*b*/ : yield yield", 0),
    ("x ? yield : y", 0), ("x ? y : yield", 0), ("x ? yield : y ? a : b", 0),
    ("x ? " ++ deep ++ " : yield", 0), ("x ? yield : " ++ deep, 0),
    ("x ? yield", 1005), ("x ? yield :", 1109), ("x ? yield : y ?", 1109),
    ("x ? yield* /*", 1010), ("x ? yield : /*", 1010)]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    for (fn, context, head) in functions do
      let ctx := (Initial.Context.forFile kind false).enter (.functionBody fn)
      for (input, code) in common ++ (if ctx.flags.yieldContext then nested else []) do
        let noIn := input == "x ? a in b : z" || input == "x || π ? yield : yield* yield"
        let ctx := if noIn then ctx.enter .disallowIn else ctx
        let before := head ++ (if noIn then " f(){for (" else " f(){return")
        let pos := before.toUTF8.size
        let ending := if noIn then ";;);}" else if code == 1010 then "" else ";}"
        let text := before ++ " /*🍐*/ " ++ input ++ ending
        let src := Spec.Lexical.utf8_text text
        let read := fun (g : Initial.Grammar Value) (d : Nat) =>
          driverNodeReply src (Initial.run g src d .conditional_expression ctx pos)
        cases := cases.push (Json.mkObj [("name", .str s!"driverConditional{cases.size}.{ext}"),
          ("text", .str text), ("context", .str context), ("pos", toJson pos), ("code", toJson code),
          ("input", .str input), ("noIn", toJson noIn), ("shallow", ← read (incremental driverRules) 1),
          ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64)])
  return cases

private def driverFunctionCases : IO (Array Json) := do
  let common := ["function f(){}", "function* f(){yield 1}",
    "function f<T,>(arg:T):T{return arg}", "function f(x=1, ...xs: T[]){}"]
  let expr := common ++ ["function(){}", "async function(x=1){}", "async function* f(){}",
    "async function* f<T>(x:T){yield x}", "function<T>(){}"]
  let decl := common ++ ["function f()\nx", "function f()\n{}", "function f():T;", "function* f();"]
  let groups : List (Bool × String × Option Bool × Bool × List (String × String × Nat)) :=
    [(true, "const fn =", none, false, expr.map (·, "tree", 0) ++
      [("async", "miss", 0), ("async\nfunction f(){}", "miss", 0), ("async /*", "miss", 0),
       ("function f();", "late", 1005), ("function /*", "late", 1010),
       ("function(){} = x", "late", 2809),
       ("as\\u0079nc function(){}", "early", 1260), ("async funct\\u0069on(){}", "early", 1260),
       ("function(){class C{}}", "tree", 0)]),
     (false, "", none, false, decl.map (·, "tree", 0) ++
      [("async function f(){}", "miss", 0), ("function(){}", "early", 1003),
       ("function /*", "early", 1010), ("function f(){class C{}}", "tree", 0)]),
     (false, "async", none, true, [("function f(){}", "tree", 0), ("function* f(){}", "tree", 0)]),
     (false, "export", some false, false, [("function f<T>(x:T):T;", "tree", 0)]),
     (false, "export default", some true, false, [("function(){}", "tree", 0)]),
     (false, "export default async", some true, true, [("function*(){}", "tree", 0)])]
  let mut cases := #[]
  for ext in ["ts", "tsx", "d.ts"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    let root := Initial.Context.forFile kind false
    for (expression, pre, exported, isAsync, samples) in groups do
      let pos := pre.toUTF8.size
      let ctx := root.enter (.declarationHead exported isAsync)
      let rule := if expression then Rule.function_expression else .function_declaration
      let context := (if ext == "d.ts" then "ambient" else "ordinary") ++
        (match exported with | none => "" | some true => "DeclDefault" | some false => "DeclExport") ++
        (if isAsync then "DeclAsync" else "")
      for (input, outcome, code) in samples do
        let text := pre ++ " /*🍐*/ " ++ input
        let src := Spec.Lexical.utf8_text text
        let read := fun (g : Initial.Grammar Value) (d : Nat) =>
          if expression then driverNodeReply src (Initial.run g src d .function_expression ctx pos)
            (some .functionExpression)
          else driverNodeReply src (Initial.run g src d .function_declaration ctx pos)
            (some .functionDeclaration)
        cases := cases.push (Json.mkObj [("name", .str s!"driverFunction{cases.size}.{ext}"),
          ("text", .str text), ("pos", toJson pos), ("rule", .str rule.name),
          ("context", .str context), ("outcome", .str outcome), ("code", toJson code),
          ("full", ← read grammar (ranks.fuel src)), ("driver", ← read (incremental driverRules) 64),
          ("shallow", ← read (incremental driverRules) 1)])
  return cases

private def driverPrimaryCases : IO (Array Json) := do
  let common := ["x", "π", "as", "this", "super.x", "#k in obj", "null", "true", "false",
    "0x1_F", "12n", "'\\u{1f350}'", "/=x/g", "+x", "yield", "async", "function(){}",
    "async function* f(){}", "class {}", "@d class C {}", "(x)", "( /*π*/ obj.value )",
    "`plain`", "`a${x}`", "[]", "[,,]", "{}", "{\n x: 1, ...xs,}", "{[key]: v}",
    "{...xs}", "((x))", "[(x)]", "`${(x)}`", "{...(x)}", "new C((x))",
    "new.target", "new /*π*/ . target", "new C", "new C()", "new obj.C(x,...xs)",
    "new C<T>()", "new f().x", "new (C)", "new super", "new this", "new /r/", "new class {}", "new [x]", "new {}"]
  let nested := ["(yield)", "( /*π*/ yield, yield* yield )", "(yield, obj.x)",
    "new C(yield)", "new obj.C(yield, ...yield* yield)", "new obj[yield](yield)", "new (yield)",
    "{...yield}", "{...yield, ...yield* yield}",
    "(yield yield yield yield yield)", "(" ++ deepOperand ++ ")", "`${yield}${yield,yield}`", "`${yield}${x}`", "[yield]"]
  let errors := [("/*", 1010), ("( /*", 1010), ("()", 1109), ("{ /*", 1010), ("{a:}", 1109),
    ("new /*", 1010), ("new /*π*/ ;", 1109), ("new import.meta", 1109), ("new", 1109),
    ("new.", 1003), ("new C?.x", 1209), ("new a /*π*/ ?.b()", 1209), ("`\\8`", 1488)]
  let mut cases := #[]
  for ext in ["ts", "tsx"] do
    let some kind := FileKind.ofName ("driver." ++ ext) | throw (IO.userError ext)
    for (fn, context, head) in functions do
      let ctx := (Initial.Context.forFile kind false).enter (.functionBody fn)
      let before := head ++ " f(){return"
      let pos := before.toUTF8.size
      let valid := common ++ (if ctx.flags.awaitContext then ["await x"] else ["await"]) ++
        (if ctx.flags.yieldContext then nested else [])
      let bad := errors ++ (if ctx.flags.yieldContext then [("(yield", 1005), ("`${yield}\\8`", 1488)] else [])
      for (input, code) in valid.map (·, 0) ++ bad do
        let eof := code == 1010 || input == "new" || input == "(yield"
        let text := before ++ " /*🍐*/ " ++ input ++ (if eof then "" else ";}")
        let src := Spec.Lexical.utf8_text text
        let read := fun (g : Initial.Grammar Value) (d : Nat) (rule : Rule) =>
          let run := Initial.run g src d
          driverNodeReply src (if rule == .object_literal then run .object_literal ctx pos
            else if rule == .new_expression then run .new_expression ctx pos else run .primary_expression ctx pos)
        let mut direct := #[]
        for (rule, start) in [(Rule.object_literal, "{"), (.new_expression, "new")] do
          if input.startsWith start || input == "x" || input == "/*" then
            direct := direct.push (Json.mkObj [("rule", .str rule.name), ("pos", toJson pos),
              ("full", ← read grammar (ranks.fuel src) rule), ("driver", ← read (incremental driverRules) 64 rule)])
        let shallow ← if input == "x" || input == "/*" then
          read (incremental driverRules) 1 .primary_expression
        else pure Json.null
        cases := cases.push (Json.mkObj [("name", .str s!"driverPrimary{cases.size}.{ext}"),
          ("text", .str text), ("context", .str context), ("pos", toJson pos), ("code", toJson code),
          ("input", .str input), ("direct", .arr direct), ("shallow", shallow),
          ("full", ← read grammar (ranks.fuel src) .primary_expression),
          ("driver", ← read (incremental driverRules) 64 .primary_expression)])
  return cases

private abbrev ProbeGroup := List (String × IO (Array Json))

private def probeGroups : List ProbeGroup := [
  [("expressions", expressionCases)],
  [("types", typeCases)],
  [("pairs", binaryPairs false)],
  [("expressionErrors", expressionErrors)],
  [("expressionTypes", expressionTypeCases)],
  [("sources", sourceCases), ("firstEdges", firstEdges)],
  [("names", nameCases)],
  [("jsxParts", jsxPartCases)],
  [("jsxMembers", jsxMemberCases)],
  [("modifierFollows", modifierFollowCases)],
  [("modifierLists", modifierListCases)],
  [("driverYields", driverYieldCases)],
  [("driverImportTypes", driverImportTypeCases)],
  [("driverTypePredicates", driverTypePredicateCases)],
  [("driverSignatures", driverSignatureCases)],
  [("driverParameters", driverParameterCases)],
  [("driverVariables", driverVariableCases)],
  [("driverTypeParameters", driverTypeParameterCases)],
  [("driverDocPrefixes", driverDocPrefixCases)],
  [("driverPostfixTypes", driverPostfixTypeCases)],
  [("driverTypeOperators", driverTypeOperatorCases)],
  [("driverAccessorEdges", driverAccessorEdges)],
  [("driverCallables", driverCallableCases)],
  [("driverTypeEntries", driverTypeEntryCases)],
  [("driverPrimaryRecovery", driverPrimaryRecoveryCases)],
  [("driverCursorWrappers", driverCursorWrapperCases)],
  [("driverTypeSeries", driverTypeSeriesCases)],
  [("driverJSDoc", driverJSDocCases)],
  [("driverInfers", driverInferCases)],
  [("driverClassDefinitions", driverClassDefinitionCases)],
  [("driverDeclarations", driverDeclarationCases)],
  [("driverInterfaces", driverInterfaceCases)],
  [("driverTypeReferences", driverTypeReferenceCases)],
  [("driverNamespaces", driverNamespaceCases)],
  [("driverEnums", driverEnumCases)],
  [("driverStatements", driverStatementCases)],
  [("driverLoops", driverLoopCases)],
  [("driverControls", driverControlCases)],
  [("driverBlocks", driverBlockCases)],
  [("driverModules", driverModuleCases)],
  [("driverTypeQueries", driverTypeQueryCases)],
  [("driverTupleElements", driverTupleElementCases)],
  [("driverMappedParts", driverMappedPartCases)],
  [("driverTypeMembers", driverTypeMemberCases)],
  [("driverPrimaryTypes", driverPrimaryTypeCases)],
  [("driverParameterLists", driverParameterListCases)],
  [("driverArrows", driverArrowCases)],
  [("driverContainerCursors", driverContainerCursorCases)],
  [("driverExpressionCursors", driverExpressionCursorCases)],
  [("driverTypeAliases", driverTypeAliasCases)],
  [("driverExpressions", driverExpressionCases)],
  [("driverTemplates", driverTemplateCases)],
  [("driverChoices", driverChoiceCases)],
  [("driverElements", driverElementCases)],
  [("driverArrays", driverArrayCases)],
  [("driverEntries", driverEntryCases)],
  [("driverLiterals", driverLiteralCases)],
  [("driverClassElements", driverClassElementCases)],
  [("driverCommas", driverCommaCases)],
  [("driverJsx", driverJsxCases)],
  [("driverDecorators", driverDecoratorCases)],
  [("driverAccess", driverAccessCases)],
  [("driverAngles", driverAngleCases)],
  [("driverMembers", driverMemberCases)],
  [("driverUnaries", driverUnaryCases)],
  [("driverConditionals", driverConditionalCases)],
  [("driverFunctions", driverFunctionCases)],
  [("driverPrimaries", driverPrimaryCases)],
  [("driverObjects", driverObjectCases)],
  [("driverKeys", driverKeyCases)],
  [("jumps", jumpCases)],
  [("exportNamespaces", exportNamespaceCases)],
  [("literalTypes", nodeCases "literalType" literalTypeSites),
   ("probedLiteralTypes", nodeCases "probedLiteralType" probedLiteralTypeSites true),
   ("literalTypeMisses", literalTypeMisses)],
  [("signed", signedCases), ("signedMisses", signedMisses)],
  [("typeWords", nodeCases "typeWord" typeWordSites),
   ("probedWords", nodeCases "probedWord" typeProbeSites true),
   ("typeWordMisses", typeWordMisses)],
  [("terminals", terminalCases), ("terminalMisses", terminalMisses)],
  [("nameParts", nodeCases "namePart" namePartSites), ("namePartMisses", namePartMisses)],
  [("qualified", qualifiedCases)],
  [("entities", entityCases)],
  [("namespaceWords", nodeCases "namespaceWord" namespaceWordSites),
   ("namespaceWordMisses", namespaceWordMisses)],
  [("specifiers", specifierCases)],
  [("clauses", clauseCases)],
  [("namedLists", namedListCases)],
  [("assignments", binaryPairs true), ("operators", operatorCases)],
  [("declarations", declarationCases), ("modules", moduleCases), ("pragmas", pragmaCases)],
  [("classes", classCases), ("callables", callableCases), ("arrows", arrowCases)],
  [("jsx", jsxCases), ("angles", angleCases)],
  [("parameters", parameterCases), ("parameterLists", parameterListCases)],
  [("modifiers", modifierCases), ("thisParameters", thisParameterCases),
   ("decorators", decoratorCases false), ("decoratorLists", decoratorCases true)],
  [("returns", returnCases), ("signatureReturns", signatureReturnCases),
   ("typeParameters", typeParameterCases)],
  [("callSignatures", driverMemberSignatures .call_signature),
   ("namedSignatures", driverMemberSignatures .named_signature),
   ("indexSignatures", driverMemberSignatures .index_signature),
   ("accessorSignatures", driverMemberSignatures .accessor_signature)],
  [("typeStarts", typeStarts), ("inferRollbacks", inferRollbacks), ("jsdocChecks", jsdocCheckCases)],
  [("awaits", awaitCases), ("bindings", bindingCases),
   ("yields", yieldCases true), ("yieldChains", yieldCases false)],
  [("literals", literalCases), ("keywords", nodeCases "keyword" keywordSites),
   ("atoms", nodeCases "atom" atomSites)]]

private def runGroup (group : ProbeGroup) : IO (List (String × Json)) :=
  group.mapM fun (key, action) => do
    return (key, Json.arr (← action))

def main (args : List String) : IO Unit := do
  if args == ["witnesses"] then
    IO.println (Json.mkObj [("schema", toJson schema), ("sources", .arr (← readWitnesses)),
      ("self", ← directSelfClosing)]).compress
    return
  if args == ["files"] then
    IO.println (Json.mkObj [("schema", toJson schema), ("sources", .arr (← sourceCases)),
      ("firstEdges", .arr (← firstEdges))]).compress
    return
  unless args.isEmpty do throw (IO.userError "Expected no arguments or files")
  let tasks ← probeGroups.mapM fun group => IO.asTask (runGroup group)
  let cases ← Examples.files.mapM fun (name, text, node) => do
    let src := Spec.Lexical.utf8_text text
    let .mk _ .sourceFile (.many statements _) _ := node
      | throw (IO.userError s!"Expected a file for {name}")
    return Json.mkObj [("name", .str name), ("text", .str text), ("tree", ← treeJson src node),
      ("indicator", indicatorJson src statements.values)]
  let contexts := (Examples.contexts ++ parameterContexts).map fun (name, text, flags) =>
    Json.mkObj [("name", .str name), ("text", .str text), ("flags", flagsJson flags)]
  let mut fields := [("schema", toJson schema), ("cases", toJson cases),
    ("leftHandSides", toJson ((kinds.filter Kind.isLeftHandSide).map Kind.name)),
    ("contexts", toJson contexts)]
  for task in tasks do
    match ← IO.wait task with
    | .ok entries => fields := fields ++ entries
    | .error e => throw e
  IO.println (Json.mkObj fields).compress
