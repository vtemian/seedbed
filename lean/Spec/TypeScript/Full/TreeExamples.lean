import Spec.TypeScript.Full.Operator
import Spec.TypeScript.Full.Rules.Callable
import Spec.TypeScript.Full.Rules.New

namespace Spec.TypeScript.Full.Examples

private def ident (start stop : Nat) (flags : Flags := {}) : Node :=
  .mk ⟨start, stop⟩ .identifier (.derived .nil) flags

private def walk (root : Node) : List (Kind × Span) :=
  root.preorder.map fun n => (n.kind, n.span)

def optionalAccess : Node :=
  let op := Node.mk ⟨1, 3⟩ .questionDotToken .nil {}
  let access := Node.mk ⟨0, 4⟩ .propertyAccessExpression
    (.child (ident 0 1) (.optional (some op) (.child (ident 3 4) .nil))) { optionalChain := true }
  .mk ⟨0, 5⟩ .nonNullExpression (.child access .nil) {}

example : walk optionalAccess =
    [(.nonNullExpression, ⟨0, 5⟩), (.propertyAccessExpression, ⟨0, 4⟩), (.identifier, ⟨0, 1⟩),
     (.questionDotToken, ⟨1, 3⟩), (.identifier, ⟨3, 4⟩)] := by decide +kernel

example : optionalAccess.preorder.map (fun n => n.flags.optionalChain) =
    [false, true, false, false, false] := by decide +kernel

def tupleAlias : Node :=
  let question := Node.mk ⟨11, 12⟩ .questionToken .nil {}
  let value := Node.mk ⟨14, 20⟩ .stringKeyword .nil {}
  let member := Node.mk ⟨10, 20⟩ .namedTupleMember
    (.optional none (.child (ident 10 11) (.optional (some question) (.child value .nil)))) {}
  let tuple := Node.mk ⟨9, 21⟩ .tupleType (.many ⟨⟨10, 20⟩, [member], false⟩ .nil) {}
  .mk ⟨0, 21⟩ .typeAliasDeclaration
    (.optionalMany none (.child (ident 5 6) (.optionalMany none (.child tuple .nil)))) {}

example : walk tupleAlias =
    [(.typeAliasDeclaration, ⟨0, 21⟩), (.identifier, ⟨5, 6⟩), (.tupleType, ⟨9, 21⟩),
     (.namedTupleMember, ⟨10, 20⟩), (.identifier, ⟨10, 11⟩), (.questionToken, ⟨11, 12⟩),
     (.stringKeyword, ⟨14, 20⟩)] := by decide +kernel

def arrayHoles : Node :=
  let first := Node.mk ⟨1, 1⟩ .omittedExpression .nil {}
  let second := Node.mk ⟨2, 2⟩ .omittedExpression .nil {}
  .mk ⟨0, 6⟩ .arrayLiteralExpression
    (.many ⟨⟨1, 5⟩, [first, second, ident 3 4], true⟩ (.flag false .nil)) {}

example : walk arrayHoles =
    [(.arrayLiteralExpression, ⟨0, 6⟩), (.omittedExpression, ⟨1, 1⟩),
     (.omittedExpression, ⟨2, 2⟩), (.identifier, ⟨3, 4⟩)] := by decide +kernel

def literals : Node :=
  let elements : List Node :=
    [.mk ⟨1, 5⟩ .nullKeyword .nil {},
     .mk ⟨6, 10⟩ .trueKeyword .nil {},
     .mk ⟨11, 16⟩ .falseKeyword .nil {},
     .mk ⟨17, 22⟩ .numericLiteral (.derived (.derived .nil)) {},
     .mk ⟨23, 29⟩ .bigIntLiteral (.derived .nil) {},
     .mk ⟨30, 47⟩ .stringLiteral (.derived (.derived (.flag true .nil))) {},
     .mk ⟨48, 53⟩ .regularExpressionLiteral (.derived .nil) {}]
  .mk ⟨0, 54⟩ .arrayLiteralExpression (.many ⟨⟨1, 53⟩, elements, false⟩ (.flag false .nil)) {}

example : walk literals =
    [(.arrayLiteralExpression, ⟨0, 54⟩), (.nullKeyword, ⟨1, 5⟩), (.trueKeyword, ⟨6, 10⟩),
     (.falseKeyword, ⟨11, 16⟩), (.numericLiteral, ⟨17, 22⟩), (.bigIntLiteral, ⟨23, 29⟩),
     (.stringLiteral, ⟨30, 47⟩), (.regularExpressionLiteral, ⟨48, 53⟩)] := by decide +kernel

def ambientOverload : Node :=
  let flags : Flags := { ambient := true }
  let modifier := Node.mk ⟨0, 7⟩ .declareKeyword .nil flags
  let arg := Node.mk ⟨22, 28⟩ .stringKeyword .nil flags
  let param := Node.mk ⟨19, 28⟩ .parameter
    (.optionalMany none (.optional none (.optional (some (ident 19 20 flags))
      (.optional none (.optional (some arg) (.optional none .nil)))))) flags
  let result := Node.mk ⟨31, 35⟩ .voidKeyword .nil flags
  .mk ⟨0, 36⟩ .functionDeclaration
    (.optionalMany (some ⟨⟨0, 7⟩, [modifier], false⟩) (.optional none
      (.optional (some (ident 17 18 flags)) (.optionalMany none
        (.many ⟨⟨19, 28⟩, [param], false⟩
          (.optional (some result) (.optional none (.optionalMany none .nil)))))))) flags

example : walk ambientOverload =
    [(.functionDeclaration, ⟨0, 36⟩), (.declareKeyword, ⟨0, 7⟩), (.identifier, ⟨17, 18⟩),
     (.parameter, ⟨19, 28⟩), (.identifier, ⟨19, 20⟩), (.stringKeyword, ⟨22, 28⟩),
     (.voidKeyword, ⟨31, 35⟩)] := by decide +kernel

example : ambientOverload.preorder.all (fun n => n.flags.ambient) = true := by decide +kernel

private def attrs : Node := .mk ⟨2, 2⟩ .jsxAttributes (.many ⟨⟨2, 2⟩, [], false⟩ .nil) {}

def emptyAttributes : Node :=
  .mk ⟨0, 4⟩ .jsxSelfClosingElement (.child (ident 1 2) (.optionalMany none (.child attrs .nil))) {}

example : walk emptyAttributes =
    [(.jsxSelfClosingElement, ⟨0, 4⟩), (.identifier, ⟨1, 2⟩), (.jsxAttributes, ⟨2, 2⟩)] :=
  by decide +kernel

def whiteChild : Node :=
  let start := Node.mk ⟨0, 3⟩ .jsxOpeningElement
    (.child (ident 1 2) (.optionalMany none (.child attrs .nil))) {}
  let text := Node.mk ⟨3, 6⟩ .jsxText (.derived (.flag true .nil)) {}
  let stop := Node.mk ⟨6, 10⟩ .jsxClosingElement (.child (ident 8 9) .nil) {}
  .mk ⟨0, 10⟩ .jsxElement (.child start (.many ⟨⟨3, 6⟩, [text], false⟩ (.child stop .nil))) {}

example : walk whiteChild =
    [(.jsxElement, ⟨0, 10⟩), (.jsxOpeningElement, ⟨0, 3⟩), (.identifier, ⟨1, 2⟩),
     (.jsxAttributes, ⟨2, 2⟩), (.jsxText, ⟨3, 6⟩), (.jsxClosingElement, ⟨6, 10⟩),
     (.identifier, ⟨8, 9⟩)] := by decide +kernel

def thisValue : Node := .mk ⟨0, 4⟩ .thisKeyword .nil {}

def superElement : Node :=
  let base := Node.mk ⟨0, 5⟩ .superKeyword .nil {}
  .mk ⟨0, 8⟩ .elementAccessExpression (.child base (.optional none (.child (ident 6 7) .nil))) {}

def dynamicImport : Node :=
  let base := Node.mk ⟨0, 6⟩ .importKeyword .nil {}
  let arg := Node.mk ⟨7, 10⟩ .stringLiteral (.derived (.derived (.flag false .nil))) {}
  .mk ⟨0, 11⟩ .callExpression
    (.child base (.optional none (.optionalMany none (.many ⟨⟨7, 10⟩, [arg], false⟩ .nil)))) {}

def newTarget : Node :=
  .mk ⟨0, 10⟩ .metaProperty (.token .kwNew (by decide) (.child (ident 4 10) .nil)) {}

private def importAt (start stop : Nat) : Node :=
  .mk ⟨start, stop⟩ .metaProperty
    (.token .kwImport (by decide) (.child (ident (start + 7) stop) .nil)) {}

def importMeta : Node := importAt 0 11

def nestedMeta : Node :=
  let args : Initial.Items Node := ⟨⟨14, 30⟩, [importAt 14 30], false⟩
  let call := Node.mk ⟨12, 31⟩ .callExpression
    (.child (ident 12 13) (.optional none (.optionalMany none (.many args .nil)))) {}
  .mk ⟨0, 44⟩ .arrayLiteralExpression
    (.many ⟨⟨1, 43⟩, [importAt 1 11, call, importAt 32 43], false⟩ (.flag false .nil)) {}

example : walk nestedMeta =
    [(.arrayLiteralExpression, ⟨0, 44⟩), (.metaProperty, ⟨1, 11⟩), (.identifier, ⟨8, 11⟩),
     (.callExpression, ⟨12, 31⟩), (.identifier, ⟨12, 13⟩), (.metaProperty, ⟨14, 30⟩),
     (.identifier, ⟨21, 30⟩), (.metaProperty, ⟨32, 43⟩), (.identifier, ⟨39, 43⟩)] := by
  decide +kernel

def privateMeta : Node :=
  .mk ⟨0, 11⟩ .metaProperty (.token .kwNew (by decide) (.child (ident 4 11) .nil)) {}

example : walk thisValue = [(.thisKeyword, ⟨0, 4⟩)] := by decide +kernel

example : walk superElement =
    [(.elementAccessExpression, ⟨0, 8⟩), (.superKeyword, ⟨0, 5⟩), (.identifier, ⟨6, 7⟩)] := by
  decide +kernel

example : walk dynamicImport =
    [(.callExpression, ⟨0, 11⟩), (.importKeyword, ⟨0, 6⟩), (.stringLiteral, ⟨7, 10⟩)] := by
  decide +kernel

example : walk newTarget = [(.metaProperty, ⟨0, 10⟩), (.identifier, ⟨4, 10⟩)] := by decide +kernel
example : walk importMeta = [(.metaProperty, ⟨0, 11⟩), (.identifier, ⟨7, 11⟩)] := by decide +kernel
example : walk privateMeta = [(.metaProperty, ⟨0, 11⟩), (.identifier, ⟨4, 11⟩)] := by decide +kernel

def groupedConditional : Node :=
  let ctx := Initial.Context.root .ts
  let pair := Node.binary ctx (ident 2 3) .comma ⟨3, 4⟩ (ident 4 5)
  let test := Node.group ctx ⟨0, 7⟩ (Node.group ctx ⟨1, 6⟩ pair)
  Node.conditional ctx test ⟨7, 8⟩ (ident 8 9) ⟨9, 10⟩ (ident 10 11)

example : walk groupedConditional =
    [(.conditionalExpression, ⟨0, 11⟩), (.parenthesizedExpression, ⟨0, 7⟩),
     (.parenthesizedExpression, ⟨1, 6⟩), (.binaryExpression, ⟨2, 5⟩),
     (.identifier, ⟨2, 3⟩), (.commaToken, ⟨3, 4⟩), (.identifier, ⟨4, 5⟩),
     (.questionToken, ⟨7, 8⟩), (.identifier, ⟨8, 9⟩), (.colonToken, ⟨9, 10⟩),
     (.identifier, ⟨10, 11⟩)] := by decide +kernel

private def templateSpan (start : Nat) (literal : Node) : Node :=
  .mk ⟨start, literal.span.stop⟩ .templateSpan
    (.child (ident start literal.span.start) (.child literal .nil)) {}

def substitutions : Node :=
  let head := Node.mk ⟨0, 4⟩ .templateHead (.derived (.derived (.derived (.derived .nil)))) {}
  let middle := Node.mk ⟨5, 17⟩ .templateMiddle (.derived (.derived (.derived (.derived .nil)))) {}
  let tail := Node.mk ⟨18, 21⟩ .templateTail (.derived (.derived (.derived (.derived .nil)))) {}
  let spans := [templateSpan 4 middle, templateSpan 17 tail]
  .mk ⟨0, 21⟩ .templateExpression (.child head (.many ⟨⟨4, 21⟩, spans, false⟩ .nil)) {}

example : walk substitutions =
    [(.templateExpression, ⟨0, 21⟩), (.templateHead, ⟨0, 4⟩),
     (.templateSpan, ⟨4, 17⟩), (.identifier, ⟨4, 5⟩), (.templateMiddle, ⟨5, 17⟩),
     (.templateSpan, ⟨17, 21⟩), (.identifier, ⟨17, 18⟩), (.templateTail, ⟨18, 21⟩)] := by
  decide +kernel

def tagged : Node :=
  let head := Node.mk ⟨3, 7⟩ .templateHead (.derived (.derived (.derived (.derived .nil)))) {}
  let tail := Node.mk ⟨8, 12⟩ .templateTail (.derived (.derived (.derived (.derived .nil)))) {}
  let value := Node.mk ⟨3, 12⟩ .templateExpression
    (.child head (.many ⟨⟨7, 12⟩, [templateSpan 7 tail], false⟩ .nil)) {}
  .mk ⟨0, 12⟩ .taggedTemplateExpression
    (.child (ident 0 3) (.optional none (.optionalMany none (.child value .nil)))) {}

example : walk tagged =
    [(.taggedTemplateExpression, ⟨0, 12⟩), (.identifier, ⟨0, 3⟩),
     (.templateExpression, ⟨3, 12⟩), (.templateHead, ⟨3, 7⟩),
     (.templateSpan, ⟨7, 12⟩), (.identifier, ⟨7, 8⟩), (.templateTail, ⟨8, 12⟩)] := by
  decide +kernel

def plainTemplate : Node :=
  .mk ⟨0, 6⟩ .noSubstitutionTemplateLiteral (.derived (.derived (.derived (.derived .nil)))) {}

example : walk plainTemplate = [(.noSubstitutionTemplateLiteral, ⟨0, 6⟩)] := by decide +kernel

private def referenceAt (p : Nat) : Node :=
  .mk ⟨p, p + 1⟩ .typeReference (.child (ident p (p + 1)) (.optionalMany none .nil)) {}

private def typeAt (p : Nat) : Initial.Items Node :=
  let t := referenceAt p
  ⟨t.span, [t], false⟩

private def argumentAt (p : Nat) : Initial.Items Node :=
  ⟨⟨p, p + 1⟩, [ident p (p + 1)], false⟩

private def questionAt (p : Nat) : Option Node :=
  some (.mk ⟨p, p + 2⟩ .questionDotToken .nil {})

private def templateAt (p : Nat) : Node :=
  .mk ⟨p, p + 3⟩ .noSubstitutionTemplateLiteral (.derived (.derived (.derived (.derived .nil)))) {}

private def instantiated : Node :=
  Suffix.apply (.root .ts) (ident 0 1) ⟨.instantiation (typeAt 2), 4⟩

private def genericCall : Node :=
  Suffix.apply (.root .tsx) instantiated ⟨.call (argumentAt 5), 7⟩

private def optionalAfterTypes : Node :=
  Suffix.build { optionalChain := true } (questionAt 4) instantiated ⟨.call (argumentAt 7), 9⟩

private def optionalBeforeTypes : Node :=
  Suffix.build { optionalChain := true } (questionAt 1) (ident 0 1)
    ⟨.genericCall (typeAt 4) (argumentAt 7), 9⟩

example : optionalAfterTypes.children.map Node.kind =
    [.expressionWithTypeArguments, .questionDotToken, .identifier] := by decide +kernel

example : optionalBeforeTypes.children.map Node.kind =
    [.identifier, .questionDotToken, .typeReference, .identifier] := by decide +kernel

private def genericTag : Node :=
  Suffix.apply (.root .tsx) instantiated ⟨.tagged (templateAt 4), 7⟩

private def optionalGenericTag : Node :=
  Suffix.build { optionalChain := true } (questionAt 1) (ident 0 1)
    ⟨.genericTagged ⟨⟨4, 4⟩, [], false⟩ (templateAt 5), 8⟩

private def genericConstructor (args : Option Delimited) : Node :=
  let ctx := Initial.Context.root .ts
  let ctor := Suffix.apply ctx (ident 4 5) ⟨.instantiation (typeAt 6), 8⟩
  Node.construct ctx ⟨.kwNew, ⟨0, 3⟩, [], .normal, .plain⟩ ctor args
    (args.map (·.span.stop) |>.getD 8)

private def callableAlias (value : Node) : Node :=
  .mk ⟨0, value.span.stop⟩ .typeAliasDeclaration
    (.optionalMany none (.child (ident 5 6) (.optionalMany none (.child value .nil)))) {}

private def emptyDelimited (p : Nat) : Delimited :=
  ⟨⟨p, p + 2⟩, ⟨⟨p + 1, p + 1⟩, [], false⟩⟩

private def singleParameter (p : Nat) : Delimited :=
  let arg := Node.mk ⟨p, p + 4⟩ .parameter
    (.optionalMany none (.optional none (.optional (some (ident p (p + 1)))
      (.optional none (.optional (some (referenceAt (p + 3))) (.optional none .nil)))))) {}
  ⟨⟨p - 1, p + 5⟩, ⟨arg.span, [arg], false⟩⟩

private def plainFunctionType : Node :=
  Node.functionType (.root .ts) none (emptyDelimited 9) (.mk ⟨15, 19⟩ .voidKeyword .nil {})

private def emptyFunctionType : Node :=
  Node.functionType (.root .ts) (some (emptyDelimited 9)) (emptyDelimited 11)
    (.mk ⟨17, 21⟩ .voidKeyword .nil {})

private def genericFunctionType : Node :=
  let t := Node.mk ⟨10, 11⟩ .typeParameter (.optionalMany none (.child (ident 10 11)
    (.optional none (.optional none (.optional none .nil))))) {}
  let types : Delimited := ⟨⟨9, 13⟩, ⟨⟨10, 12⟩, [t], true⟩⟩
  Node.functionType (.root .tsx) (some types) (singleParameter 14) (referenceAt 23)

private def concreteConstructorType : Node :=
  let keyword : Token := ⟨.kwNew, ⟨9, 12⟩, [⟨.space, ⟨8, 9⟩⟩], .normal, .plain⟩
  Node.constructorType (.root .ts) 8 none keyword none (emptyDelimited 13) (referenceAt 19)

private def abstractConstructorType : Node :=
  let modifier : Token := ⟨.kwAbstract, ⟨18, 26⟩,
    [⟨.space, ⟨8, 9⟩⟩, ⟨.blockComment false, ⟨9, 17⟩⟩, ⟨.space, ⟨17, 18⟩⟩], .normal, .plain⟩
  let keyword : Token := ⟨.kwNew, ⟨27, 30⟩, [⟨.lineTerminator, ⟨26, 27⟩⟩], .normal, .plain⟩
  Node.constructorType (.root .tsx) 8 (some modifier) keyword (some (emptyDelimited 31))
    (singleParameter 34) (referenceAt 43)

example : walk plainFunctionType = [(.functionType, ⟨9, 19⟩), (.voidKeyword, ⟨15, 19⟩)] :=
  by decide +kernel

example : walk emptyFunctionType = [(.functionType, ⟨9, 21⟩), (.voidKeyword, ⟨17, 21⟩)] :=
  by decide +kernel

example : walk genericFunctionType =
    [(.functionType, ⟨9, 24⟩), (.typeParameter, ⟨10, 11⟩), (.identifier, ⟨10, 11⟩),
     (.parameter, ⟨14, 18⟩), (.identifier, ⟨14, 15⟩), (.typeReference, ⟨17, 18⟩),
     (.identifier, ⟨17, 18⟩), (.typeReference, ⟨23, 24⟩), (.identifier, ⟨23, 24⟩)] := by decide +kernel

example : walk concreteConstructorType =
    [(.constructorType, ⟨9, 20⟩), (.typeReference, ⟨19, 20⟩), (.identifier, ⟨19, 20⟩)] := by decide +kernel

example : walk abstractConstructorType =
    [(.constructorType, ⟨18, 44⟩), (.abstractKeyword, ⟨18, 26⟩), (.parameter, ⟨34, 38⟩),
     (.identifier, ⟨34, 35⟩), (.typeReference, ⟨37, 38⟩), (.identifier, ⟨37, 38⟩),
     (.typeReference, ⟨43, 44⟩), (.identifier, ⟨43, 44⟩)] := by decide +kernel

private def expression (e : Node) : Node :=
  .mk e.span .expressionStatement (.child e .nil) {}

private def file (name text : String) (stmt : Node) (flags : Flags := {}) : String × String × Node :=
  let stop := text.toUTF8.size
  let eof := Node.mk ⟨stop, stop⟩ .endOfFileToken .nil {}
  let body := Fields.many ⟨⟨0, stmt.span.stop⟩, [stmt], false⟩ (.child eof .nil)
  (name, text, .mk ⟨0, stop⟩ .sourceFile body flags)

def files : List (String × String × Node) :=
  [file "access.ts" "a?.b!" (expression optionalAccess),
   file "tuple.ts" "type T = [x?: string]" tupleAlias,
   file "array.ts" "[,,x,]" (expression arrayHoles),
   file "literals.ts" "[null,true,false,0xF_F,0b1_0n,\"\\u{1F350}\\uD800\",/=x/g]" (expression literals),
   file "overload.ts" "declare function f(x: string): void;" ambientOverload,
   file "attributes.tsx" "<A/>" (expression emptyAttributes),
   file "text.tsx" "<A> \n </A>" (expression whiteChild),
   file "this.ts" "this" (expression thisValue),
   file "super.tsx" "super[x]" (expression superElement),
   file "dynamic.ts" "import(\"m\")" (expression dynamicImport) { possiblyContainsDynamicImport := true },
   file "instantiated.ts" "f<T>" (expression instantiated),
   file "genericCall.tsx" "f<T>(x)" (expression genericCall),
   file "optionalAfterTypes.ts" "f<T>?.(x)" (expression optionalAfterTypes),
   file "optionalBeforeTypes.tsx" "f?.<T>(x)" (expression optionalBeforeTypes),
   file "genericTag.tsx" "f<T>`x`" (expression genericTag),
   file "optionalGenericTag.ts" "f?.<>`x`" (expression optionalGenericTag),
   file "genericConstructor.ts" "new C<T>" (expression (genericConstructor none)),
   file "genericConstructorArgs.ts" "new C<T>()"
     (expression (genericConstructor (some ⟨⟨8, 10⟩, ⟨⟨9, 9⟩, [], false⟩⟩))),
   file "functionType.ts" "type F = () => void" (callableAlias plainFunctionType),
   file "emptyFunctionType.ts" "type F = <>() => void" (callableAlias emptyFunctionType),
   file "genericFunctionType.tsx" "type F = <T,>(x: T) => T" (callableAlias genericFunctionType),
   file "constructorType.ts" "type C = new () => C" (callableAlias concreteConstructorType),
   file "abstractConstructorType.tsx" "type C = /*🍐*/ abstract\nnew <>(x: T) => C"
     (callableAlias abstractConstructorType),
   file "target.ts" "new.target" (expression newTarget),
   file "meta.tsx" "import.meta" (expression importMeta) { possiblyContainsImportMeta := true },
   file "nestedMeta.ts" "[import.foo,f(import.m\\u0065ta),import.meta]" (expression nestedMeta)
     { possiblyContainsImportMeta := true },
   file "privateMeta.ts" "new.#\\u{61}" (expression privateMeta),
   file "groupedConditional.ts" "((a,b))?x:y" (expression groupedConditional),
   file "template.ts" "`a${x}\\u{1F350}${y}z`" (expression substitutions),
   file "tagged.tsx" "tag`a${x}\\8`" (expression tagged),
   file "plainTemplate.ts" "`ab\\n`" (expression plainTemplate)]

private def probe (name text : String) (ctx : Initial.Context) : String × String × Flags :=
  (name, text, .ofContext ctx)

def contexts : List (String × String × Flags) :=
  let ts := Initial.Context.forFile .ts false
  let tsx := Initial.Context.forFile .tsx false
  let body := ts.enter (.functionBody .asyncGenerator)
  let cls := body.enter (.classBody false)
  let header := ts.enter .disallowIn
  let inside := ts.enter .withStatement
  let dec := ts.enter .decorator
  let ty := ts.enter .type
  [probe "asyncParam.ts" "async function f(subject){}" (ts.enter (.parameters .asyncFunction)),
   probe "asyncBody.ts" "async function f(){subject}" (ts.enter (.functionBody .asyncFunction)),
   probe "generatorParam.ts" "function* f(subject){}" (ts.enter (.parameters .generator)),
   probe "generatorBody.ts" "function* f(){subject}" (ts.enter (.functionBody .generator)),
   probe "bothParam.ts" "async function* f(subject){}" (ts.enter (.parameters .asyncGenerator)),
   probe "bothBody.ts" "async function* f(){subject}" body,
   probe "escaped.ts" "async function* f(){s\\u{75}bject}" body,
   probe "nested.ts" "async function* f(){function g(){subject}}"
     (body.enter (.functionBody .ordinary)),
   probe "arrow.ts" "async function* f(){const g=()=>subject}" (body.enter (.conciseArrow false)),
   probe "asyncArrow.ts" "async function* f(){const g=async()=>subject}"
     (body.enter (.conciseArrow true)),
   probe "computed.ts" "async function* f(){class C { [subject] = x }}" cls,
   probe "field.ts" "async function* f(){class C { x = subject }}" (cls.enter .fieldInitializer),
   probe "static.ts" "async function* f(){class C {static {subject}}}" (cls.enter .staticBlock),
   probe "ambient.d.ts" "interface subject {}" (.forFile .dts false),
   probe "declare.ts" "declare class subject {}" (ts.enter .ambient),
   probe "operand.ts" "with (subject) {}" ts,
   probe "with.ts" "with (x) {subject}" inside,
   probe "withFunction.ts" "with (x) {async function f(){subject}}"
     (inside.enter (.functionBody .asyncFunction)),
   probe "for.ts" "for (subject;;);" header,
   probe "parens.ts" "for ((subject);;);" (header.enter .allowIn),
   probe "true.ts" "for (a ? subject : b;;);" (header.enter .conditionalTrue),
   probe "false.ts" "for (a ? b : subject;;);" header,
   probe "decorator.ts" "@subject class C {}" dec,
   probe "expression.ts" "@(subject) class C {}" (dec.enter .expression),
   probe "bound.ts" "type T = X extends infer subject ? X : Y" (ty.enter .conditionalBound),
   probe "arm.ts" "type T = X extends infer U ? subject : Y" (ty.enter .conditionalArm),
   probe "type.ts" "async function* f(){type T = subject}" (body.enter .type),
   probe "jsx.tsx" "async function* f(){return <A>{subject}</A>}"
     (tsx.enter (.functionBody .asyncGenerator)),
   probe "jsxFor.tsx" "for (x = <A>{subject}</A>;;);" (tsx.enter .disallowIn)]

end Spec.TypeScript.Full.Examples
