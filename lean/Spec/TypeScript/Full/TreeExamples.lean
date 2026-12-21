import Spec.TypeScript.Full.Traversal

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

def ambientOverload : Node :=
  let flags : Flags := { ambient := true }
  let modifier := Node.mk ⟨0, 7⟩ .declareKeyword .nil flags
  let arg := Node.mk ⟨22, 28⟩ .stringKeyword .nil flags
  let param := Node.mk ⟨19, 28⟩ .parameter
    (.optionalMany none (.optional none (.child (ident 19 20 flags)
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

private def expression (e : Node) : Node :=
  .mk e.span .expressionStatement (.child e .nil) {}

private def file (name text : String) (stmt : Node) : String × String × Node :=
  let stop := text.toUTF8.size
  let eof := Node.mk ⟨stop, stop⟩ .endOfFileToken .nil {}
  let body := Fields.many ⟨⟨0, stmt.span.stop⟩, [stmt], false⟩ (.child eof .nil)
  (name, text, .mk ⟨0, stop⟩ .sourceFile body {})

def files : List (String × String × Node) :=
  [file "access.ts" "a?.b!" (expression optionalAccess),
   file "tuple.ts" "type T = [x?: string]" tupleAlias,
   file "array.ts" "[,,x,]" (expression arrayHoles),
   file "overload.ts" "declare function f(x: string): void;" ambientOverload,
   file "attributes.tsx" "<A/>" (expression emptyAttributes),
   file "text.tsx" "<A> \n </A>" (expression whiteChild)]

end Spec.TypeScript.Full.Examples
