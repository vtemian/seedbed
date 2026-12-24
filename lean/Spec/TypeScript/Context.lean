import Spec.TypeScript.FileKind

namespace Spec.TypeScript.Initial

inductive JsxEntry where
  | expression
  | unary
  | attribute
  | child (parent : List (String × Source))
  deriving DecidableEq, Repr

def JsxEntry.goal : JsxEntry → Goal
  | .expression | .unary => .normal
  | .attribute => .jsxAttribute
  | .child _ => .jsxChild

structure ClassMemberFlags where
  isAsync : Bool := false
  declared : Bool := false
  accessor : Bool := false
  deriving DecidableEq, Repr

structure ContextFlags where
  ambient : Bool := false
  externalModule : Bool := false
  strict : Bool := false
  topLevel : Bool := true
  allowIn : Bool := true
  yieldContext : Bool := false
  awaitContext : Bool := false
  parameterOuterAwait : Bool := false
  declarationExport : Option Bool := none
  asyncModifier : Bool := false
  permitConstModifier : Bool := false
  stopAtStaticBlock : Bool := false
  classMember : Option ClassMemberFlags := none
  jsxEntry : JsxEntry := .expression
  allowReturn : Bool := false
  allowArrowReturn : Bool := true
  decorator : Bool := false
  allowConditionalType : Bool := true
  inWithStatement : Bool := false
  typeProbe : Bool := false
  inJSDoc : Bool := false
  deriving DecidableEq, Repr

structure Context where
  mode : Mode
  flags : ContextFlags
  deriving DecidableEq, Repr

namespace Context

abbrev root (mode : Mode) : Context := ⟨mode, {}⟩

def permitsReference (ctx : Context) (kind : TokenKind) : Bool :=
  !(ctx.flags.awaitContext && kind == .kwAwait || ctx.flags.yieldContext && kind == .kwYield)

def forFile (kind : FileKind) (externalModule : Bool) : Context :=
  ⟨kind.mode, {
    ambient := kind.ambient
    externalModule := externalModule
    strict := externalModule }⟩

theorem root_eq (mode : Mode) : root mode = forFile (.ofMode mode) false := by
  cases mode <;> rfl

theorem forFile_mode (kind : FileKind) (externalModule : Bool) :
    (forFile kind externalModule).mode = kind.mode := rfl

theorem forFile_await (kind : FileKind) (externalModule : Bool) :
    (forFile kind externalModule).flags.awaitContext = false := rfl

example : forFile .mts false = root .ts := by decide
example : (forFile .cts true).flags =
    { externalModule := true, strict := true } := by decide
example : (forFile .dmts true).flags =
    { ambient := true, externalModule := true, strict := true } := by decide
example : (forFile .tsx true).mode = .tsx := by decide

end Context

end Spec.TypeScript.Initial
