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

def forFile (kind : FileKind) : Context := ⟨kind.mode, { ambient := kind.ambient }⟩

theorem root_eq (mode : Mode) : root mode = forFile (.ofMode mode) := by
  cases mode <;> rfl

theorem forFile_mode (kind : FileKind) :
    (forFile kind).mode = kind.mode := rfl

theorem forFile_await (kind : FileKind) :
    (forFile kind).flags.awaitContext = false := rfl

example : forFile .mts = root .ts := by decide
example : (forFile .cts).flags = {} := by decide
example : (forFile .dmts).flags = { ambient := true } := by decide
example : (forFile .tsx).mode = .tsx := by decide

end Context

end Spec.TypeScript.Initial
