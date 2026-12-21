import Spec.TypeScript.FileKind

namespace Spec.TypeScript.Initial

structure ContextFlags where
  ambient : Bool := false
  externalModule : Bool := false
  strict : Bool := false
  topLevel : Bool := true
  allowIn : Bool := true
  yieldContext : Bool := false
  awaitContext : Bool := false
  allowReturn : Bool := false
  decorator : Bool := false
  allowConditionalType : Bool := true
  deriving DecidableEq, Repr

structure Context where
  mode : Mode
  flags : ContextFlags
  deriving DecidableEq, Repr

namespace Context

abbrev root (mode : Mode) : Context := ⟨mode, {}⟩

def forFile (kind : FileKind) (externalModule : Bool) : Context :=
  ⟨kind.mode, {
    ambient := kind.ambient
    externalModule := externalModule
    strict := externalModule
    awaitContext := kind.reparseAwait externalModule true }⟩

theorem root_eq (mode : Mode) : root mode = forFile (.ofMode mode) false := by
  cases mode <;> rfl

theorem forFile_mode (kind : FileKind) (externalModule : Bool) :
    (forFile kind externalModule).mode = kind.mode := rfl

theorem forFile_await (kind : FileKind) (externalModule : Bool) :
    (forFile kind externalModule).flags.awaitContext = true ↔
      externalModule = true ∧ kind.ambient = false := by
  simp [forFile, FileKind.reparseAwait]

example : forFile .mts false = root .ts := by decide
example : (forFile .cts true).flags =
    { externalModule := true, strict := true, awaitContext := true } := by decide
example : (forFile .dmts true).flags =
    { ambient := true, externalModule := true, strict := true } := by decide
example : (forFile .tsx true).mode = .tsx := by decide

end Context

end Spec.TypeScript.Initial
