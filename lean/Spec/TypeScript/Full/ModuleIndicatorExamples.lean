import Spec.TypeScript.Full.ModuleIndicator
import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.ModuleIndicatorExamples

private def parse (src : Source) (pos : Nat) : Option Node :=
  match Initial.run grammar src 3 .meta_property (.root .ts) pos with
  | .hit n _ _ => some n
  | .fail _ => none

private def statement (expr : Node) : Node :=
  .mk expr.span .expressionStatement (.child expr .nil) {}

private def check (text : String) : Option (Bool × Option Span) := do
  let src := Initial.ascii text
  let n ← parse src 0
  let found := moduleIndicator src (fun _ => false) [statement n]
  return (Node.isImportMeta src n, found.map Node.span)

example : check "import.meta" = some (true, some ⟨0, 11⟩) := by decide +kernel
example : check "import.\\u006deta" = some (true, some ⟨0, 16⟩) := by decide +kernel
example : check " import . \\u{6d}eta" = some (true, some ⟨1, 19⟩) := by decide +kernel
example : check "new.meta" = some (false, none) := by decide +kernel
example : check "import.#meta" = some (false, none) := by decide +kernel
example : check "import.metadata" = some (false, none) := by decide +kernel
example : check "import.defer" = some (false, none) := by decide +kernel

private def select (explicit : Node → Bool) : Option (Kind × Span) := do
  let src := Initial.ascii "[import.meta]\nimport.meta"
  let first ← parse src 1
  let second ← parse src 13
  let array := Node.mk ⟨0, 13⟩ .arrayLiteralExpression
    (.many ⟨⟨1, 12⟩, [first], false⟩ (.flag false .nil)) {}
  let chosen ← moduleIndicator src explicit [statement array, statement second]
  return (chosen.kind, chosen.span)

example : select (fun _ => false) = some (.metaProperty, ⟨1, 12⟩) := by decide +kernel
example : select (fun n => n.kind == .arrayLiteralExpression) =
    some (.metaProperty, ⟨1, 12⟩) := by decide +kernel
example : select (fun n => n.span.start == 14) =
    some (.expressionStatement, ⟨14, 25⟩) := by decide +kernel
example : select (fun _ => true) = some (.expressionStatement, ⟨0, 13⟩) := by decide +kernel

end Spec.TypeScript.Full.ModuleIndicatorExamples
