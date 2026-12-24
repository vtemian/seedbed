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
  let found := fileModuleIndicator src [statement n]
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

private def fileIndicator (text : String) : Option (Option (Kind × Span)) :=
  let src := Initial.ascii text
  match Initial.run grammar src 70 .statement_list (.root .tsx) 0 with
  | .hit statements stop _ =>
    if stop == src.length then
      some ((fileModuleIndicator src statements.values).map fun n => (n.kind, n.span))
    else none
  | .fail _ => none

example : fileIndicator "import.meta; export {}; import 'm';" =
    some (some (.exportDeclaration, ⟨13, 23⟩)) := by decide +kernel
example : fileIndicator "import X=A.B;" = some none := by decide +kernel
example : fileIndicator "const x=1;" = some none := by decide +kernel
example : fileIndicator "export const x=1;" =
    some (some (.variableStatement, ⟨0, 17⟩)) := by decide +kernel
example : fileIndicator "namespace N { export let x:T; }" = some none := by decide +kernel
example : fileIndicator "import X=require('m');" =
    some (some (.importEqualsDeclaration, ⟨0, 22⟩)) := by decide +kernel
example : fileIndicator "export import X=A.B;" =
    some (some (.importEqualsDeclaration, ⟨0, 20⟩)) := by decide +kernel
example : fileIndicator "export as namespace Lib;" = some none := by decide +kernel
example : fileIndicator "namespace N { export type T=number; }" = some none := by decide +kernel
example : fileIndicator "namespace N { import.meta; }" =
    some (some (.metaProperty, ⟨14, 25⟩)) := by decide +kernel
example : fileIndicator "export type T=number;" =
    some (some (.typeAliasDeclaration, ⟨0, 21⟩)) := by decide +kernel
example : fileIndicator "import('m');" = some none := by decide +kernel
example : fileIndicator "import 'm';" =
    some (some (.importDeclaration, ⟨0, 11⟩)) := by decide +kernel
example : fileIndicator "export = x;" =
    some (some (.exportAssignment, ⟨0, 11⟩)) := by decide +kernel

end Spec.TypeScript.Full.ModuleIndicatorExamples
