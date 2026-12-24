import Lean.Data.Json
import Spec.TypeScript.Lexical.Projection
import Spec.TypeScript.Full.ModifierEval
import Spec.TypeScript.Full.TypeKeywordEval
import Spec.TypeScript.Full.Operator

open Lean Spec.TypeScript Spec.TypeScript.Full

private def namesOf (typeName : Name) : Elab.Tactic.TacticM Unit := do
  let info ← getConstInfoInduct typeName
  Elab.Tactic.closeMainGoal `namesOf (toExpr (info.ctors.map (·.getString!)))

private def recipes : List String := by run_tac namesOf ``Derived
private def constructors : List String := by run_tac namesOf ``Spec.TypeScript.Full.Kind

private theorem recipes_total (d : Derived) : d.ctorIdx < recipes.length := by
  cases d <;> decide +kernel

private theorem kinds_total (k : Spec.TypeScript.Full.Kind) : k.ctorIdx < constructors.length := by
  cases k <;> decide +kernel

private def slotForm : Slot → String
  | .child _ => "child"
  | .optional _ => "optional"
  | .many _ => "many"
  | .optionalMany _ => "optionalMany"
  | .flag _ => "flag"
  | .token .. => "token"
  | .optionalToken .. => "optionalToken"
  | .derived .. => "derived"

private def slotJson (s : Slot) : Json :=
  let extra := match s with
    | .token _ ts | .optionalToken _ ts => [("choices", toJson (ts.map TokenKind.name))]
    | .derived _ d => [("recipe", toJson (recipes.get ⟨d.ctorIdx, recipes_total d⟩))]
    | _ => []
  Json.mkObj ([("form", toJson (slotForm s)), ("role", toJson s.name)] ++ extra)

private def layoutJson (k : Spec.TypeScript.Full.Kind) : Json :=
  Json.mkObj [("tag", toJson k.name),
    ("ctor", toJson (constructors.get ⟨k.ctorIdx, kinds_total k⟩)),
    ("slots", toJson (k.layout.map slotJson))]

private def choice (t : TokenKind) (k : Spec.TypeScript.Full.Kind) : Json :=
  Json.mkObj [("token", toJson t.name), ("tag", toJson k.name)]

def main : IO Unit := do
  let selectors := Json.mkObj [
    ("Modifier", toJson ((modifierKeywords ++ [staticModifier]).map fun x => choice x.token x.kind)),
    ("KeywordType", toJson (primitiveKeywords.map fun x => choice x.token x.kind)),
    ("Operator", toJson (BinaryOp.all.map fun op => choice op.token op.kind))]
  IO.println (Json.mkObj [("layouts", toJson (kinds.map layoutJson)),
    ("selectors", selectors), ("tokens", toJson (tokenKinds.map TokenKind.name))]).compress
