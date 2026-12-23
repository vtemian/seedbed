import Spec.TypeScript.Full.Stage

namespace Spec.TypeScript.Full

open Initial

def incremental (extra : Rule → Bool) : Grammar Value :=
  Graph.restrict grammar (fun r => available r || extra r)

variable {extra : Rule → Bool} {src : Source} {depth : Nat} {entry : Option Nat}
  {r : Rule} {ctx : Context} {pos : Nat}

theorem incremental_available (ha : available r = true) :
    runFrom (incremental extra) src depth entry r = runFrom grammar src depth entry r := by
  have same : ∀ s, available s = true → grammar s = incremental extra s := by
    intro s hs
    simp [incremental, Graph.restrict, hs]
  exact (Graph.runFrom_congr stage_closed same depth entry ha).symm

theorem incremental_pending (ha : available r = false) (he : extra r = false) :
    runFrom (incremental extra) src depth entry r ctx pos =
      if depth = 0 then .fail .exhausted else .fail (.pending r) := by
  have off : incremental extra r = none := by simp [incremental, Graph.restrict, ha, he]
  cases depth with
  | zero => rfl
  | succ d => simp only [runFrom, off, Nat.succ_ne_zero, ↓reduceIte]

theorem incremental_step (he : extra r = true) {body : Grammar.body Value r}
    (hb : grammar r = some body) :
    runFrom (incremental extra) src (depth + 1) entry r ctx pos =
      eval src (runFrom (incremental extra) src depth (jsdocEntry entry r pos)) ctx pos
        (body.inJSDoc (jsdocEntry entry r pos)) := by
  have on : incremental extra r = some body := by simp [incremental, Graph.restrict, he, hb]
  simp only [runFrom, on]

theorem incremental_induction (extra : Rule → Bool) (C : Nat → Rule → Prop)
    (base : ∀ r, C 0 r)
    (leaf : ∀ d r, available r = true → C (d + 1) r)
    (pending : ∀ d r, available r = false → extra r = false → C (d + 1) r)
    (step : ∀ d, (∀ s, C d s) → ∀ r, available r = false → extra r = true → C (d + 1) r) :
    ∀ d r, C d r := by
  intro d
  induction d with
  | zero => exact base
  | succ d ih =>
    intro r
    cases ha : available r with
    | true => exact leaf d r ha
    | false =>
      cases he : extra r with
      | true => exact step d ih r ha he
      | false => exact pending d r ha he

end Spec.TypeScript.Full
