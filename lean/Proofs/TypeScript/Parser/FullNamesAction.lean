import Proofs.TypeScript.Parser.FullNamesBody
import Proofs.TypeScript.Parser.FullCallTarget
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.names

open Spec.TypeScript

private def completeAction (question : Option Full.Node) : Full.Access → Bool
  | .nonNull => true
  | .property n | .element n | .tagged n => question.toList.all Full.Node.completeNames && n.completeNames
  | .call args => question.toList.all Full.Node.completeNames && args.values.all Full.Node.completeNames
  | .genericCall types args => question.toList.all Full.Node.completeNames &&
    (types.values.all Full.Node.completeNames && args.values.all Full.Node.completeNames)
  | .genericTagged types n => question.toList.all Full.Node.completeNames &&
    (types.values.all Full.Node.completeNames && n.completeNames)
  | .instantiation types => types.values.all Full.Node.completeNames

private theorem built (flags : Full.Flags) (q : Option Full.Node) (left : Full.Node)
    (v : Full.Access) (stop : Nat) :
    (Full.Suffix.build flags q left ⟨v, stop⟩).completeNames =
      (left.completeNames && completeAction q v) := by
  have present (n : Full.Node) : left.callTarget (some n) = (left, none) := rfl
  cases v <;> cases q <;> rw [Full.Suffix.build] <;> erw [Full.Node.completeNames_mk]
  all_goals
    simp [completeAction, present, Full.Fields.children, ← Bool.and_assoc, Full.Node.callTarget_complete,
      show (Full.Kind.propertyAccessExpression != Full.Kind.identifier) = true by rfl,
      show (Full.Kind.elementAccessExpression != Full.Kind.identifier) = true by rfl,
      show (Full.Kind.callExpression != Full.Kind.identifier) = true by rfl,
      show (Full.Kind.taggedTemplateExpression != Full.Kind.identifier) = true by rfl,
      show (Full.Kind.expressionWithTypeArguments != Full.Kind.identifier) = true by rfl,
      show (Full.Kind.nonNullExpression != Full.Kind.identifier) = true by rfl] <;> rfl

variable {src : Source} {t : Table} {table : full.Table} {q : Option NodeId}
  {question : Option Full.Node} {a : Access} {v : Full.Access}

private theorem Valid.action_tail (h : Valid t table) (hq : resolveOptional table q = some question)
    (ha : resolveAccess src table a = some v) :
    Agrees t.base.val (readAction t q a) (completeAction question v) := by
  cases a with
  | NonNull => cases ha; rfl
  | Property | Element =>
    obtain ⟨_, hi, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact (h.optional hq).combine (h.child hi)
  | Call types args =>
    cases types with
    | none =>
      obtain ⟨_, hi, rfl⟩ := Option.map_eq_some_iff.mp ha
      exact (h.optional hq).combine (h.items hi)
    | some types =>
      obtain ⟨ts, ht, rest⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨_, hi, rfl⟩ := Option.map_eq_some_iff.mp rest
      have typesOk := h.optionalItems (xs := some types) (nodes := some ts) (src := src)
        (by rw [resolveOptionalItems, ht]; rfl)
      simpa [readAction, completeAction] using! (h.optional hq).combine (typesOk.combine (h.items hi))
  | Tagged types tag =>
    cases types with
    | none =>
      obtain ⟨_, hi, rfl⟩ := Option.map_eq_some_iff.mp ha
      exact (h.optional hq).combine (h.child hi)
    | some types =>
      obtain ⟨ts, ht, rest⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨_, hi, rfl⟩ := Option.map_eq_some_iff.mp rest
      have typesOk := h.optionalItems (xs := some types) (nodes := some ts) (src := src)
        (by rw [resolveOptionalItems, ht]; rfl)
      simpa [readAction, completeAction] using! (h.optional hq).combine (typesOk.combine (h.child hi))

theorem Valid.action (h : Valid t table) {e : NodeId} {left : Full.Node} {flags : Full.Flags}
    {stop : Nat} (hl : resolve table e = some left) (hq : resolveOptional table q = some question)
    (ha : resolveAccess src table a = some v) :
    let k := combined (lookup t e).all (readAction t q a)
    Matches t.base.val ⟨k, k⟩ (Full.Suffix.build flags question left ⟨v, stop⟩) := by
  apply matches_plain
  · cases v <;> rfl
  rw [built]
  exact (h.child hl).combine (h.action_tail hq ha)

end seedbed_typescript.parser.full.names
