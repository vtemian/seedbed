import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadModifierList
import Spec.TypeScript.Full.ReadStage
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ModifierGroupBounds
import Spec.TypeScript.Suffix

namespace Spec.TypeScript.Full

open Initial

def groupEnd (start pos : Nat) (values : List Node) : Reply (Items Node) :=
  .hit ⟨⟨start, pos⟩, values, false⟩ pos {}

def groupLast (start pos : Nat) (values : List Node)
    (last : Reply (Items Node)) : Reply (Items Node) :=
  match last with
  | .fail .miss => groupEnd start pos values
  | .fail why => .fail why
  | .hit xs q tr => .hit ⟨⟨start, q⟩, values ++ xs.values, false⟩ q tr

def groupAfterRest (src : Read.Input) (d : Nat) (ctx : Context) (start : Nat)
    (seen : Bool) (rest : Reply (Items Node)) : Reply (Items Node) :=
  match rest with
  | .fail why => .fail why
  | .hit xs q tr =>
    if seen then .hit xs q tr
    else prependReply tr (groupLast start q xs.values (Read.run grammar src d .modifier_list ctx q))

def groupTrailing (src : Read.Input) (d : Nat) (ctx : Context) (start pos : Nat)
    (seen : Bool) (values : List Node) (answer : Reply (Items Node)) : Reply (Items Node) :=
  match answer with
  | .fail .miss => groupEnd start pos values
  | .fail why => .fail why
  | .hit xs q tr =>
    prependReply tr (groupAfterRest src d ctx start seen
      (Read.modifierRest src ctx q d start (values ++ xs.values) (src.bytes.length - q + 1)))

def groupKeywords (src : Read.Input) (d : Nat) (extra : Rule → Bool) (ctx : Context)
    (start pos : Nat) (front : Option (List Node)) : Reply (Items Node) :=
  match Read.run grammar src d .modifier_list ctx pos with
  | .fail .miss =>
    match front with
    | none => .fail .miss
    | some xs => groupEnd start pos xs
  | .fail why => .fail why
  | .hit xs q tr =>
    prependReply tr (groupTrailing src d ctx start q (xs.values.any isStaticModifier)
      (front.getD [] ++ xs.values) (Read.run (incremental extra) src d .decorator_list ctx q))

def modifierGroupsReply (src : Read.Input) (d : Nat) (extra : Rule → Bool) (ctx : Context)
    (pos : Nat) : Reply (Items Node) :=
  match Read.run (incremental extra) src d .decorator_list ctx pos with
  | .fail .miss => groupKeywords src d extra ctx pos pos none
  | .fail why => .fail why
  | .hit xs q tr => prependReply tr (groupKeywords src d extra ctx pos q (some xs.values))

variable {src : Read.Input} {ctx : Context} {pos start d : Nat} {r : Rule} {extra : Rule → Bool}

theorem incremental_modifier_list (d : Nat) :
    Read.run (incremental extra) src d .modifier_list ctx pos = Read.run grammar src d .modifier_list ctx pos := by
  rw [Read.incremental_available rfl]
  rfl

private theorem eval_incremental_nonStatic :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos (nonStaticModifier (r := r)) =
      Read.nonStaticModifierReply src ctx pos d := by
  rw [← Read.eval_nonStaticModifier (src := src) (r := r)]
  simp only [nonStaticModifier, Doc.eval_map, Doc.eval_seq, Doc.eval_ref,
    show Read.run (incremental extra) src d .modifier = Read.run grammar src d .modifier from
      Read.incremental_available rfl]
  rw [Doc.eval, Doc.eval, Doc.eval, Doc.eval]

private def wrapKeywords (start pos : Nat) (front : Option (List Node))
    (answer : Reply (List Node)) : Reply (Items Node) :=
  match answer with
  | .fail .miss =>
    match front with
    | none => .fail .miss
    | some xs => groupEnd start pos xs
  | .fail why => .fail why
  | .hit ys q tr => .hit ⟨⟨start, q⟩, front.getD [] ++ ys, false⟩ q tr

private theorem eval_keywordGroups (front : Option (List Node)) :
    wrapKeywords start pos front
      (Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos (keywordGroups (r := r))) =
      groupKeywords src d extra ctx start pos front := by
  simp only [keywordGroups, Doc.eval_map, Doc.eval_suffix, Doc.eval_seq, Doc.eval_ref, Doc.eval_opt,
    incremental_modifier_list, bindReply_assoc, bindReply_pure, groupKeywords]
  cases Read.run grammar src d .modifier_list ctx pos with
  | fail why => cases why <;> rfl
  | hit first q tr =>
    simp only [trailingModifiers, Doc.eval_map, Doc.eval_seq, Doc.eval_ref, Doc.eval_many, eval_incremental_nonStatic (src := src),
      bindReply]
    cases Read.run (incremental extra) src d .decorator_list ctx q with
    | fail why =>
      cases why <;> simp [optReply, groupTrailing, groupEnd, wrapKeywords, prependReply, Derivation.append]
    | hit ys p hd =>
      simp only [groupTrailing, Read.modifierRest]
      cases more : gather (fun n => Read.nonStaticModifierReply src ctx n d) p (src.bytes.length - p + 1) with
      | fail why =>
        have ne : why ≠ .miss := by
          intro eq
          subst why
          exact Read.modifierRest_committed (src := src) (ctx := ctx) (pos := p) (d := d)
            (start := start) (values := []) (fuel := src.bytes.length - p + 1) (by rw [Read.modifierRest, more])
        cases why <;> first | contradiction | rfl
      | hit ns e hn =>
        simp only [optReply, Option.isSome_some, Bool.true_and]
        cases first.values.any isStaticModifier with
        | true =>
          simp [groupAfterRest, wrapKeywords, prependReply, Derivation.append]
        | false =>
          simp only [Bool.not_false, ↓reduceIte, groupAfterRest, Bool.false_eq_true]
          cases Read.run grammar src d .modifier_list ctx e with
          | fail why =>
            cases why <;> simp [groupLast, groupEnd, wrapKeywords, prependReply,
              Derivation.append]
          | hit =>
            simp [groupLast, wrapKeywords, prependReply, Derivation.append]

theorem eval_modifierGroups :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos (modifierGroups (r := r)) =
      modifierGroupsReply src d extra ctx pos := by
  simp only [modifierGroups, Doc.eval_map, Doc.eval_seq, Doc.eval_choice, Doc.eval_here, Doc.eval_ref, Doc.eval_opt,
    bindReply_assoc, bindReply_pure, modifierGroupsReply]
  cases Read.run (incremental extra) src d .decorator_list ctx pos with
  | fail why =>
    cases why <;> try rfl
    rw [← eval_keywordGroups (src := src) (r := r)]
    cases Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos (keywordGroups (r := r)) with
    | fail why => cases why <;> rfl
    | hit => simp [bindReply, choiceReply, wrapKeywords, Derivation.append]
  | hit xs q tr =>
    simp only [bindReply]
    rw [← eval_keywordGroups (src := src) (r := r) (pos := q)]
    cases Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx q (keywordGroups (r := r)) with
    | fail why =>
      cases why <;> simp [optReply, choiceReply, groupEnd, wrapKeywords,
        prependReply, Derivation.append]
    | hit => simp [optReply, choiceReply, wrapKeywords, prependReply, Derivation.append]

end Spec.TypeScript.Full
