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

def groupAfterRest (src : Source) (d : Nat) (ctx : Context) (start : Nat)
    (seen : Bool) (rest : Reply (Items Node)) : Reply (Items Node) :=
  match rest with
  | .fail why => .fail why
  | .hit xs q tr =>
    if seen then .hit xs q tr
    else prependReply tr (groupLast start q xs.values (run grammar src d .modifier_list ctx q))

def groupTrailing (src : Source) (d : Nat) (ctx : Context) (start pos : Nat)
    (seen : Bool) (values : List Node) (answer : Reply (Items Node)) : Reply (Items Node) :=
  match answer with
  | .fail .miss => groupEnd start pos values
  | .fail why => .fail why
  | .hit xs q tr =>
    prependReply tr (groupAfterRest src d ctx start seen
      (modifierRest src ctx q d start (values ++ xs.values) (src.length - q + 1)))

def groupKeywords (src : Source) (d : Nat) (extra : Rule → Bool) (ctx : Context)
    (start pos : Nat) (front : Option (List Node)) : Reply (Items Node) :=
  match run grammar src d .modifier_list ctx pos with
  | .fail .miss =>
    match front with
    | none => .fail .miss
    | some xs => groupEnd start pos xs
  | .fail why => .fail why
  | .hit xs q tr =>
    prependReply tr (groupTrailing src d ctx start q (xs.values.any isStaticModifier)
      (front.getD [] ++ xs.values) (run (incremental extra) src d .decorator_list ctx q))

def modifierGroupsReply (src : Source) (d : Nat) (extra : Rule → Bool) (ctx : Context)
    (pos : Nat) : Reply (Items Node) :=
  match run (incremental extra) src d .decorator_list ctx pos with
  | .fail .miss => groupKeywords src d extra ctx pos pos none
  | .fail why => .fail why
  | .hit xs q tr => prependReply tr (groupKeywords src d extra ctx pos q (some xs.values))

variable {src : Source} {ctx : Context} {pos start d : Nat} {r : Rule} {extra : Rule → Bool}

theorem incremental_modifier_list (d : Nat) :
    run (incremental extra) src d .modifier_list ctx pos = run grammar src d .modifier_list ctx pos := by
  rw [run, incremental_available rfl]
  rfl

private theorem eval_incremental_nonStatic :
    eval src (run (incremental extra) src d) ctx pos (nonStaticModifier (r := r)) =
      nonStaticModifierReply src ctx pos d := by
  rw [← eval_nonStaticModifier (r := r)]
  simp only [nonStaticModifier, eval_map, eval_seq, eval_ref,
    show run (incremental extra) src d .modifier = run grammar src d .modifier from
      incremental_available rfl]
  rw [eval, eval, eval, eval]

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
      (eval src (run (incremental extra) src d) ctx pos (keywordGroups (r := r))) =
      groupKeywords src d extra ctx start pos front := by
  simp only [keywordGroups, eval_map, eval_suffix, eval_seq, eval_ref, eval_opt,
    incremental_modifier_list, bindReply_assoc, bindReply_pure, groupKeywords]
  cases run grammar src d .modifier_list ctx pos with
  | fail why => cases why <;> rfl
  | hit first q tr =>
    simp only [trailingModifiers, eval_map, eval_seq, eval_ref, eval_many, eval_incremental_nonStatic,
      bindReply_assoc, bindReply_pure, bindReply]
    cases run (incremental extra) src d .decorator_list ctx q with
    | fail why =>
      cases why <;> simp [optReply, groupTrailing, groupEnd, wrapKeywords, prependReply, Derivation.append]
    | hit ys p hd =>
      simp only [groupTrailing, modifierRest]
      cases more : gather (fun n => nonStaticModifierReply src ctx n d) p (src.length - p + 1) with
      | fail why =>
        have ne : why ≠ .miss := by
          intro eq
          subst why
          exact modifierRest_committed (src := src) (ctx := ctx) (pos := p) (d := d)
            (start := start) (values := []) (fuel := src.length - p + 1) (by rw [modifierRest, more])
        cases why <;> first | contradiction | rfl
      | hit ns e hn =>
        cases first.values.any isStaticModifier with
        | true =>
          simp [optReply, groupAfterRest, wrapKeywords, prependReply, Derivation.append]
        | false =>
          simp only [optReply, Option.isSome_some, Bool.not_false, Bool.and_self, ↓reduceIte,
            groupAfterRest, Bool.false_eq_true]
          cases run grammar src d .modifier_list ctx e with
          | fail why =>
            cases why <;> simp [optReply, groupLast, groupEnd, wrapKeywords, prependReply,
              Derivation.append]
          | hit =>
            simp [optReply, groupLast, wrapKeywords, prependReply, Derivation.append]

theorem eval_modifierGroups :
    eval src (run (incremental extra) src d) ctx pos (modifierGroups (r := r)) =
      modifierGroupsReply src d extra ctx pos := by
  simp only [modifierGroups, eval_map, eval_seq, eval_choice, eval_here, eval_ref, eval_opt,
    bindReply_assoc, bindReply_pure, modifierGroupsReply]
  cases run (incremental extra) src d .decorator_list ctx pos with
  | fail why =>
    cases why <;> try rfl
    rw [← eval_keywordGroups (r := r)]
    cases eval src (run (incremental extra) src d) ctx pos (keywordGroups (r := r)) with
    | fail why => cases why <;> rfl
    | hit => simp [bindReply, choiceReply, wrapKeywords, Derivation.append]
  | hit xs q tr =>
    rw [← eval_keywordGroups (r := r)]
    cases eval src (run (incremental extra) src d) ctx q (keywordGroups (r := r)) with
    | fail why =>
      cases why <;> simp [optReply, bindReply, choiceReply, groupEnd, wrapKeywords,
        prependReply, Derivation.append]
    | hit => simp [optReply, bindReply, choiceReply, wrapKeywords, prependReply, Derivation.append]

end Spec.TypeScript.Full
