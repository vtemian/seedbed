import Spec.TypeScript.Full.DeclarationBare
import Spec.TypeScript.Full.DeclarationWorkerRun

namespace Spec.TypeScript.Full

open Initial

def declarationApply (ms : Items Node) (ambient : Bool) (pos : Nat) : Reply Node → Reply Node
  | .fail .miss => .fail (.syntaxError pos)
  | .fail reason => .fail reason
  | .hit n stop tr => .hit (declarationModifiers (styledModifiers ms ambient) n) stop tr

def declarationSelected (src : Source) (call : Call Value) (ctx : Context)
    (ms : Items Node) (pos : Nat) (tr : Derivation) : Reply Node :=
  let style := declarationStyle ms
  prependReply tr (declarationApply ms style.ambient pos
    (declarationWork src call (style.scope ctx) pos style))

private def pickDeclaration (src : Source) (call : Call Value) (ctx : Context)
    (exported : Option Bool) : Reply (Items Node) → Reply Node
  | .fail e => .fail e
  | .hit ms pos tr =>
    if (declarationStyle ms).exported = exported then declarationSelected src call ctx ms pos tr
    else .fail .miss

variable {src : Source} {call : Call Value} {ctx : Context} {pos d : Nat} {r : Rule}
  {extra : Rule → Bool}

private theorem guarded_hit (style : DeclarationStyle) (ms : Items Node)
    (tr : Derivation) (next : Items Node → Nat → Reply Node)
    (h : next ms pos = declarationApply ms style.ambient pos
        (declarationWork src call (style.scope ctx) pos style)) :
    bindReply
      (if ((exportModifier ms == style.exported &&
        (ms.values.any (fun n => n.kind == .declareKeyword)) == style.ambient) &&
        (ms.values.any (fun n => n.kind == .asyncKeyword)) == style.isAsync)
       then (.hit ms pos tr : Reply (Items Node)) else .fail .miss) next =
      if (declarationStyle ms).exported = style.exported ∧
          (declarationStyle ms).ambient = style.ambient ∧
          (declarationStyle ms).isAsync = style.isAsync then
        declarationSelected src call ctx ms pos tr
      else .fail .miss := by
  simp only [beq_iff_eq, Bool.and_eq_true, and_assoc]
  split
  next ok =>
    have same : declarationStyle ms = style := by
      simp only [declarationStyle, ok.1, ok.2.1, ok.2.2]
    rw [same, ite_eq_left (by exact ⟨rfl, rfl, rfl⟩), declarationSelected, same]
    simp only [bindReply, h]
    cases declarationApply ms style.ambient pos
        (declarationWork src call (style.scope ctx) pos style) <;> rfl
  next no =>
    rw [ite_eq_right (by exact no)]
    rfl

private theorem eval_modifiedOne (ex : Option Bool) (amb asy : Bool) :
    eval (owner := r) src (run (incremental extra) src d) ctx pos
        (modifiedDeclaration ex amb asy) =
      match modifierGroupsReply src d extra ctx pos with
      | .fail e => .fail e
      | .hit ms q tr =>
        if (declarationStyle ms).exported = ex ∧
            (declarationStyle ms).ambient = amb ∧ (declarationStyle ms).isAsync = asy then
          declarationSelected src (run (incremental extra) src d) ctx ms q tr
        else .fail .miss := by
  rw [modifiedDeclaration, eval_map, eval_seq, eval, eval_modifierGroups]
  cases modifierGroupsReply src d extra ctx pos with
  | fail => rfl
  | hit ms q tr =>
    rw [bindReply_assoc]
    apply guarded_hit (src := src) (ctx := ctx) (call := run (incremental extra) src d)
      ⟨ex, asy, amb⟩ ms tr
    let work := declarationWorker (r := r) ex asy
    have answer :
        eval src (run (incremental extra) src d) ctx q
            (if amb then .within .ambient work else work) =
          declarationWork src (run (incremental extra) src d)
            ((DeclarationStyle.mk ex asy amb).scope ctx) q ⟨ex, asy, amb⟩ := by
      cases amb
      · exact eval_declarationWorker ⟨ex, asy, false⟩
      · exact eval_declarationWorker ⟨ex, asy, true⟩
    rw [eval_cut, answer]
    cases declarationWork src (run (incremental extra) src d)
        ((DeclarationStyle.mk ex asy amb).scope ctx) q ⟨ex, asy, amb⟩ with
    | fail why => cases why <;> rfl
    | hit => simp [bindReply, cutReply, declarationApply, styledModifiers, Derivation.append]

private theorem eval_modifiedStatement (ex : Option Bool) :
    eval (owner := r) src (run (incremental extra) src d) ctx pos (modifiedStatement ex) =
      pickDeclaration src (run (incremental extra) src d) ctx ex
        (modifierGroupsReply src d extra ctx pos) := by
  simp only [modifiedStatement, eval_choice, eval_modifiedOne]
  cases modifierGroupsReply src d extra ctx pos with
  | fail why => cases why <;> rfl
  | hit ms q tr =>
    by_cases ok : (declarationStyle ms).exported = ex
    · cases ha : (declarationStyle ms).ambient <;> cases hs : (declarationStyle ms).isAsync <;>
        simp only [ok, ha, hs, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and,
          pickDeclaration, ↓reduceIte] <;>
        cases declarationSelected src (run (incremental extra) src d) ctx ms q tr with
        | fail why => cases why <;> rfl
        | hit => rfl
    · simp [ok, pickDeclaration, choiceReply]

def declarationGroups (src : Source) (call : Call Value) (ctx : Context)
    (pos : Nat) (exported : Bool) : Reply (Items Node) → Reply Node
  | .fail e => .fail e
  | .hit ms q tr =>
    let ex := (declarationStyle ms).exported
    if ex.isSome = exported then
      match ex with
      | none => declarationSelected src call ctx ms q tr
      | some isDefault =>
        markReply .exported_declaration (if isDefault then "default" else "named") pos
          (declarationSelected src call ctx ms q tr)
    else .fail .miss

theorem eval_localGroups :
    eval (owner := r) src (run (incremental extra) src d) ctx pos (modifiedStatement none) =
      declarationGroups src (run (incremental extra) src d) ctx pos false
        (modifierGroupsReply src d extra ctx pos) := by
  rw [eval_modifiedStatement]
  cases modifierGroupsReply src d extra ctx pos with
  | fail => rfl
  | hit ms q tr =>
    simp only [pickDeclaration, declarationGroups]
    cases (declarationStyle ms).exported <;> rfl

theorem run_incremental_exported_declaration (d : Nat)
    (on : extra .exported_declaration = true) :
    run (incremental extra) src (d + 1) .exported_declaration ctx pos =
      declarationGroups src (run (incremental extra) src d) ctx pos true
        (modifierGroupsReply src d extra ctx pos) := by
  rw [run, incremental_step (body := exportedDeclaration) on rfl]
  change eval src (run (incremental extra) src d) ctx pos exportedDeclaration = _
  rw [exportedDeclaration, eval_choice, eval_tag, ite_eq_left (by rfl), eval_tag, ite_eq_left (by rfl),
    eval_modifiedStatement, eval_modifiedStatement]
  cases modifierGroupsReply src d extra ctx pos with
  | fail why => cases why <;> rfl
  | hit ms q tr =>
    simp only [pickDeclaration, declarationGroups]
    cases (declarationStyle ms).exported with
    | none => rfl
    | some isDefault =>
      cases isDefault
      · rfl
      cases declarationSelected src (run (incremental extra) src d) ctx ms q tr with
      | fail why => cases why <;> rfl
      | hit => rfl

end Spec.TypeScript.Full
