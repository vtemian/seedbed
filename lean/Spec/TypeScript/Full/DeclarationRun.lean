import Spec.TypeScript.Full.DeclarationGroupRun

namespace Spec.TypeScript.Full

open Initial

def localDeclarationReply (src : Source) (ctx : Context) (pos d : Nat)
    (extra : Rule → Bool) : Reply Node :=
  let call := run (incremental extra) src d
  choiceReply (declarationWork src call ctx pos ⟨none, false, false⟩)
    (declarationGroups src call ctx pos false (modifierGroupsReply src d extra ctx pos))

def declarationReply (src : Source) (ctx : Context) (pos d : Nat)
    (extra : Rule → Bool) : Reply Node :=
  if declarationAhead src ctx pos then
    markReply .declaration "statement" pos
      (choiceReply (run (incremental extra) src d .exported_declaration ctx pos)
        (localDeclarationReply src ctx pos d extra))
  else .fail .miss

private theorem keep_declaration (a : Reply Node) :
    bindReply a (fun n p => .hit n p {}) = a := by
  cases a <;> simp [bindReply, Derivation.append]

theorem run_incremental_declaration {src : Source} {ctx : Context} {pos : Nat}
    {extra : Rule → Bool} (d : Nat) (on : extra .declaration = true) :
    run (incremental extra) src (d + 1) .declaration ctx pos = declarationReply src ctx pos d extra := by
  rw [run, incremental_step (body := declaration) on rfl]
  change eval src (run (incremental extra) src d) ctx pos declaration = _
  rw [declaration, eval_tag, ite_eq_left (by rfl), eval_map, eval_seq, eval_declarationStart,
    declarationReply]
  cases declarationAhead src ctx pos
  · rfl
  simp only [declarationCheck, ↓reduceIte, bindReply_pure, eval_choice, eval_ref,
    eval_declarationWorker ⟨none, false, false⟩, eval_localGroups, localDeclarationReply]
  rw [bindReply_assoc]
  simp only [bindReply_pure, keep_declaration]

end Spec.TypeScript.Full
