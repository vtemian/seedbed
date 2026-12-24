import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.DeclarationGroupRun

namespace Spec.TypeScript.Full

open Initial

def localDeclarationReply (src : Read.Input) (ctx : Context) (pos d : Nat)
    (extra : Rule → Bool) : Reply Node :=
  let call := Read.run (incremental extra) src d
  choiceReply (declarationWork src call ctx pos ⟨none, false, false⟩)
    (declarationGroups src call ctx pos false (modifierGroupsReply src d extra ctx pos))

def declarationReply (src : Read.Input) (ctx : Context) (pos d : Nat)
    (extra : Rule → Bool) : Reply Node :=
  if declarationAhead src ctx pos then
    markReply .declaration "statement" pos
      (choiceReply (Read.run (incremental extra) src d .exported_declaration ctx pos)
        (localDeclarationReply src ctx pos d extra))
  else .fail .miss

private theorem keep_declaration (a : Reply Node) :
    bindReply a (fun n p => .hit n p {}) = a := by
  cases a <;> simp [bindReply, Derivation.append]

theorem run_incremental_declaration {src : Read.Input} {ctx : Context} {pos : Nat}
    {extra : Rule → Bool} (d : Nat) (on : extra .declaration = true) :
    Read.run (incremental extra) src (d + 1) .declaration ctx pos = declarationReply src ctx pos d extra := by
  rw [Read.incremental_step (body := declaration) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos declaration = _
  rw [declaration, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_map, Doc.eval_seq, eval_declarationStart (src := src),
    declarationReply]
  cases declarationAhead src ctx pos
  · rfl
  simp only [declarationCheck, ↓reduceIte, bindReply_pure, Doc.eval_choice, Doc.eval_ref,
    eval_declarationWorker (src := src) ⟨none, false, false⟩, eval_localGroups (src := src), localDeclarationReply]
  rw [bindReply_assoc]
  simp only [bindReply_pure, keep_declaration]

end Spec.TypeScript.Full
