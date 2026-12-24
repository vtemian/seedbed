import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ForAhead
import Spec.TypeScript.Full.SpreadRun

namespace Spec.TypeScript.Full

open Initial

def forBindingReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  if forAhead src ctx pos then
    bindReply (cutReply pos (call .declaration_list (ctx.enter .disallowIn) pos))
      fun decls q => .hit (restoreListFlags ctx decls) q {}
  else .fail .miss

variable {src : Read.Input} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

private theorem variableList_kind {r : Rule} {kind : DeclarationKind} {first : Body r Token} :
    Produces (variableList kind first) (fun n => n.kind = .variableDeclarationList) :=
  Produces.build (by rintro _ ⟨_, _, _⟩; rfl)

private theorem declarationList_kind :
    Produces declarationList (fun n => n.kind = .variableDeclarationList) :=
  .choice (.tag variableList_kind)
    (.choice (.tag variableList_kind)
      (.choice (.tag variableList_kind)
        (.choice (.tag (.ofRule usingDeclaration (by intros; rfl) (.tag variableList_kind)))
          (.tag (.ofRule awaitUsingDeclaration (by intros; rfl) (.tag variableList_kind))))))

theorem incremental_declaration_list_kind {v : Node} {stop : Nat} {tr : Derivation}
    (hit : Read.run (incremental extra) src d .declaration_list ctx pos = .hit v stop tr) :
    v.kind = .variableDeclarationList :=
  Produces.runHit declarationList (by intros; rfl) declarationList_kind (incremental_hit_full hit)

theorem run_incremental_for_binding (d : Nat) (on : extra .for_binding = true) :
    Read.run (incremental extra) src (d + 1) .for_binding ctx pos =
      markReply .for_binding "declaration" pos
        (forBindingReply src ctx pos (Read.run (incremental extra) src d)) := by
  rw [Read.incremental_step (body := forBinding) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos forBinding = _
  rw [forBinding, Doc.eval_tag, ite_eq_left (by rfl)]
  simp only [Doc.eval_importMap, Doc.eval_seq, eval_forAhead (src := src), Doc.eval_cut, Doc.eval_within, Doc.eval_ref,
    bindReply_assoc, bindReply_pure, forBindingReply]
  split <;> first | rfl | rw [bindReply_pure]

theorem run_incremental_for_init (d : Nat) (on : extra .for_init = true) :
    Read.run (incremental extra) src (d + 1) .for_init ctx pos =
      choiceReply (markReply .for_init "binding" pos
        (Read.run (incremental extra) src d .for_binding ctx pos))
        (markReply .for_init "expression" pos
          (Read.run (incremental extra) src d .expression (ctx.enter .disallowIn) pos)) := by
  rw [Read.incremental_step (body := forInit) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos forInit = _
  simp only [forInit, Doc.eval_choice, Doc.eval_tag, Doc.eval_within, Doc.eval_ref]
  rfl

end Spec.TypeScript.Full
