import Spec.TypeScript.Full.ForAhead
import Spec.TypeScript.Full.SpreadRun

namespace Spec.TypeScript.Full

open Initial

def forBindingReply (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  if forAhead src ctx pos then
    bindReply (cutReply pos (call .declaration_list (ctx.enter .disallowIn) pos))
      fun decls q => .hit (restoreListFlags ctx decls) q {}
  else .fail .miss

variable {src : Source} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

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
    (hit : run (incremental extra) src d .declaration_list ctx pos = .hit v stop tr) :
    v.kind = .variableDeclarationList :=
  Produces.runHit declarationList (by intros; rfl) declarationList_kind (incremental_hit_full hit)

theorem run_incremental_for_binding (d : Nat) (on : extra .for_binding = true) :
    run (incremental extra) src (d + 1) .for_binding ctx pos =
      markReply .for_binding "declaration" pos
        (forBindingReply src ctx pos (run (incremental extra) src d)) := by
  rw [run, incremental_step (body := forBinding) on rfl]
  change eval src (run (incremental extra) src d) ctx pos forBinding = _
  rw [forBinding, eval_tag, ite_eq_left (by rfl)]
  simp only [eval_importMap, eval_seq, eval_forAhead, eval_cut, eval_within, eval_ref,
    bindReply_assoc, bindReply_pure, forBindingReply]
  split <;> first | rfl | rw [bindReply_pure]

theorem run_incremental_for_init (d : Nat) (on : extra .for_init = true) :
    run (incremental extra) src (d + 1) .for_init ctx pos =
      choiceReply (markReply .for_init "binding" pos
        (run (incremental extra) src d .for_binding ctx pos))
        (markReply .for_init "expression" pos
          (run (incremental extra) src d .expression (ctx.enter .disallowIn) pos)) := by
  rw [run, incremental_step (body := forInit) on rfl]
  change eval src (run (incremental extra) src d) ctx pos forInit = _
  simp only [forInit, eval_choice, eval_tag, eval_within, eval_ref]
  rfl

end Spec.TypeScript.Full
