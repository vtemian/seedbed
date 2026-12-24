import Proofs.TypeScript.Parser.FullCheckGroup
import Proofs.TypeScript.Parser.FullCheckSuite
import Proofs.TypeScript.Check.FullLoopHead
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.checked

open Spec.TypeScript
open check_stack source_file

theorem loop_heads_spec {env : Full.CheckEnv} {v : Full.Visit} {hits : check.loop_head.Hits}
    (rel : hits.Rel env v) :
    Implements env v Full.LoopCheck.heads (loop_heads hits) := by
  have a := @record_slot env v LOOP_MULTIPLE Full.LoopCheck.multiple _
    (by unfold LOOP_MULTIPLE; exact Full.LoopCheck.multiple_index) rel.multiple
  have b := @record_slot env v LOOP_INITIALIZER Full.LoopCheck.initialized _
    (by unfold LOOP_INITIALIZER; exact Full.LoopCheck.initialized_index) rel.initialized
  have c := @record_slot env v LOOP_ANNOTATION Full.LoopCheck.annotated _
    (by unfold LOOP_ANNOTATION; exact Full.LoopCheck.annotated_index) rel.annotated
  have d := @record_slot env v LOOP_ASYNC Full.LoopCheck.asyncName _
    (by unfold LOOP_ASYNC; exact Full.LoopCheck.async_index) rel.asyncName
  have e := @record_slot env v LOOP_AWAIT Full.LoopCheck.context _
    (by unfold LOOP_AWAIT; exact Full.LoopCheck.context_index) rel.context
  have f := @record_slot env v LOOP_STATIC Full.LoopCheck.inStatic _
    (by unfold LOOP_STATIC; exact Full.LoopCheck.static_index) rel.inStatic
  have g := @record_slot env v LOOP_DESTRUCTURED Full.LoopCheck.destructured _
    (by unfold LOOP_DESTRUCTURED; exact Full.LoopCheck.destructured_index) rel.destructured
  intro best answer prior
  rw [loop_heads]
  have combined := (a.append (b.append (c.append (d.append (e.append (f.append g)))))) prior
  rw [show LOOP_MULTIPLE.val = 19 by unfold LOOP_MULTIPLE; rfl,
    show LOOP_INITIALIZER.val = 20 by unfold LOOP_INITIALIZER; rfl,
    show LOOP_ANNOTATION.val = 21 by unfold LOOP_ANNOTATION; rfl,
    show LOOP_ASYNC.val = 22 by unfold LOOP_ASYNC; rfl,
    show LOOP_AWAIT.val = 23 by unfold LOOP_AWAIT; rfl,
    show LOOP_STATIC.val = 24 by unfold LOOP_STATIC; rfl,
    show LOOP_DESTRUCTURED.val = 25 by unfold LOOP_DESTRUCTURED; rfl] at combined
  exact combined

theorem loop_targets_spec {env : Full.CheckEnv} {v : Full.Visit} {hits : check.reference.Slots}
    (rel : hits.Rel (Full.LoopCheck.invalid.run env v) (Full.LoopCheck.optional.run env v)) :
    Implements env v Full.LoopCheck.targets (loop_targets hits) := by
  have bad := @record_slot env v LOOP_INVALID Full.LoopCheck.invalid _
    (by unfold LOOP_INVALID; exact Full.LoopCheck.invalid_index) rel.first
  have opt := @record_slot env v LOOP_OPTIONAL Full.LoopCheck.optional _
    (by unfold LOOP_OPTIONAL; exact Full.LoopCheck.optional_index) rel.second
  intro best answer prior
  rw [loop_targets]
  have combined := (bad.append opt) prior
  rw [show LOOP_INVALID.val = 30 by unfold LOOP_INVALID; rfl,
    show LOOP_OPTIONAL.val = 31 by unfold LOOP_OPTIONAL; rfl] at combined
  exact combined

end seedbed_typescript.parser.full.checked
