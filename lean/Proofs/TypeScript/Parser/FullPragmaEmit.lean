import Proofs.TypeScript.Parser.FullPragmaCollect
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.pragma

open Spec.TypeScript

private theorem transition_spec (entry : Directive) (m named : Bool) :
    transition entry m named ⦃ next =>
      (next.1, next.2.map PragmaIssue.view) = (entry.view.step m named) ⦄ := by
  cases entry <;> cases m <;> cases named <;>
    simp [transition, Directive.view, Full.Directive.step, PragmaIssue.view]

private theorem record_spec (out : alloc.vec.Vec PragmaIssue) (issue : Option PragmaIssue)
    (room : out.val.length + issue.toList.length ≤ Usize.max) :
    record out issue ⦃ acc => acc.val = out.val ++ issue.toList ⦄ := by
  cases issue with
  | none => simp [record]
  | some d => exact alloc.vec.Vec.push_spec out d (by simpa using room)

private def remaining (xs : Slice Directive) (i : Usize) (m named : Bool) :=
  Full.directiveIssues m named ((xs.val.drop i.val).map Directive.view)

private theorem emit_loop_spec (xs : Slice Directive) (m : Bool)
    (out : alloc.vec.Vec PragmaIssue) (i : Usize) (named : Bool)
    (room : out.val.length + (remaining xs i m named).length ≤ Usize.max) :
    emit_loop xs m out i named ⦃ r => r.val.map PragmaIssue.view =
      out.val.map PragmaIssue.view ++ remaining xs i m named ⦄ := by
  unfold emit_loop
  dsimp only
  split
  · have hi : i.val < xs.val.length := by scalar_tac
    step as ⟨entry, he⟩
    step with transition_spec entry m named as ⟨pair, hp⟩
    obtain ⟨more, issue⟩ := pair
    have splitAt : remaining xs i m named =
        (issue.map PragmaIssue.view).toList ++
          Full.directiveIssues m more ((xs.val.drop (i.val + 1)).map Directive.view) := by
      rw [remaining, List.drop_eq_getElem_cons hi, ← he, List.map_cons, Full.directiveIssues, ← hp]
    have count : (issue.map PragmaIssue.view).toList.length = issue.toList.length := by
      cases issue <;> rfl
    rw [splitAt, List.length_append, count, ← Nat.add_assoc] at room
    have fit : out.val.length + issue.toList.length ≤ Usize.max :=
      (Nat.le_add_right _ _).trans room
    step with record_spec out issue fit as ⟨acc, ha⟩
    step as ⟨j, hj⟩
    apply WP.spec_mono (emit_loop_spec xs m acc j more (by
      rw [ha, List.length_append, remaining, hj]; exact room))
    intro final hf
    rw [hf, remaining, hj, ha, List.map_append, List.append_assoc, splitAt]
    cases issue <;> rfl
  · have endPos : xs.val.length ≤ i.val := by scalar_tac
    simp [remaining, List.drop_eq_nil_of_le endPos, Full.directiveIssues]
termination_by xs.val.length - i.val
decreasing_by scalar_decr_tac

theorem emit_spec (xs : Slice Directive) (m : Bool) (out : alloc.vec.Vec PragmaIssue)
    (room : out.val.length + (Full.directiveIssues m false
      (xs.val.map Directive.view)).length ≤ Usize.max) :
    emit xs m out ⦃ r => r.val.map PragmaIssue.view =
      out.val.map PragmaIssue.view ++ Full.directiveIssues m false (xs.val.map Directive.view) ⦄ :=
  emit_loop_spec xs m out 0#usize false room

theorem modules_first_spec (xs : Slice Directive) :
    modules_first xs ⦃ b => b = (xs.val.map Directive.view).head?.any Full.Directive.isModule ⦄ := by
  unfold modules_first
  simp only [core.slice.Slice.is_empty, Std.bind_ok]
  split
  · have hi : 0 < xs.val.length := by scalar_tac
    step as ⟨entry, he⟩
    rw [show xs.val = entry :: xs.val.drop 1 by rw [he]; exact List.drop_eq_getElem_cons hi]
    cases entry <;> simp [Directive.view, Full.Directive.isModule]
  · have nil : xs.val = [] := List.eq_nil_of_length_eq_zero (by scalar_tac)
    simp [nil]

end seedbed_typescript.parser.full.pragma
