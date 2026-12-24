import Proofs.TypeScript.Parser.Trace
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.trace

theorem take_slot_spec (x : Slot) :
    take_slot x ⦃ y _after => y = x ⦄ := by
  rw [take_slot, take_token]
  simp only [Std.bind_ok, core.mem.replace]
  exact (WP.spec_ok _).mpr rfl

theorem after_set {α : Type} (xs : List α) (i : Nat) (x : α) :
    (xs.set i x).drop (i + 1) = xs.drop (i + 1) := by
  induction i generalizing xs with
  | zero => cases xs <;> rfl
  | succ i ih => cases xs <;> simp [List.set, ih]

namespace Trace

private def remaining (s : Trace) (endPos i : Nat) : List Slot :=
  (s.slots.val.take endPos).drop i

private theorem next_remaining (s : Trace) (endPos i : Nat) (x : Slot) :
    ((s.slots.val.set i x).take endPos).drop (i + 1) = remaining s endPos (i + 1) := by
  rw [remaining, List.drop_take, List.drop_take, after_set]

private theorem release_loop_spec (s : Trace) (endPos i : Usize)
    (tail : alloc.vec.Vec Slot) (h : s.live.val ≤ i.val) (le : i.val ≤ endPos.val)
    (bound : endPos.val ≤ s.slots.val.length)
    (space : tail.val.length + (endPos.val - i.val) ≤ Usize.max) :
    release_loop s endPos i tail ⦃ xs t =>
      t.Valid ∧ t.entries = s.entries ∧ xs.val = tail.val ++ remaining s endPos.val i.val ⦄ := by
  unfold release_loop
  split
  · have hi : i.val < endPos.val := by scalar_tac
    have room := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt hi)) space
    have idx := hi.trans_le bound
    have stepIndex : i.val < (s.slots.val.take endPos.val).length := by simp [hi, idx]
    step as ⟨item, back, eq, restore⟩
    step with take_slot_spec item as ⟨old, blank, same⟩
    step with alloc.vec.Vec.push_spec tail old room as ⟨ys, more⟩
    step as ⟨j, hj⟩
    have room' : ys.val.length + (endPos.val - j.val) ≤ Usize.max := by
      rw [more, List.length_append, List.length_singleton]
      scalar_tac
    let next := { s with slots := back blank }
    have nextBound : endPos.val ≤ next.slots.val.length := by
      simpa [next, restore] using bound
    apply WP.spec_mono (release_loop_spec next endPos j ys
      (by change s.live.val ≤ j.val; scalar_tac) (by scalar_tac) nextBound room')
    rintro ⟨xs, t⟩ ⟨valid, fixed, moved⟩
    refine ⟨valid, ?_, ?_⟩
    · rw [fixed]
      simp only [next, entries, restore, alloc.vec.Vec.set_val_eq, List.take_set_of_le h]
    · have first : old = (s.slots.val.take endPos.val)[i.val] := by
        rw [same, eq, List.getElem_take]
      have rest : remaining next endPos.val j.val = remaining s endPos.val (i.val + 1) := by
        simp only [next, remaining, restore, alloc.vec.Vec.set_val_eq, hj]
        exact next_remaining s endPos.val i.val blank
      rw [moved, more, rest, List.append_assoc]
      simp only [remaining, List.drop_eq_getElem_cons stepIndex, first, List.singleton_append]
  · have valid : s.Valid := h.trans (le.trans bound)
    have done : remaining s endPos.val i.val = [] :=
      List.drop_eq_nil_of_le (by rw [List.length_take]; exact (Nat.min_le_left ..).trans (by scalar_tac))
    rw [WP.spec_ok, done, List.append_nil]
    exact ⟨valid, rfl, rfl⟩
termination_by endPos.val - i.val
decreasing_by scalar_decr_tac

theorem document_tail_spec (s : Trace) (cut : Usize) (h : s.Valid)
    (live : cut.val < s.live.val) :
    document_tail s cut ⦃ xs t =>
      t.Valid ∧ t.entries = s.entries.take cut.val ∧ xs.val = s.entries.drop (cut.val + 1) ⦄ := by
  unfold document_tail
  split
  · scalar_tac
  apply WP.spec_bind (rewind_entries s cut h)
  rintro t ⟨_, same, cursor, seen⟩
  rw [Nat.min_eq_left live.le] at cursor
  step as ⟨i, hi⟩
  unfold release
  apply WP.spec_mono (release_loop_spec t s.live i (alloc.vec.Vec.new Slot)
    (by scalar_tac) (by scalar_tac) (by rw [same]; exact h) (by simp; scalar_tac))
  rintro ⟨xs, out⟩ ⟨valid, fixed, tail⟩
  exact ⟨valid, fixed.trans seen, by simpa [entries, remaining, same, hi] using tail⟩

end Trace
end seedbed_typescript.trace
