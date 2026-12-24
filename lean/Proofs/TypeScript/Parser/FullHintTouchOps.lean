import Proofs.TypeScript.Parser.FullHintTouch
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.trace.Trace

def Changed (write : Slot → Slot) (before after : Trace) : Prop :=
  after.Valid ∧ after.live = before.live ∧
  ∀ xs x, before.entries = xs ++ [x] → after.entries = xs ++ [write x]

def sealed (x : Slot) : Slot := { x with boundary := true }

private theorem update_last {t : Trace} {i : Usize} {x : Slot} {write : Slot → Slot}
    {out : alloc.vec.Vec Slot}
    (h : t.Valid) (idx : t.live.val = i.val + 1)
    (value : t.slots.val[i.val]? = some x)
    (written : out.val = t.slots.val.set i.val (write x)) :
    Changed write t { t with slots := out } := by
  have inside : i.val < t.slots.val.length := by
    unfold Valid at h
    rw [idx] at h
    exact h
  refine ⟨by simp [Valid, written]; exact h, rfl, ?_⟩
  intro xs last old
  rw [entries, idx, List.take_add_one, value] at old
  change t.slots.val.take i.val ++ [x] = xs ++ [last] at old
  have pair : x = last ∧ t.slots.val.take i.val = xs := by
    have rev := congrArg List.reverse old
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.cons.injEq, List.reverse_inj] at rev
    exact rev
  rw [← pair.1, ← pair.2]
  simp only [entries, idx, written, List.take_add_one, List.take_set_of_le (Nat.le_refl _),
    List.getElem?_set_self inside]
  rfl

theorem left_spec (t : Trace) (h : t.Valid) : left t ⦃ u => Event.left.Touches t u ⦄ := by
  unfold left
  split
  · have hi : t.live.val ≤ t.slots.val.length := h
    step as ⟨i, hi'⟩
    step as ⟨p, hp, back⟩
    rcases p with ⟨x, write⟩
    simp only at back
    subst write
    apply update_last (write := Event.left.set) (i := i) (x := x) h (by scalar_tac)
    · rw [List.getElem?_eq_getElem (by scalar_tac)]
      simpa using congrArg some hp.symm
    · rw [alloc.vec.Vec.set_val_eq]
      rfl
  · rw [WP.spec_ok]
    refine ⟨h, rfl, ?_⟩
    intro xs x eq
    have size := congrArg List.length eq
    rw [entries_length h, List.length_append, List.length_singleton] at size
    scalar_tac

theorem imported_spec (t : Trace) (h : t.Valid) : imported t ⦃ u => Event.imported.Touches t u ⦄ := by
  unfold imported
  split
  · have hi : t.live.val ≤ t.slots.val.length := h
    step as ⟨i, hi'⟩
    step as ⟨p, hp, back⟩
    rcases p with ⟨x, write⟩
    simp only at back
    subst write
    apply update_last (write := Event.imported.set) (i := i) (x := x) h (by scalar_tac)
    · rw [List.getElem?_eq_getElem (by scalar_tac)]
      simpa using congrArg some hp.symm
    · rw [alloc.vec.Vec.set_val_eq]
      rfl
  · rw [WP.spec_ok]
    refine ⟨h, rfl, ?_⟩
    intro xs x eq
    have size := congrArg List.length eq
    rw [entries_length h, List.length_append, List.length_singleton] at size
    scalar_tac

theorem seal_spec (t : Trace) (h : t.Valid) : seal t ⦃ u => Changed sealed t u ⦄ := by
  unfold seal
  split
  · have hi : t.live.val ≤ t.slots.val.length := h
    step as ⟨i, hi'⟩
    step as ⟨p, hp, back⟩
    rcases p with ⟨x, write⟩
    simp only at back
    subst write
    apply update_last (write := sealed) (i := i) (x := x) h (by scalar_tac)
    · rw [List.getElem?_eq_getElem (by scalar_tac)]
      simpa using congrArg some hp.symm
    · rw [alloc.vec.Vec.set_val_eq]
      rfl
  · rw [WP.spec_ok]
    refine ⟨h, rfl, ?_⟩
    intro xs x eq
    have size := congrArg List.length eq
    rw [entries_length h, List.length_append, List.length_singleton] at size
    scalar_tac

end seedbed_typescript.trace.Trace
