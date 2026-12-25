import SeedbedTypeScript.Funs
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.Stack

abbrev Slot := Frame × Option Usize × Option memory.Attempt × Usize

def frames (s : Stack) : List Slot := (s.slots.val.take s.live.val).reverse

def Holds (s : Stack) (xs : List Slot) : Prop :=
  s.live.val ≤ s.slots.val.length ∧ s.frames = xs

theorem Holds.length {s : Stack} {xs : List Slot} (h : s.Holds xs) :
    xs.length = s.live.val := by
  rw [← h.2]
  simp [frames, Nat.min_eq_left h.1]

theorem empty_spec : Holds ⟨alloc.vec.Vec.new Slot, 0#usize⟩ [] := by
  simp [Holds, frames]

theorem push_spec (s : Stack) (frame : Slot) {xs : List Slot} (h : s.Holds xs)
    (room : xs.length < Usize.max) :
    push s frame ⦃ out => out.Holds (frame :: xs) ∧
      out.slots.val.length = max s.slots.val.length (xs.length + 1) ⦄ := by
  rw [h.length] at room ⊢
  obtain ⟨fit, old⟩ := h
  unfold push
  dsimp only
  split
  · have hb : s.live.val < s.slots.val.length := by scalar_tac
    step as ⟨pair, _, hbck⟩
    obtain ⟨_, back⟩ := pair
    simp only at hbck
    subst hbck
    step as ⟨i, hi⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa [hi] using (show s.live.val + 1 ≤ s.slots.val.length from hb)
    · simp only [frames, hi, alloc.vec.Vec.set_val_eq]
      rw [List.take_add_one, List.take_set_of_le (Nat.le_refl _), List.getElem?_set_self hb,
        List.reverse_append]
      exact congrArg (frame :: ·) old
    · simp [Nat.max_eq_left (show s.live.val + 1 ≤ s.slots.val.length from hb)]
  · have he : s.live.val = s.slots.val.length := by scalar_tac
    step as ⟨slots, hs⟩
    step as ⟨i, hi⟩
    refine ⟨⟨by simp [hs, hi, he], ?_⟩, ?_⟩
    · rw [← old]
      simp [frames, hs, hi, he]
    · simp [hs, he]

theorem pop_spec (s : Stack) {xs : List Slot} (h : s.Holds xs) :
    pop s ⦃ top out => top = xs.head? ∧ out.Holds xs.tail ∧
      out.slots.val.length = s.slots.val.length ⦄ := by
  have length := h.length
  unfold pop
  cases xs with
  | nil =>
    have zero : s.live = 0#usize := UScalar.eq_of_val_eq length.symm
    rw [zero]
    simp only [↓reduceIte, WP.spec_ok]
    exact ⟨rfl, h, rfl⟩
  | cons frame rest =>
    rw [List.length_cons] at length
    have ne : s.live ≠ 0#usize := by scalar_tac
    simp only [ite_eq_right ne]
    step as ⟨i, hi⟩
    have last : i.val + 1 = s.live.val := by scalar_tac
    have index : i.val < s.slots.val.length := last.le.trans h.1
    have old := h.2
    rw [frames, ← last, List.take_add_one, List.getElem?_eq_getElem index,
      List.reverse_append] at old
    obtain ⟨head, tail⟩ := List.cons.inj old
    step as ⟨x, back, hx, hbck⟩
    subst back
    refine ⟨congrArg some (hx.trans head), ⟨?_, ?_⟩, ?_⟩
    · simpa using index.le
    · simp only [frames, alloc.vec.Vec.set_val_eq, List.take_set_of_le (Nat.le_refl _)]
      exact tail
    · simp

def Bounded (s : Stack) (xs : List Slot) (limit : Usize) : Prop :=
  s.Holds xs ∧ s.slots.val.length ≤ limit.val

theorem empty_bounded (limit : Usize) :
    Bounded ⟨alloc.vec.Vec.new Slot, 0#usize⟩ [] limit := ⟨empty_spec, Nat.zero_le _⟩

theorem push_bounded (s : Stack) (frame : Slot) {xs : List Slot} {limit : Usize}
    (h : s.Bounded xs limit) (room : xs.length < limit.val) :
    push s frame ⦃ out => out.Bounded (frame :: xs) limit ⦄ := by
  apply WP.spec_mono (push_spec s frame h.1 (by scalar_tac))
  rintro out ⟨ok, size⟩
  exact ⟨ok, size.le.trans (Nat.max_le.mpr ⟨h.2, room⟩)⟩

theorem pop_bounded (s : Stack) {xs : List Slot} {limit : Usize}
    (h : s.Bounded xs limit) :
    pop s ⦃ top out => top = xs.head? ∧ out.Bounded xs.tail limit ⦄ := by
  apply WP.spec_mono (pop_spec s h.1)
  rintro ⟨top, out⟩ ⟨eq, ok, size⟩
  exact ⟨eq, ok, by rw [size]; exact h.2⟩

end seedbed_typescript.parser.driver.Stack
