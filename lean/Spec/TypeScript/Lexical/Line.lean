import Spec.TypeScript.Source

namespace Spec.TypeScript

def matchBytes (src : Source) (pos : Nat) : List Nat → Option Nat
  | [] => some pos
  | b :: bs => do
    let step ← readByte src pos
    if step.value = b then matchBytes src step.next bs else none

theorem matchBytes_bounds {src : Source} {pos stop : Nat} {bs : List Nat}
    (h : matchBytes src pos bs = some stop) :
    stop = pos + bs.length ∧ (bs ≠ [] → stop ≤ src.length) := by
  induction bs generalizing pos with
  | nil =>
    simp [matchBytes] at h
    simp [h]
  | cons b bs ih =>
    rw [matchBytes] at h
    obtain ⟨step, hr, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · obtain ⟨ht, hb⟩ := ih h
      have hn : step.next = pos + 1 := by
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hr
        rfl
      refine ⟨by rw [ht, hn, List.length_cons, Nat.add_assoc, Nat.add_comm 1], fun _ => ?_⟩
      by_cases he : bs = []
      · simpa [ht, he] using (readByte_progress hr).2
      · exact hb he
    · contradiction

def lineTerminators : List (String × List Nat) :=
  [("lf", [10]), ("cr", [13]), ("crlf", [13, 10]),
   ("ls", [226, 128, 168]), ("ps", [226, 128, 169])]

def lineTerminatorSequence (src : Source) (pos : Nat) : Option Nat :=
  ((lineTerminators.map Prod.snd).filterMap (matchBytes src pos)).max?

theorem lineTerminatorSequence_progress {src : Source} {pos stop : Nat}
    (h : lineTerminatorSequence src pos = some stop) :
    pos < stop ∧ stop ≤ src.length := by
  obtain ⟨bs, hm, he⟩ := List.mem_filterMap.mp (List.max?_mem h)
  have hn : bs ≠ [] := by
    intro hs
    subst bs
    exact (by decide : [] ∉ lineTerminators.map Prod.snd) hm
  obtain ⟨hw, hb⟩ := matchBytes_bounds he
  exact ⟨hw.symm ▸ Nat.lt_add_of_pos_right (List.length_pos_iff.mpr hn), hb hn⟩

theorem lineTerminatorSequence_longest {src : Source} {pos stop : Nat}
    (h : lineTerminatorSequence src pos = some stop) {bs : List Nat}
    (hm : bs ∈ lineTerminators.map Prod.snd) {other : Nat} (he : matchBytes src pos bs = some other) :
    other ≤ stop :=
  (List.max?_eq_some_iff.mp h).2 other (List.mem_filterMap.mpr ⟨bs, hm, he⟩)

theorem lineTerminatorSequence_none (src : Source) (pos : Nat) :
    lineTerminatorSequence src pos = none ↔
      ∀ label bs, (label, bs) ∈ lineTerminators → matchBytes src pos bs = none := by
  simp [lineTerminatorSequence]

example : lineTerminatorSequence [10] 0 = some 1 := by decide
example : lineTerminatorSequence [13] 0 = some 1 := by decide
example : lineTerminatorSequence [13, 10] 0 = some 2 := by decide
example : lineTerminatorSequence [13, 13, 10] 0 = some 1 := by decide
example : lineTerminatorSequence [0, 226, 128, 168] 1 = some 4 := by decide
example : lineTerminatorSequence [226, 128, 169] 0 = some 3 := by decide
example : lineTerminatorSequence [226, 128, 170] 0 = none := by decide
example : lineTerminatorSequence [226, 128] 0 = none := by decide
example : lineTerminatorSequence [10] 1 = none := by decide

end Spec.TypeScript
