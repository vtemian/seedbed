import Spec.PHP.Boundaries
import Spec.PHP.Full.Labels

namespace Spec.PHP.Full

inductive NameShape where
  | simple | separator | absolute | relative | qualified
  deriving DecidableEq, Repr

structure Name where
  shape : NameShape
  stop : Nat
  deriving DecidableEq, Repr

namespace Name

def link (src : Source) (pos : Nat) : Option Nat :=
  if byteIs (src.drop pos) 0 92 then Label.read (src.drop (pos + 1)) (pos + 1) else none

variable {src : Source} {pos stop : Nat}

theorem label_bounds (h : Label.read (src.drop pos) pos = some stop) :
    pos < stop ∧ stop ≤ src.length := by
  obtain ⟨lo, hi⟩ := Label.progress h
  rw [List.length_drop] at hi
  have room : 0 < src.length - pos := Nat.lt_of_add_lt_add_left (Nat.lt_of_lt_of_le lo hi)
  rw [Nat.add_sub_of_le (Nat.le_of_lt (Nat.lt_of_sub_pos room))] at hi
  exact ⟨lo, hi⟩

theorem link_bounds (h : link src pos = some stop) : pos + 2 ≤ stop ∧ stop ≤ src.length := by
  unfold link at h
  split at h
  · exact label_bounds h
  · contradiction

theorem link_decreases (h : link src pos = some stop) : src.length - stop < src.length - pos := by
  have bounds := link_bounds h
  have lt : pos < stop := Nat.lt_trans (Nat.lt_succ_self pos) bounds.1
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lt bounds.2) lt

def tailEnd (src : Source) (pos : Nat) : Nat :=
  match _h : link src pos with
  | none => pos
  | some next => tailEnd src next
termination_by src.length - pos
decreasing_by exact link_decreases _h

def Segment (src : Source) (pos stop : Nat) : Prop :=
  src[pos]? = some 92 ∧ Label.Span (src.drop (pos + 1)) (pos + 1) stop ∧
    ∀ other, Label.Span (src.drop (pos + 1)) (pos + 1) other → other ≤ stop

inductive Tail (src : Source) : Nat → Nat → Prop where
  | done {i} (h : ∀ j, ¬ Segment src i j) : Tail src i i
  | cons {i j k} (h : Segment src i j) (rest : Tail src j k) : Tail src i k

theorem link_iff : link src pos = some stop ↔ Segment src pos stop := by
  by_cases h : src[pos]? = some 92 <;>
    simp [link, Segment, byteIs, readByte, List.getElem?_drop, Label.read_iff, h]

theorem tail (src : Source) (pos : Nat) : Tail src pos (tailEnd src pos) := by
  rw [tailEnd]
  split
  next h =>
    apply Tail.done
    intro j valid
    have eq := link_iff.mpr valid
    rw [h] at eq
    contradiction
  next next h => exact Tail.cons (link_iff.mp h) (tail src next)
termination_by src.length - pos
decreasing_by exact link_decreases (by assumption)

theorem tail_iff : Tail src pos stop ↔ tailEnd src pos = stop := by
  constructor
  · intro h
    induction h with
    | @done i miss =>
      rw [tailEnd]
      split
      · rfl
      next j h => exact False.elim (miss j (link_iff.mp h))
    | cons h _ ih => rw [tailEnd, link_iff.mpr h]; exact ih
  · rintro rfl
    exact tail src pos

theorem tail_bounds (le : pos ≤ src.length) : pos ≤ tailEnd src pos ∧ tailEnd src pos ≤ src.length := by
  suffices ∀ i j, Tail src i j → i ≤ src.length → i ≤ j ∧ j ≤ src.length from
    this _ _ (tail src pos) le
  intro i j h
  induction h with
  | done => exact fun bound => ⟨Nat.le_refl _, bound⟩
  | cons step _ ih =>
    intro _
    have bounds := link_bounds (link_iff.mpr step)
    exact ⟨Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) bounds.1) (ih bounds.2).1, (ih bounds.2).2⟩

def relative (src : Source) (pos first : Nat) : Bool :=
  decide (first = pos + 9 ∧
    ((src.drop pos).take 9).map (fun b => b ||| 32) = [110, 97, 109, 101, 115, 112, 97, 99, 101])

def read (src : Source) (pos : Nat) : Option Name :=
  match Label.read (src.drop pos) pos with
  | some first =>
    let last := tailEnd src first
    some ⟨if last = first then .simple else if relative src pos first then .relative else .qualified, last⟩
  | none =>
    if byteIs (src.drop pos) 0 92 then
      let last := tailEnd src pos
      if last = pos then some ⟨.separator, pos + 1⟩ else some ⟨.absolute, last⟩
    else none

theorem read_iff {out : Option Name} : read src pos = out ↔
    (∃ i j, (Label.Span (src.drop pos) pos i ∧ ∀ k, Label.Span (src.drop pos) pos k → k ≤ i) ∧
      Tail src i j ∧ some ⟨if j = i then .simple else if relative src pos i then .relative else .qualified, j⟩ = out)
    ∨ ((∀ i, ¬ Label.Span (src.drop pos) pos i) ∧
      ((src[pos]? = some 92 ∧ ∃ j, Tail src pos j ∧
        (if j = pos then some ⟨.separator, pos + 1⟩ else some ⟨.absolute, j⟩) = out)
      ∨ (src[pos]? ≠ some 92 ∧ none = out))) := by
  simp only [← Label.read_iff, ← Label.miss_iff, tail_iff]
  cases h : Label.read (src.drop pos) pos <;>
    by_cases slash : src[pos]? = some 92 <;>
    simp [read, h, byteIs, readByte, List.getElem?_drop, slash]

theorem progress {n : Name} (h : read src pos = some n) : pos < n.stop ∧ n.stop ≤ src.length := by
  unfold read at h
  split at h
  next first eq =>
    cases h
    have start := label_bounds eq
    have bounds := tail_bounds start.2
    exact ⟨Nat.lt_of_lt_of_le start.1 bounds.1, bounds.2⟩
  next =>
    split at h
    next slash =>
      have room := byteIs_lt slash
      rw [List.length_drop] at room
      have lt := Nat.lt_of_sub_pos room
      dsimp only at h
      split at h
      · cases h
        exact ⟨Nat.lt_succ_self _, lt⟩
      next ne =>
        cases h
        have bounds := tail_bounds (Nat.le_of_lt lt)
        exact ⟨Nat.lt_of_le_of_ne bounds.1 (Ne.symm ne), bounds.2⟩
    next => contradiction

example : read [65, 92, 95, 55, 92, 57] 0 = some ⟨.qualified, 4⟩ := by decide +kernel
example : read [92, 255, 92, 66, 92] 0 = some ⟨.absolute, 4⟩ := by decide +kernel
example : read [92, 92, 97] 0 = some ⟨.separator, 1⟩ := by decide +kernel
example : read [78, 97, 109, 101, 83, 112, 97, 99, 101, 92, 65] 0 = some ⟨.relative, 11⟩ := by decide +kernel
example : read [0, 110, 97, 109, 101, 115, 112, 97, 99, 101, 50, 92, 65] 1 =
    some ⟨.qualified, 13⟩ := by decide +kernel
example : read [101, 99, 104, 111] 0 = some ⟨.simple, 4⟩ := by decide +kernel

end Name
end Spec.PHP.Full
