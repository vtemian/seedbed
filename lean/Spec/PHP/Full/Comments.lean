import Spec.PHP.Boundaries

namespace Spec.PHP.Full

structure Comment where
  stop : Nat
  documentation : Bool
  unfinished : Bool
  deriving DecidableEq, Repr

def Comment.kind (c : Comment) : Nat := if c.documentation then 393 else 392

namespace Comment

def marker (block : Bool) (src : Source) : Bool :=
  if block then byteIs src 0 42 && byteIs src 1 47
  else byteIs src 0 13 || byteIs src 0 10 || (byteIs src 0 63 && byteIs src 1 62)

def width (block : Bool) : Source → Nat
  | [] => 0
  | b :: rest => if marker block (b :: rest) then 0 else (width block rest).succ

def boundary (block : Bool) (src : Source) (pos : Nat) : Nat :=
  pos + width block (src.drop pos)

theorem boundary_step (block : Bool) {src : Source} {pos : Nat} (h : pos < src.length) :
    boundary block src pos =
      if marker block (src.drop pos) then pos else boundary block src (pos + 1) := by
  unfold boundary
  rw [List.drop_eq_getElem_cons h, width]
  split
  · rfl
  · rw [Nat.add_succ, Nat.add_right_comm]

def First (block : Bool) (src : Source) (n : Nat) : Prop :=
  n ≤ src.length ∧ (∀ i, i < n → marker block (src.drop i) = false) ∧
  (n = src.length ∨ marker block (src.drop n) = true)

theorem first (block : Bool) (src : Source) : First block src (width block src) := by
  induction src with
  | nil => exact ⟨Nat.le_refl _, fun _ h => False.elim (Nat.not_lt_zero _ h), .inl rfl⟩
  | cons b rest ih =>
    rw [width]
    split
    next hit => exact ⟨Nat.zero_le _, fun _ h => False.elim (Nat.not_lt_zero _ h), .inr hit⟩
    next miss =>
      refine ⟨Nat.succ_le_succ ih.1, ?_, ?_⟩
      · intro i lt
        cases i with
        | zero => exact Bool.eq_false_iff.mpr miss
        | succ i => exact ih.2.1 i (Nat.lt_of_succ_lt_succ lt)
      · rcases ih.2.2 with eq | hit
        · exact .inl (congrArg Nat.succ eq)
        · exact .inr hit

theorem First.unique {block : Bool} {src : Source} {m n : Nat}
    (a : First block src m) (b : First block src n) : m = n := by
  have le : ∀ i j, First block src i → First block src j → i ≤ j := by
    intro i j hi hj
    apply Nat.le_of_not_gt
    intro lt
    rcases hj.2.2 with eq | hit
    · exact Nat.not_lt_of_ge hi.1 (eq ▸ lt)
    · rw [hi.2.1 j lt] at hit
      contradiction
  exact Nat.le_antisymm (le _ _ a b) (le _ _ b a)

def line (src : Source) (pos : Nat) : Comment :=
  ⟨pos + width false src, false, false⟩

def doc : Source → Bool
  | 42 :: b :: _ => space b
  | _ => false

def multi (src : Source) (pos : Nat) : Comment :=
  let n := width true src
  if n = src.length then ⟨pos + n, doc src, true⟩
  else ⟨pos + n + 2, doc src, false⟩

def read (src : Source) (pos : Nat) (property : Bool) : Option Comment :=
  match src with
  | 35 :: rest =>
    if property || rest.head? != some 91 then some (line rest (pos + 1)) else none
  | 47 :: 47 :: rest => some (line rest (pos + 2))
  | 47 :: 42 :: rest => some (multi rest (pos + 2))
  | _ => none

theorem unfinished_iff (src : Source) (pos : Nat) :
    (multi src pos).unfinished ↔ ∀ i, i < src.length → marker true (src.drop i) = false := by
  have h := first true src
  unfold multi
  dsimp only
  split
  next eq =>
    rw [eq] at h
    exact ⟨fun _ => h.2.1, fun _ => rfl⟩
  next ne =>
    constructor
    · intro bad
      contradiction
    · intro misses
      have hit := h.2.2.resolve_left ne
      rw [misses _ (Nat.lt_of_le_of_ne h.1 ne)] at hit
      contradiction

theorem multi_bound (src : Source) (pos : Nat) :
    pos ≤ (multi src pos).stop ∧ (multi src pos).stop ≤ pos + src.length := by
  have h := first true src
  unfold multi
  dsimp only
  split
  next eq => exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left h.1 _⟩
  next ne =>
    have hit := h.2.2.resolve_left ne
    change (byteIs _ 0 42 && byteIs _ 1 47) = true at hit
    have space := byteIs_lt (Bool.and_eq_true_iff.mp hit).2
    rw [List.length_drop] at space
    have room := Nat.add_le_add_left space (width true src)
    rw [Nat.add_sub_of_le h.1] at room
    refine ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _), ?_⟩
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left room _

theorem progress {src : Source} {pos : Nat} {property : Bool} {c : Comment}
    (h : read src pos property = some c) : pos < c.stop ∧ c.stop ≤ pos + src.length := by
  have single (s : Source) (k : Nat) (positive : 0 < k) :
      pos < (line s (pos + k)).stop ∧ (line s (pos + k)).stop ≤ pos + (s.length + k) := by
    unfold line
    dsimp only
    rw [Nat.add_right_comm]
    exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_add_of_pos_right positive),
      by rw [← Nat.add_assoc]; exact Nat.add_le_add_right (Nat.add_le_add_left (first false s).1 _) _⟩
  unfold read at h
  split at h
  next rest =>
    split at h
    · cases h
      exact single rest 1 (by decide)
    · contradiction
  next rest =>
    cases h
    exact single rest 2 (by decide)
  next rest =>
    cases h
    have bounds := multi_bound rest (pos + 2)
    rw [Nat.add_right_comm, Nat.add_assoc] at bounds
    exact ⟨Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) bounds.1, bounds.2⟩
  next => contradiction

example : read [35, 91, 13] 4 false = none := by decide
example : read [35, 91, 13] 4 true = some ⟨6, false, false⟩ := by decide
example : read [47, 47, 0, 63, 62, 10] 4 false = some ⟨7, false, false⟩ := by decide
example : read [47, 42, 47] 0 false = some ⟨3, false, true⟩ := by decide
example : read [47, 42, 42, 47] 0 false = some ⟨4, false, false⟩ := by decide
example : read [47, 42, 42, 32, 63, 62, 42, 47] 0 false = some ⟨8, true, false⟩ := by decide
example : read [47, 42, 42, 9] 0 false = some ⟨4, true, true⟩ := by decide

end Comment
end Spec.PHP.Full
