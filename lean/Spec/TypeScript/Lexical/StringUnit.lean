namespace Spec.TypeScript

inductive StringUnitKind where
  | raw | simple | identity | hex | fixed | braced | continuation
  deriving DecidableEq, Repr

structure StringUnit where
  value : Option Nat
  next : Nat
  kind : StringUnitKind
  deriving DecidableEq, Repr

def StringUnit.ValidAt (n pos : Nat) (u : StringUnit) : Prop :=
  pos < u.next ∧ u.next ≤ n ∧ (u.value = none ↔ u.kind = .continuation) ∧
  ∀ v, u.value = some v → v ≤ 0x10FFFF

theorem StringUnit.valid_some {n pos next value : Nat} {kind : StringUnitKind}
    (lo : pos < next) (hi : next ≤ n) (hk : kind ≠ .continuation) (hv : value ≤ 0x10FFFF) :
    (StringUnit.mk (some value) next kind).ValidAt n pos := by
  simp [ValidAt, lo, hi, hk, hv]

theorem StringUnit.valid_continuation {n pos next : Nat}
    (lo : pos < next) (hi : next ≤ n) :
    (StringUnit.mk none next .continuation).ValidAt n pos := by
  simp [ValidAt, lo, hi]

def utf16 (value : Nat) : List Nat :=
  if value < 0x10000 then [value]
  else
    let offset := value - 0x10000
    [0xD800 + offset / 1024, 0xDC00 + offset % 1024]

theorem utf16_single {v : Nat} (h : v < 0x10000) : utf16 v = [v] := ite_eq_left h

theorem utf16_pair {v : Nat} (lo : 0x10000 ≤ v) (hi : v ≤ 0x10FFFF) :
    ∃ a b, utf16 v = [a, b] ∧ 0xD800 ≤ a ∧ a < 0xDC00 ∧ 0xDC00 ≤ b ∧ b < 0xE000 ∧
      0x10000 + (1024 * (a - 0xD800) + (b - 0xDC00)) = v := by
  let k := v - 0x10000
  have ha : k / 1024 < 1024 :=
    Nat.lt_of_le_of_lt (Nat.div_le_div_right (Nat.sub_le_sub_right hi 0x10000)) (by decide)
  refine ⟨0xD800 + k / 1024, 0xDC00 + k % 1024, ite_eq_right (Nat.not_lt_of_ge lo),
    Nat.le_add_right _ _, Nat.add_lt_add_left ha _,
    Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt k (by decide : 0 < 1024)) _, ?_⟩
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.div_add_mod, Nat.add_sub_of_le lo]

theorem utf16_lt {v b : Nat} (hv : v ≤ 0x10FFFF) (hb : b ∈ utf16 v) : b < 0x10000 := by
  by_cases h : v < 0x10000
  · rw [utf16, ite_eq_left h, List.mem_singleton] at hb
    exact hb.symm ▸ h
  obtain ⟨a, c, he, _, ha, _, hc, _⟩ := utf16_pair (Nat.le_of_not_gt h) hv
  rw [he, List.mem_cons, List.mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact Nat.lt_trans ha (by decide)
  · exact Nat.lt_trans hc (by decide)

def StringUnit.units (u : StringUnit) : List Nat :=
  match u.value with
  | some v => utf16 v
  | none => []

theorem StringUnit.ValidAt.units_lt {u : StringUnit} {n pos : Nat} (h : u.ValidAt n pos)
    {b : Nat} (hb : b ∈ u.units) : b < 0x10000 := by
  unfold units at hb
  split at hb
  next v hv => exact utf16_lt (h.2.2.2 v hv) hb
  · contradiction

example : utf16 0 = [0] := by decide
example : utf16 0xD800 = [0xD800] := by decide
example : utf16 0xDFFF = [0xDFFF] := by decide
example : utf16 0xFFFF = [0xFFFF] := by decide
example : utf16 0x10000 = [0xD800, 0xDC00] := by decide
example : utf16 0x1F350 = [0xD83C, 0xDF50] := by decide
example : utf16 0x10FFFF = [0xDBFF, 0xDFFF] := by decide

end Spec.TypeScript
