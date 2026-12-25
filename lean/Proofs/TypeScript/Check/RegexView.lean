import Proofs.TypeScript.Lexical.ReadCharacter
import Proofs.TypeScript.Lexical.Utf16
import Spec.TypeScript.Regex.Core
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.regex.view

open Spec.TypeScript

def specUnit (u : Unit) : Regex.UnitAt :=
  ⟨u.code.val, u.point.val, u.width.val, specSpan u.span⟩

def View.spec (v : View) : Regex.View :=
  ⟨specSpan v.span, (v.units.val.map specUnit).toArray⟩

structure View.Fits (v : View) : Prop where
  size : v.units.val.length + 2 ≤ Usize.max
  width : ∀ u ∈ v.units.val, 1 ≤ u.width.val ∧ u.width.val ≤ 2
  plain : ∀ i, v.spec.point i = 92 ↔ v.spec.code i = 92
  whole : ∀ i < v.spec.size, i + v.spec.width i ≤ v.spec.size

theorem View.spec_size (v : View) : v.spec.size = v.units.val.length := by
  simp [View.spec, Regex.View.size]

theorem beyond_val : BEYOND.val = Regex.beyond := by
  decide +kernel

theorem View.spec_unit (v : View) (i : Nat) :
    v.spec.units[i]? = (v.units.val[i]?).map specUnit := by
  simp [View.spec]

theorem View.inside {v : View} {i c : Nat} (h : v.spec.code i = c) (low : c ≠ Regex.beyond) :
    i < v.units.val.length := by
  by_contra far
  apply low
  rw [← h, Regex.View.code, v.spec_unit, List.getElem?_eq_none (Nat.le_of_not_lt far)]
  rfl

theorem View.outside {v : View} {i : Nat} (h : v.units.val.length ≤ i) :
    v.spec.code i = Regex.beyond := by
  rw [Regex.View.code, v.spec_unit, List.getElem?_eq_none h]
  rfl

@[step]
theorem size_spec (v : View) : size v ⦃ r => r.val = v.spec.size ⦄ := by
  rw [v.spec_size]
  simp [size]

@[step]
theorem code_spec (v : View) (pos : Usize) : code v pos ⦃ r => r.val = v.spec.code pos.val ⦄ := by
  rw [Regex.View.code, v.spec_unit]
  unfold code
  dsimp only
  split
  next h =>
    have fits : pos.val < v.units.val.length := by scalar_tac
    step as ⟨u, hu⟩
    rw [List.getElem?_eq_getElem fits, hu]
    simp [specUnit]
  next h =>
    rw [List.getElem?_eq_none (by scalar_tac), WP.spec_ok, beyond_val]
    rfl

@[step]
theorem ahead_spec (v : View) (pos more : Usize) :
    ahead v pos more ⦃ r => r.val = v.spec.code (pos.val + more.val) ⦄ := by
  rw [Regex.View.code, v.spec_unit]
  unfold ahead
  dsimp only
  split
  next h =>
    step as ⟨left, hl⟩
    split
    next near =>
      have fits : pos.val + more.val < v.units.val.length := by scalar_tac
      step as ⟨at_, ha⟩
      step as ⟨u, hu⟩
      rw [List.getElem?_eq_getElem fits, hu]
      simp [specUnit, ha]
    next near =>
      rw [List.getElem?_eq_none (by scalar_tac), WP.spec_ok, beyond_val]
      rfl
  next h =>
    rw [List.getElem?_eq_none (by scalar_tac), WP.spec_ok, beyond_val]
    rfl

theorem View.Fits.width_at {v : View} (h : v.Fits) (i : Nat) :
    1 ≤ v.spec.width i ∧ v.spec.width i ≤ 2 := by
  rw [Regex.View.width, v.spec_unit]
  cases found : v.units.val[i]? with
  | none => simp
  | some u =>
    simpa [specUnit] using h.width u (List.mem_of_getElem? found)

@[step]
theorem point_spec {v : View} (fits : v.Fits) (pos : Usize) (low : pos.val ≤ v.spec.size) :
    point v pos ⦃ r => r.value.val = v.spec.point pos.val ∧
      r.next.val = pos.val + v.spec.width pos.val ⦄ := by
  rw [v.spec_size] at low
  have room := fits.size
  rw [Regex.View.point, Regex.View.width, v.spec_unit]
  unfold point
  dsimp only
  split
  next h =>
    have inside : pos.val < v.units.val.length := by scalar_tac
    step as ⟨u, hu⟩
    have found : v.units.val[pos.val]? = some u := by
      rw [List.getElem?_eq_getElem inside, hu]
    have small := fits.width u (List.mem_of_getElem? found)
    step as ⟨next, hn⟩
    rw [found]
    simp [specUnit, hn]
  next h =>
    step as ⟨next, hn⟩
    rw [List.getElem?_eq_none (by scalar_tac)]
    simp [hn, beyond_val]

theorem left_spec (v : View) (pos : Usize) : left v pos ⦃ r => r.val =
    (v.spec.units[pos.val]?.map (·.span.start)).getD v.spec.span.stop ⦄ := by
  rw [v.spec_unit]
  unfold left
  dsimp only
  split
  next h =>
    have fits : pos.val < v.units.val.length := by scalar_tac
    step as ⟨u, hu⟩
    rw [List.getElem?_eq_getElem fits, hu]
    simp [specUnit, specSpan]
  next h =>
    rw [List.getElem?_eq_none (by scalar_tac), WP.spec_ok]
    rfl

theorem right_spec (v : View) (pos : Usize) : right v pos ⦃ r => r.val =
    (v.spec.units[pos.val]?.map (·.span.stop)).getD v.spec.span.stop ⦄ := by
  rw [v.spec_unit]
  unfold right
  dsimp only
  split
  next h =>
    have fits : pos.val < v.units.val.length := by scalar_tac
    step as ⟨u, hu⟩
    rw [List.getElem?_eq_getElem fits, hu]
    simp [specUnit, specSpan]
  next h =>
    rw [List.getElem?_eq_none (by scalar_tac), WP.spec_ok]
    rfl

@[step]
theorem range_spec (v : View) (a b : Usize) :
    range v a b ⦃ r => specSpan r = v.spec.range a.val b.val ⦄ := by
  unfold range Regex.View.range
  step with left_spec as ⟨start, hs⟩
  rw [← hs]
  by_cases h : a < b
  · have low : a.val < b.val := by scalar_tac
    simp only [h, low, ↓reduceIte]
    step as ⟨last, hl⟩
    step with right_spec as ⟨stop, he⟩
    rw [hl] at he
    rw [← he]
    split
    next lt =>
      have le : start.val ≤ stop.val := by scalar_tac
      simp [specSpan, Nat.max_eq_right le]
    next lt =>
      have le : stop.val ≤ start.val := by scalar_tac
      simp [specSpan, Nat.max_eq_left le]
  · have low : ¬ a.val < b.val := by scalar_tac
    simp only [h, low, ↓reduceIte]
    simp [specSpan]

end seedbed_typescript.check.regex.view
