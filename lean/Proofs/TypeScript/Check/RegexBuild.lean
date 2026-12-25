import Proofs.TypeScript.Check.RegexView
import Proofs.TypeScript.Lexical.Character
open Aeneas Aeneas.Std Result

namespace Spec.TypeScript.Regex

theorem encode_small {n : Nat} (s : Span) (h : n < 0x10000) : encode n s = [⟨n, n, 1, s⟩] := by
  unfold encode
  rw [utf16_single h]

theorem encode_large {n : Nat} (s : Span) (lo : 0x10000 ≤ n) (hi : n ≤ 0x10FFFF) :
    ∃ a b, encode n s = [⟨a, n, 2, s⟩, ⟨b, b, 1, s⟩] ∧ 0xD800 ≤ a := by
  obtain ⟨a, b, h, low, _⟩ := utf16_pair lo hi
  exact ⟨a, b, by unfold encode; rw [h], low⟩

def Sound (us : List UnitAt) : Prop :=
  ∀ i u, us[i]? = some u → 1 ≤ u.width ∧ u.width ≤ 2 ∧ i + u.width ≤ us.length ∧
    (u.point = 92 ↔ u.unit = 92)

theorem Sound.append {xs ys : List UnitAt} (a : Sound xs) (b : Sound ys) : Sound (xs ++ ys) := by
  intro i u h
  rw [List.length_append]
  by_cases low : i < xs.length
  · rw [List.getElem?_append_left low] at h
    obtain ⟨h1, h2, h3, h4⟩ := a i u h
    exact ⟨h1, h2, Nat.le_trans h3 (Nat.le_add_right _ _), h4⟩
  · rw [List.getElem?_append_right (Nat.le_of_not_lt low)] at h
    obtain ⟨h1, h2, h3, h4⟩ := b _ u h
    exact ⟨h1, h2, by scalar_tac, h4⟩

theorem encode_sound {n : Nat} (s : Span) (hi : n ≤ 0x10FFFF) : Sound (encode n s) := by
  by_cases small : n < 0x10000
  · rw [encode_small s small]
    intro i u h
    cases i with
    | zero =>
      cases h
      exact ⟨Nat.le_refl _, Nat.le_succ _, Nat.le_refl _, Iff.rfl⟩
    | succ i => simp at h
  · obtain ⟨a, b, same, low⟩ := encode_large s (Nat.le_of_not_lt small) hi
    rw [same]
    intro i u h
    cases i with
    | zero =>
      cases h
      refine ⟨Nat.le_succ _, Nat.le_refl _, Nat.le_refl _, ?_⟩
      dsimp only
      constructor <;> intro e <;> scalar_tac
    | succ i =>
      cases i with
      | zero =>
        cases h
        exact ⟨Nat.le_refl _, Nat.le_succ _, Nat.le_refl _, Iff.rfl⟩
      | succ i => simp at h

theorem encode_length {src : Source} {pos n next : Nat} (s : Span)
    (h : sourceCharacter src pos = .scalar n next) : (encode n s).length ≤ next - pos := by
  have bounds := sourceCharacter_bounds h
  by_cases small : n < 0x10000
  · rw [encode_small s small]
    simp only [List.length_singleton]
    scalar_tac
  · obtain ⟨a, b, same, _⟩ := encode_large s (Nat.le_of_not_lt small) bounds.2.2
    obtain ⟨_, _, wide⟩ := sourceCharacter_scalar.mp h
    have four : (Lexical.utf8 n).length = 4 := by
      unfold Lexical.utf8
      rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac), ite_eq_right small]
      rfl
    rw [same, wide, four]
    simp only [List.length_cons, List.length_nil]
    scalar_tac

theorem collect_sound (src : Source) (limit pos : Nat) :
    Sound (collect src limit pos) ∧ (collect src limit pos).length ≤ limit - pos := by
  have none_ : Sound [] := by
    intro i u h
    simp at h
  induction k : limit - pos using Nat.strong_induction_on generalizing pos with
  | _ k ih =>
    rw [collect.eq_def]
    split
    next inside =>
      split
      next n next read =>
        split
        next low =>
          have bounds := sourceCharacter_bounds read
          obtain ⟨h1, h2⟩ := ih _ (k ▸ Nat.sub_lt_sub_left inside bounds.1) next rfl
          refine ⟨(encode_sound _ bounds.2.2).append h1, ?_⟩
          have one := encode_length ⟨pos, next⟩ read
          rw [List.length_append]
          scalar_tac
        · exact ⟨none_, Nat.zero_le _⟩
      · exact ⟨none_, Nat.zero_le _⟩
    · exact ⟨none_, Nat.zero_le _⟩

end Spec.TypeScript.Regex

namespace seedbed_typescript.check.regex.view

open Spec.TypeScript scanner.utf8

theorem scalar_spec (src : Slice U8) (pos limit : Usize) :
    scalar src pos limit ⦃ r => match r with
      | some p => pos.val < limit.val ∧ p.next.val ≤ limit.val ∧
        sourceCharacter (specSource src) pos.val = .scalar p.value.val p.next.val
      | none => Regex.collect (specSource src) limit.val pos.val = [] ⦄ := by
  unfold scalar
  by_cases over : pos >= limit
  · rw [ite_eq_left over, WP.spec_ok]
    dsimp only
    rw [Regex.collect.eq_def, dite_eq_right (by scalar_tac)]
  rw [ite_eq_right over]
  have inside : pos.val < limit.val := by scalar_tac
  apply WP.spec_bind (scan_source_character_spec src pos)
  intro r hr
  have stop : (∀ n next, sourceCharacter (specSource src) pos.val = .scalar n next →
      ¬ next ≤ limit.val) → Regex.collect (specSource src) limit.val pos.val = [] := by
    intro h
    rw [Regex.collect.eq_def, dite_eq_left inside]
    split
    next n next read => rw [ite_eq_right (h n next read)]
    · rfl
  cases r with
  | Err e =>
    refine (WP.spec_ok _).mpr (stop ?_)
    intro n next h
    rw [← hr] at h
    cases h
  | Ok o =>
    cases o with
    | none =>
      refine (WP.spec_ok _).mpr (stop ?_)
      intro n next h
      rw [← hr] at h
      cases h
    | some p =>
      dsimp only
      by_cases low : p.next <= limit
      · rw [ite_eq_left low]
        exact (WP.spec_ok _).mpr ⟨inside, by scalar_tac, hr.symm⟩
      · rw [ite_eq_right low]
        refine (WP.spec_ok _).mpr (stop ?_)
        intro n next h
        rw [← hr] at h
        cases h
        scalar_tac

theorem encode_spec (units : alloc.vec.Vec Unit) (value : U32) (span : text.Span)
    (room : units.val.length + (Regex.encode value.val (specSpan span)).length ≤ Usize.max) :
    encode units value span ⦃ r => r.val.map specUnit =
      units.val.map specUnit ++ Regex.encode value.val (specSpan span) ⦄ := by
  unfold encode
  apply WP.spec_bind (scanner.string.utf16_spec value)
  intro r hr
  unfold Regex.encode at room ⊢
  rw [← hr] at room ⊢
  have one : scanner.string.specUnits r = Spec.TypeScript.utf16 value.val := hr
  cases r with
  | Empty =>
    dsimp only [scanner.string.specUnits, single] at room ⊢
    rw [Std.bind_ok]
    step as ⟨us, hu⟩
    rw [hu, List.map_append]
    rfl
  | Single x =>
    dsimp only [scanner.string.specUnits, single] at room ⊢
    rw [Std.bind_ok]
    step as ⟨us, hu⟩
    rw [hu, List.map_append]
    rfl
  | Pair a b =>
    dsimp only [scanner.string.specUnits, single] at room ⊢
    simp only [List.length_cons, List.length_nil] at room
    step as ⟨us, hu⟩
    have fewer : us.val.length < Usize.max := by
      rw [hu, List.length_append, List.length_singleton]
      scalar_tac
    apply WP.spec_mono (alloc.vec.Vec.push_spec us _ fewer)
    intro vs hv
    rw [hv, hu, List.map_append, List.map_append, List.append_assoc]
    rfl

theorem view_loop_spec (src : Slice U8) (stop : Usize) (fuel : Nat) :
    ∀ (units : alloc.vec.Vec Unit) (pos : Usize), stop.val - pos.val ≤ fuel →
      units.val.length ≤ pos.val →
      view_loop stop src units pos ⦃ r => r.val.map specUnit =
        units.val.map specUnit ++ Regex.collect (specSource src) stop.val pos.val ⦄ := by
  induction fuel with
  | zero =>
    intro units pos few short
    rw [view_loop.eq_def]
    apply WP.spec_bind (scalar_spec src pos stop)
    intro r hr
    cases r with
    | none =>
      refine (WP.spec_ok _).mpr ?_
      rw [show Regex.collect (specSource src) stop.val pos.val = [] from hr, List.append_nil]
    | some p =>
      obtain ⟨low, _⟩ := hr
      exact absurd low (by scalar_tac)
  | succ fuel ih =>
    intro units pos few short
    rw [view_loop.eq_def]
    apply WP.spec_bind (scalar_spec src pos stop)
    intro r hr
    cases r with
    | none =>
      refine (WP.spec_ok _).mpr ?_
      rw [show Regex.collect (specSource src) stop.val pos.val = [] from hr, List.append_nil]
    | some p =>
      obtain ⟨low, far, read⟩ := hr
      have length_ := Regex.encode_length (specSpan ⟨pos, p.next⟩) read
      have more := sourceCharacter_bounds read
      dsimp only
      apply WP.spec_bind (encode_spec units p.value ⟨pos, p.next⟩ (by scalar_tac))
      intro us hu
      have grown : us.val.length ≤ p.next.val := by
        have := congrArg List.length hu
        rw [List.length_map, List.length_append, List.length_map] at this
        scalar_tac
      apply WP.spec_mono (ih us p.next (by scalar_tac) grown)
      intro r hr
      have split_ : Regex.collect (specSource src) stop.val pos.val =
          Regex.encode p.value.val ⟨pos.val, p.next.val⟩ ++
            Regex.collect (specSource src) stop.val p.next.val := by
        rw [Regex.collect.eq_def, dite_eq_left low]
        split
        next n next again =>
          rw [read] at again
          cases again
          rw [ite_eq_left far]
        next other => exact absurd read (other _ _)
      rw [hr, hu, split_, List.append_assoc]
      rfl

theorem view_spec (src : Slice U8) (start stop : Usize) (first : 2 ≤ start.val ∨
    (1 ≤ start.val ∧ stop.val < Usize.max)) :
    view src start stop ⦃ r => r.Fits ∧
      r.spec = Regex.view (specSource src) start.val stop.val ⦄ := by
  unfold view
  apply WP.spec_bind (view_loop_spec src stop _ (alloc.vec.Vec.new Unit) start (Nat.le_refl _)
    (Nat.zero_le _))
  intro units hu
  change units.val.map specUnit = Regex.collect (specSource src) stop.val start.val at hu
  obtain ⟨sound, length_⟩ := Regex.collect_sound (specSource src) stop.val start.val
  rw [← hu] at sound length_
  rw [List.length_map] at length_
  refine (WP.spec_ok _).mpr ⟨?_, ?_⟩
  · have at_ (i : Nat) : (View.spec ⟨⟨start, stop⟩, units⟩).units[i]? =
        (units.val.map specUnit)[i]? := by
      simp [View.spec]
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only
      rcases first with a | a <;> scalar_tac
    · intro u hu
      obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hu
      have got := sound i (specUnit u) (by
        rw [List.getElem?_map, List.getElem?_eq_getElem hi, e]
        rfl)
      exact ⟨got.1, got.2.1⟩
    · intro i
      rw [Regex.View.point, Regex.View.code, at_]
      cases found : (units.val.map specUnit)[i]? with
      | none => exact Iff.rfl
      | some u => exact (sound i u found).2.2.2
    · intro i inside
      rw [View.spec_size] at inside ⊢
      rw [Regex.View.width, at_, List.getElem?_eq_getElem (by rw [List.length_map]; exact inside)]
      have got := (sound i _ (List.getElem?_eq_getElem (by rw [List.length_map]; exact inside))).2.2.1
      exact Nat.le_trans got (Nat.le_of_eq (List.length_map _))
  · unfold View.spec Regex.view
    dsimp only
    rw [hu]
    rfl

end seedbed_typescript.check.regex.view
