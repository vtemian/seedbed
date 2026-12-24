import Proofs.TypeScript.Parser.FullKeyEqual
import Spec.TypeScript.Full.CheckAmbientModuleSteps
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.ambient_module_check

open Spec.TypeScript
open parser.full

variable {src : Slice U8} {key : check_keys.Key} {xs : List Nat}

private theorem is_eq (u v : U32) : (u = v) = ((u.val == v.val) = true) := by
  rw [beq_iff_eq, UScalar.eq_equiv]

private theorem stars_loop_spec (reads : key.Reads src xs) (seen : Bool) :
    stars_loop key src seen ⦃ r => r = decide (xs.count 42 + seen.toNat > 1) ⦄ := by
  induction xs generalizing key seen with
  | nil =>
    rw [stars_loop]
    apply WP.spec_bind (check_keys.take_spec reads)
    intro got step
    cases step
    cases seen <;> exact (WP.spec_ok _).mpr rfl
  | cons v xs ih =>
    rw [stars_loop]
    apply WP.spec_bind (check_keys.take_spec reads)
    intro got step
    cases step with
    | @more _ u k rest =>
      change (if u = 42#u32 then (if seen = true then ok true else stars_loop k src true)
        else stars_loop k src seen) ⦃ _ ⦄
      by_cases star : u = 42#u32
      · have val : u.val = 42 := by
          rw [star]
          rfl
        rw [ite_eq_left star, val]
        cases seen with
        | true =>
          refine (WP.spec_ok _).mpr (Eq.symm (decide_eq_true ?_))
          change List.count 42 (42 :: xs) + 1 > 1
          rw [List.count_cons_self]
          exact Nat.succ_lt_succ (Nat.succ_pos _)
        | false =>
          have again := ih rest true
          change stars_loop k src true ⦃ r => r = decide (List.count 42 (42 :: xs) + 0 > 1) ⦄
          rw [List.count_cons_self]
          exact again
      · have ne : u.val ≠ 42 := fun eq => star (UScalar.eq_equiv _ _ |>.mpr eq)
        rw [List.count_cons_of_ne ne]
        rw [ite_eq_right star]
        exact ih rest seen

theorem stars_spec (reads : key.Reads src xs) :
    stars src key ⦃ r => r = decide (xs.count 42 > 1) ⦄ :=
  stars_loop_spec reads false

private def separates (u : Nat) : Bool := u == 47 || u == 92

private theorem separator_eq (u : U32) : separator u = ok (separates u.val) := by
  simp only [separator, separates, is_eq]
  change (if (u.val == 47) = true then _ else ok (decide ((u.val == 92) = true))) = _
  rw [Bool.decide_eq_true]
  cases u.val == 47 <;> rfl

private theorem end_cons (u : Nat) (ys : List Nat) :
    Full.separatorOrEnd (u :: ys) = separates u := by
  by_cases a : u = 47
  · rw [a]
    rfl
  · by_cases b : u = 92
    · rw [b]
      rfl
    · rw [separates, beq_eq_false_iff_ne.mpr a, beq_eq_false_iff_ne.mpr b]
      unfold Full.separatorOrEnd
      split <;> first | rfl | (simp_all)

private theorem ends_spec (reads : key.Reads src xs) :
    ends src key ⦃ r => r = Full.separatorOrEnd xs ⦄ := by
  rw [ends]
  apply WP.spec_bind (check_keys.take_spec reads)
  intro got step
  cases step with
  | done => exact (WP.spec_ok _).mpr rfl
  | @more _ u _ _ =>
    change separator u ⦃ _ ⦄
    rw [separator_eq, end_cons]
    exact (WP.spec_ok _).mpr rfl

private def letters (u : Nat) : Bool := (65 ≤ u && u ≤ 90) || (97 ≤ u && u ≤ 122)

private theorem letter_eq (u : U32) : letter u = ok (letters u.val) := by
  have le (a b : U32) : (a ≤ b) = (decide (a.val ≤ b.val) = true) := by
    rw [decide_eq_true_eq]
    rfl
  simp only [letter, letters, le]
  change (if decide (65 ≤ u.val) = true then if decide (u.val ≤ 90) = true then _ else
    if decide (97 ≤ u.val) = true then if decide (u.val ≤ 122) = true then _ else _ else _ else
    if decide (97 ≤ u.val) = true then if decide (u.val ≤ 122) = true then _ else _ else _) = _
  cases decide (65 ≤ u.val) <;> cases decide (u.val ≤ 90) <;> cases decide (97 ≤ u.val) <;>
    cases decide (u.val ≤ 122) <;> rfl

private def driven : List Nat → Bool
  | 58 :: tail => Full.separatorOrEnd tail
  | _ => false

private theorem driven_other {u : Nat} (ne : u ≠ 58) (ys : List Nat) :
    driven (u :: ys) = false := by
  unfold driven
  split
  · rename_i eq
    exact absurd (List.cons.inj eq).1 ne
  · rfl

private theorem dotted_other {u : Nat} (ne : u ≠ 46) (ys : List Nat) :
    Full.relativeName (46 :: u :: ys) = Full.separatorOrEnd (u :: ys) := by
  unfold Full.relativeName
  split <;> first
    | (rename_i eq; exact absurd (List.cons.inj (List.cons.inj eq).2).1 ne)
    | (simp_all)

private theorem relative_other {u : Nat} (dot : u ≠ 46) (off : separates u = false)
    (ys : List Nat) : Full.relativeName (u :: ys) = (letters u && driven ys) := by
  rw [separates, Bool.or_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne] at off
  obtain ⟨a, b⟩ := off
  cases ys with
  | nil =>
    change _ = (letters u && false)
    rw [Bool.and_false]
    unfold Full.relativeName
    split <;> first | rfl | (simp_all)
  | cons v zs =>
    by_cases colon : v = 58
    · subst v
      rw [driven, letters]
      unfold Full.relativeName
      split <;> simp_all
    · rw [driven_other colon, Bool.and_false]
      unfold Full.relativeName
      split <;> first | rfl | (simp_all)

private theorem dotted_spec (reads : key.Reads src xs) :
    dotted src key ⦃ r => r = Full.relativeName (46 :: xs) ⦄ := by
  rw [dotted]
  apply WP.spec_bind (check_keys.take_spec reads)
  intro got step
  cases step with
  | done => exact ends_spec reads
  | @more ys u k rest =>
    change (if u = 46#u32 then ends src k else ends src key) ⦃ _ ⦄
    by_cases dot : u = 46#u32
    · have val : u.val = 46 := by
        rw [dot]
        rfl
      rw [ite_eq_left dot, val]
      exact ends_spec rest
    · have ne : u.val ≠ 46 := fun eq => dot (UScalar.eq_equiv _ _ |>.mpr eq)
      rw [ite_eq_right dot]
      rw [dotted_other ne]
      exact ends_spec reads

private theorem drive_spec (reads : key.Reads src xs) :
    drive src key ⦃ r => r = driven xs ⦄ := by
  rw [drive]
  apply WP.spec_bind (check_keys.take_spec reads)
  intro got step
  cases step with
  | done => exact (WP.spec_ok _).mpr rfl
  | @more ys u k rest =>
    change (if u = 58#u32 then ends src k else ok false) ⦃ _ ⦄
    by_cases colon : u = 58#u32
    · have val : u.val = 58 := by
        rw [colon]
        rfl
      rw [ite_eq_left colon, val]
      exact ends_spec rest
    · have ne : u.val ≠ 58 := fun eq => colon (UScalar.eq_equiv _ _ |>.mpr eq)
      rw [ite_eq_right colon]
      rw [driven_other ne]
      exact (WP.spec_ok _).mpr rfl

theorem relative_spec (reads : key.Reads src xs) :
    relative src key ⦃ r => r = Full.relativeName xs ⦄ := by
  rw [relative]
  apply WP.spec_bind (check_keys.take_spec reads)
  intro got step
  cases step with
  | done => exact (WP.spec_ok _).mpr rfl
  | @more ys u k rest =>
    change (do
      let b ← separator u
      if b then ok true
      else if u = 46#u32 then dotted src k
      else do
        let b1 ← letter u
        if b1 then drive src k else ok false) ⦃ _ ⦄
    rw [separator_eq, Std.bind_ok]
    cases sep : separates u.val with
    | true =>
      rw [separates, Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at sep
      rcases sep with eq | eq <;> rw [eq] <;> exact (WP.spec_ok _).mpr rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases dot : u = 46#u32
      · have val : u.val = 46 := by
          rw [dot]
          rfl
        rw [ite_eq_left dot, val]
        exact dotted_spec rest
      · have ne : u.val ≠ 46 := fun eq => dot (UScalar.eq_equiv _ _ |>.mpr eq)
        rw [ite_eq_right dot]
        rw [letter_eq, Std.bind_ok, relative_other ne sep]
        cases letters u.val with
        | false => exact (WP.spec_ok _).mpr rfl
        | true => exact drive_spec rest

end seedbed_typescript.check.ambient_module_check
