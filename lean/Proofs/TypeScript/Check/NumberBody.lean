import Proofs.TypeScript.Check.NumberLoops
import Proofs.TypeScript.Check.NumberUnits
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.number_key

open Spec.TypeScript Spec.TypeScript.Full

structure Split where
  whole : List Nat
  fraction : Option (List Nat)

def Split.add (s : Split) (c : Nat) : Split :=
  match s.fraction with
  | none => if c = 46 then { s with fraction := some [] } else { s with whole := s.whole ++ [c] }
  | some f => { s with fraction := some (f ++ [c]) }

def Split.text (s : Split) : List Nat :=
  s.whole ++ (s.fraction.getD [])

def Split.digits (s : Split) : List Nat :=
  s.text.dropWhile (· == 48)

def split (ws : List Nat) : Split := ws.foldl Split.add ⟨[], none⟩

theorem split_some (ws w f : List Nat) :
    ws.foldl Split.add ⟨w, some f⟩ = ⟨w, some (f ++ ws)⟩ := by
  induction ws generalizing f with
  | nil => rw [List.append_nil]; rfl
  | cons c ws ih =>
    rw [List.foldl_cons]
    change ws.foldl Split.add ⟨w, some (f ++ [c])⟩ = _
    rw [ih, List.append_assoc]
    rfl

theorem split_none (ws w : List Nat) :
    ws.foldl Split.add ⟨w, none⟩ =
      ⟨w ++ (ws.span (· != 46)).1, match (ws.span (· != 46)).2 with
        | [] => none
        | _ :: rest => some rest⟩ := by
  rw [List.span_eq_takeWhile_dropWhile]
  induction ws generalizing w with
  | nil => rw [List.takeWhile_nil, List.append_nil]; rfl
  | cons c ws ih =>
    rw [List.foldl_cons, List.takeWhile_cons, List.dropWhile_cons]
    by_cases dot : c = 46
    · rw [dot]
      change ws.foldl Split.add ⟨w, some []⟩ = _
      rw [split_some]
      change _ = Split.mk (w ++ []) (some ws)
      rw [List.append_nil]
      rfl
    · have other : (c != 46) = true := bne_iff_ne.mpr dot
      rw [other]
      have step : Split.add ⟨w, none⟩ c = ⟨w ++ [c], none⟩ := by
        change (if c = 46 then _ else _) = _
        rw [ite_eq_right dot]
      rw [step, ih]
      simp only [↓reduceIte, List.append_assoc, List.singleton_append]

def reads (ds : List Nat) : Nat := ds.foldl (fun n c => n * 10 + value c) 0

theorem reads_push (ds : List Nat) (c : Nat) : reads (ds ++ [c]) = reads ds * 10 + value c := by
  unfold reads
  rw [List.foldl_append]
  rfl

theorem reads_lt (ds : List Nat) : reads ds < 16 ^ ds.length := by
  induction ds using List.reverseRecOn with
  | nil => decide
  | append_singleton ds c ih =>
    rw [reads_push, List.length_append]
    change _ < 16 ^ (ds.length + 1)
    rw [Nat.pow_succ]
    have := value_lt c
    generalize 16 ^ ds.length = p at *
    generalize reads ds = r at *
    scalar_tac

theorem reads_capped {k : Nat} (ds : List Nat) (le : ds.length ≤ k) :
    NumberKey.readDigits 10 (16 ^ k) ds = reads ds := by
  unfold NumberKey.readDigits reads
  induction ds using List.reverseRecOn with
  | nil => rfl
  | append_singleton ds c ih =>
    rw [List.foldl_append, List.foldl_append]
    have short : ds.length + 1 ≤ k := by
      rw [List.length_append] at le
      exact le
    rw [ih (Nat.le_of_succ_le short)]
    change min _ (reads ds * 10 + value c) = reads ds * 10 + value c
    rw [← reads_push]
    refine Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_lt_of_le (reads_lt _) ?_))
    exact Nat.pow_le_pow_right (by decide) (by rw [List.length_append]; exact short)

abbrev limit : Nat := NumberKey.precision

theorem kept_val : KEPT.val = (limit : Nat) := by
  unfold KEPT
  rfl

structure Reads (b : Body) (s : Split) : Prop where
  value : big.Is b.value (reads (s.digits.take limit))
  count : b.count.val = s.digits.length
  fraction : b.fraction.val = (s.fraction.getD []).length
  dropped : b.dropped = (s.digits.drop limit).any (· != 48)
  pointed : b.pointed = s.fraction.isSome

theorem push_digits (s : Split) (c : Nat) (h : s.fraction.isSome = true ∨ c ≠ 46) :
    (s.add c).text = s.text ++ [c] ∧ (s.add c).fraction.isSome = s.fraction.isSome ∧
      ((s.add c).fraction.getD []).length =
        (s.fraction.getD []).length + if s.fraction.isSome then 1 else 0 := by
  rcases s with ⟨w, _ | f⟩
  · have other : c ≠ 46 := h.resolve_left Bool.false_ne_true
    have e : Split.add ⟨w, none⟩ c = ⟨w ++ [c], none⟩ := by
      change (if c = 46 then _ else _) = _
      rw [ite_eq_right other]
    rw [e]
    refine ⟨?_, rfl, rfl⟩
    change w ++ [c] ++ [] = w ++ [] ++ [c]
    rw [List.append_nil, List.append_nil]
  · refine ⟨?_, rfl, ?_⟩
    · change w ++ (f ++ [c]) = w ++ f ++ [c]
      rw [List.append_assoc]
    · change (f ++ [c]).length = f.length + 1
      rw [List.length_append]
      rfl

theorem trimmed (xs : List Nat) (c : Nat) :
    (xs ++ [c]).dropWhile (· == 48) =
      if xs.dropWhile (· == 48) = [] ∧ c = 48 then [] else xs.dropWhile (· == 48) ++ [c] := by
  induction xs with
  | nil =>
    rw [List.nil_append, List.dropWhile_cons, List.dropWhile_nil]
    by_cases zero : c = 48
    · rw [zero]
      rfl
    · rw [beq_eq_false_iff_ne.mpr zero]
      change [c] = _
      rw [ite_eq_right (fun h : ([] : List Nat) = [] ∧ c = 48 => zero h.2)]
      rfl
  | cons x xs ih =>
    rw [List.cons_append, List.dropWhile_cons, List.dropWhile_cons]
    cases x == 48 with
    | true => exact ih
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right (fun h => List.cons_ne_nil _ _ h.1)]
      rfl

theorem limit_room : 16 ^ (limit + 1) ≤ 2 ^ (4 * (limit + 1)) := by
  rw [Nat.pow_mul]

theorem fits_scaled {ds : List Nat} (h : ds.length ≤ limit) {a : Nat} (ha : a < 16) :
    reads ds * 10 + a < big.top := by
  have low := reads_lt ds
  have small : 16 ^ ds.length ≤ 16 ^ limit := Nat.pow_le_pow_right (by decide) h
  have grown : reads ds * 10 + a < 16 ^ (limit + 1) := by
    rw [Nat.pow_succ]
    generalize 16 ^ limit = p at *
    generalize 16 ^ ds.length = q at *
    generalize reads ds = r at *
    scalar_tac
  exact Nat.lt_of_lt_of_le grown (Nat.le_trans limit_room (rounding.top_ge (by decide)))

theorem digit_step_spec {b : Body} {s : Split} (h : Reads b s) (x : U8)
    (plain : s.fraction.isSome = true ∨ x.val ≠ 46)
    (c0 : b.count.val ≤ 18446744073709551615) (f0 : b.fraction.val ≤ 18446744073709551615) :
    digit_step b x ⦃ r => Reads r (s.add x.val) ⦄ := by
  obtain ⟨text, some_, len⟩ := push_digits s x.val plain
  have digits : (s.add x.val).digits =
      if s.digits = [] ∧ x.val = 48 then [] else s.digits ++ [x.val] := by
    unfold Split.digits
    rw [text, trimmed]
  have f1 : 0 ≤ b.fraction.val := by rw [h.fraction]; exact Int.natCast_nonneg _
  have c1 : 0 ≤ b.count.val := by rw [h.count]; exact Int.natCast_nonneg _
  rw [digit_step]
  have more : (if b.pointed = true then b.fraction + 1#i128 else ok b.fraction) ⦃ r =>
      r.val = ((s.add x.val).fraction.getD []).length ⦄ := by
    rw [len, h.pointed]
    have eq := h.fraction
    clear digits text some_ h plain len
    by_cases on : s.fraction.isSome = true
    · rw [ite_eq_left on, ite_eq_left on]
      step as ⟨r, hr⟩
      rw [hr, eq]
      rfl
    · rw [ite_eq_right on, ite_eq_right on]
      exact (WP.spec_ok _).mpr eq
  apply WP.spec_bind more
  intro f hf
  have step_ : (b.count + 1#i128) ⦃ r => r.val = b.count.val + 1 ⦄ := by
    clear digits text some_ h plain len hf f0 f1
    step as ⟨r, hr⟩
    exact hr
  have pointed : b.pointed = (s.add x.val).fraction.isSome := by rw [some_]; exact h.pointed
  have full : (s.digits ≠ [] ∨ x.val ≠ 48) → (do
      let i1 ← b.count + 1#i128
      if i1 <= KEPT then do
        let i2 ← digit x
        let v ← big.scaled b.value 10#i128 i2
        ok { b with value := v, count := i1, fraction := f }
      else if (x != 48#u8) = true then
        ok { b with count := i1, fraction := f, dropped := true }
      else ok { b with count := i1, fraction := f }) ⦃ r => Reads r (s.add x.val) ⦄ := by
    intro some1
    have grown : (s.add x.val).digits = s.digits ++ [x.val] := by
      rw [digits, ite_eq_right (fun both => some1.elim (· both.1) (· both.2))]
    have length : (s.add x.val).digits.length = s.digits.length + 1 := by
      rw [grown, List.length_append]
      rfl
    apply WP.spec_bind step_
    intro n hn
    have count : n.val = (s.add x.val).digits.length := by rw [hn, h.count, length]; rfl
    by_cases room : n ≤ KEPT
    · rw [ite_eq_left room]
      have short : s.digits.length + 1 ≤ limit := by
        have room1 : n.val ≤ KEPT.val := room
        rw [kept_val, count, length] at room1
        exact Int.ofNat_le.mp room1
      have before : s.digits.take limit = s.digits :=
        List.take_of_length_le (Nat.le_of_succ_le short)
      apply WP.spec_bind (digit_spec x)
      rintro d ⟨d0, hd, d1⟩
      have value := h.value
      rw [before] at value
      have fits : reads s.digits * (10#i128).val.toNat + d.val.toNat < big.top := by
        rw [hd]
        exact fits_scaled (Nat.le_of_succ_le short) (value_lt _)
      apply WP.spec_bind (big.scaled_spec value 10#i128 d ⟨by decide, by decide⟩
        ⟨d0, Int.lt_trans d1 (by decide)⟩ fits)
      intro v hv
      refine (WP.spec_ok _).mpr ⟨?_, count, hf, ?_, pointed⟩
      · rw [List.take_of_length_le (by rw [length]; exact short), grown, reads_push, ← hd]
        exact hv
      · change b.dropped = _
        rw [h.dropped, List.drop_eq_nil_of_le (Nat.le_of_succ_le short),
          List.drop_eq_nil_of_le (by rw [length]; exact short)]
    · rw [ite_eq_right room]
      have long : limit ≤ s.digits.length := by
        have room1 : ¬n.val ≤ KEPT.val := room
        rw [kept_val, count, length] at room1
        exact Nat.le_of_lt_succ (Nat.not_le.mp fun le => room1 (Int.ofNat_le.mpr le))
      have front : (s.add x.val).digits.take limit = s.digits.take limit := by
        rw [grown, List.take_append_of_le_length long]
      have back : (s.add x.val).digits.drop limit = s.digits.drop limit ++ [x.val] := by
        rw [grown, List.drop_append_of_le_length long]
      by_cases zero : x = 48#u8
      · rw [zero]
        refine (WP.spec_ok _).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [← zero, front]
          exact h.value
        · rw [← zero]
          exact count
        · rw [← zero]
          exact hf
        · rw [← zero, back, List.any_append, ← h.dropped, zero]
          exact (Bool.or_false _).symm
        · rw [← zero]
          exact pointed
      · rw [ite_eq_left (bne_iff_ne.mpr zero)]
        refine (WP.spec_ok _).mpr ⟨by rw [front]; exact h.value, count, hf, ?_, pointed⟩
        rw [back, List.any_append]
        have other : x.val ≠ 48 := by
          clear digits text some_ h plain len hf f0 f1 grown length count front back
          scalar_tac
        change true = (_ || (x.val != 48 || false))
        rw [bne_iff_ne.mpr other, Bool.true_or, Bool.or_true]
  by_cases none : b.count = 0#i128
  · rw [ite_eq_left none]
    have empty : s.digits = [] := by
      have eq := h.count
      rw [none] at eq
      exact List.eq_nil_of_length_eq_zero (Int.ofNat_inj.mp eq.symm)
    by_cases zero : x = 48#u8
    · rw [ite_eq_left zero, WP.spec_ok]
      have same : (s.add x.val).digits = s.digits := by
        rw [digits, ite_eq_left ⟨empty, by rw [zero]; rfl⟩, empty]
      exact ⟨by rw [same]; exact h.value, by rw [same]; exact h.count, hf,
        by rw [same]; exact h.dropped, pointed⟩
    · rw [ite_eq_right zero]
      exact full (Or.inr (by
        clear digits text some_ h plain len hf f0 f1 empty full
        scalar_tac))
  · rw [ite_eq_right none]
    refine full (Or.inl fun empty => none ?_)
    have eq := h.count
    rw [empty] at eq
    clear digits text some_ h plain len hf f0 f1 empty full
    change b.count.val = 0 at eq
    scalar_tac

end seedbed_typescript.check.number_key
