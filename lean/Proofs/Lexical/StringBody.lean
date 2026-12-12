import Proofs.Lexical.StringRe

namespace Proofs.Lexical.Strings

open Spec.Lexical Spec.Lexical.Re Proofs.Lexical.Re

structure Body (q : Nat) (t : Re) : Prop where
  quote : q = 39 ∨ q = 34
  not_nullable : t.nullable = false
  classes : Classes t
  live : ∃ v, t.accepts v = true
  plain : ∀ c, c ≠ q → c ≠ 92 → c ≠ 10 → c ≠ 13 → den (t.deriv c) = den t
  backslash : den (t.deriv 92) = den (escaped t)
  lf : den (t.deriv 10) + den t = den t

theorem classes_newline : Classes newline := by
  rw [newline_eq]
  exact ⟨⟨⟨13, rfl⟩, ⟨10, rfl⟩⟩, ⟨13, rfl⟩, ⟨10, rfl⟩⟩

theorem classes_tail : Classes tail := ⟨classes_newline, ⟨0, rfl⟩⟩

theorem classes_quote (q : Nat) : Classes (char (· == q)) := ⟨q, beq_self_eq_true q⟩

theorem classes_stringitem (q : Nat) (hq : q = 39 ∨ q = 34) : Classes (stringitem q) := by
  rw [stringitem_eq]
  refine ⟨⟨97, ?_⟩, ⟨92, rfl⟩, classes_tail⟩
  rcases hq with rfl | rfl <;> rfl

theorem classes_longstringitem (q : Nat) (hq : q = 39 ∨ q = 34) : Classes (longstringitem q) :=
  ⟨classes_stringitem q hq, classes_newline⟩

theorem classes_short (q : Nat) (hq : q = 39 ∨ q = 34) : Classes (short_body q) :=
  ⟨classes_stringitem q hq, classes_quote q⟩

theorem classes_long (q : Nat) (hq : q = 39 ∨ q = 34) : Classes (long_body q) :=
  have hi := classes_longstringitem q hq
  have hc := classes_quote q
  ⟨⟨hi, ⟨hc, hi⟩, ⟨hc, ⟨hc, hi⟩⟩⟩, ⟨hc, ⟨hc, hc⟩⟩⟩

theorem classes_long_one (q : Nat) (hq : q = 39 ∨ q = 34) : Classes (long_one q) :=
  have hi := classes_longstringitem q hq
  have hc := classes_quote q
  ⟨⟨⟨hi, ⟨hc, hi⟩⟩, classes_long q hq⟩, ⟨hc, hc⟩⟩

theorem classes_long_two (q : Nat) (hq : q = 39 ∨ q = 34) : Classes (long_two q) :=
  ⟨⟨classes_longstringitem q hq, classes_long q hq⟩, classes_quote q⟩

theorem classes_escaped (t : Re) (h : Classes t) : Classes (escaped t) := ⟨classes_tail, h⟩

theorem classes_after_cr (t : Re) (h : Classes t) : Classes (after_cr t) := ⟨h, ⟨⟨10, rfl⟩, h⟩⟩

theorem escaped_nullable (t : Re) : (escaped t).nullable = false := by
  simp only [escaped, nullable, tail_nullable, Bool.false_and]

theorem after_cr_nullable (t : Re) : (after_cr t).nullable = t.nullable := by
  simp only [after_cr, nullable, Bool.false_and, Bool.or_false]

theorem escaped_trans (t : Re) (c : Nat) :
    den ((escaped t).deriv c) = (den (newline.deriv c) + 1) * den t := by
  unfold escaped
  rw [den_deriv_seq _ _ _ tail_nullable, den_tail]

theorem escaped_cr (t : Re) : den ((escaped t).deriv 13) = den (after_cr t) := by
  rw [escaped_trans, den_newline]
  have e : ((13 : Nat) == 10) = false := rfl
  simp only [after_cr, den_alt, den_seq, beq_self_eq_true, e, ↓reduceIte, Bool.false_eq_true,
    Lang.one_mul', add_zero, add_assoc, Lang.add_self, Lang.add_mul']
  exact add_comm _ _

theorem escaped_other (t : Re) (c : Nat) (h : c ≠ 13) : den ((escaped t).deriv c) = den t := by
  rw [escaped_trans, den_newline, beq_f h]
  by_cases h10 : c = 10
  · subst h10
    simp only [Bool.false_eq_true, ↓reduceIte, Lang.zero_mul', beq_self_eq_true, zero_add,
      Lang.add_self, Lang.one_mul']
  · simp only [Bool.false_eq_true, ↓reduceIte, Lang.zero_mul', beq_f h10, zero_add,
      Lang.one_mul']

theorem after_cr_trans (t : Re) (c : Nat) :
    den ((after_cr t).deriv c) = den (t.deriv c) + (if (c == 10) = true then 1 else 0) * den t := by
  unfold after_cr
  rw [den_deriv_alt, den_deriv_seq_char, is_lf]

theorem after_cr_lf (t : Re) (h : den (t.deriv 10) + den t = den t) :
    den ((after_cr t).deriv 10) = den t := by
  rw [after_cr_trans]
  simp only [beq_self_eq_true, ↓reduceIte, Lang.one_mul', h]

theorem after_cr_other (t : Re) (c : Nat) (h : c ≠ 10) :
    den ((after_cr t).deriv c) = den (t.deriv c) := by
  rw [after_cr_trans, beq_f h]
  simp only [Bool.false_eq_true, ↓reduceIte, Lang.zero_mul', add_zero]

theorem escaped_live (t : Re) (h : ∃ v, t.accepts v = true) : ∃ v, (escaped t).accepts v = true := by
  obtain ⟨v, hv⟩ := h
  exact ⟨0 :: v, by rw [accepts_cons, accepts_of_den (escaped_other t 0 (by decide)), hv]⟩

theorem after_cr_live (t : Re) (h : ∃ v, t.accepts v = true) :
    ∃ v, (after_cr t).accepts v = true := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v, by rw [after_cr, accepts_alt, hv, Bool.true_or]⟩

theorem short_trans (q c : Nat) :
    den ((short_body q).deriv c) = den ((stringitem q).deriv c) * den (short_body q) +
      (if (c == q) = true then 1 else 0) := by
  unfold short_body
  rw [den_deriv_star_seq, den_quote]

theorem short_plain (q c : Nat) (h1 : c ≠ q) (h2 : c ≠ 92) (h3 : c ≠ 10) (h4 : c ≠ 13) :
    den ((short_body q).deriv c) = den (short_body q) := by
  rw [short_trans, den_item]
  simp [beq_f h1, beq_f h2, beq_f h3, beq_f h4, Lang.zero_mul', Lang.one_mul']

theorem short_dead (q c : Nat) (hq : q = 39 ∨ q = 34) (h : c = 10 ∨ c = 13) :
    den ((short_body q).deriv c) = 0 := by
  rw [short_trans, den_item]
  rcases hq with rfl | rfl <;> rcases h with rfl | rfl <;>
    simp [Lang.zero_mul']

theorem short_quote (q : Nat) (hq : q = 39 ∨ q = 34) : den ((short_body q).deriv q) = 1 := by
  rw [short_trans, den_item]
  rcases hq with rfl | rfl <;> simp [Lang.zero_mul']

theorem short_backslash (q : Nat) (hq : q = 39 ∨ q = 34) :
    den ((short_body q).deriv 92) = den (escaped (short_body q)) := by
  rw [short_trans, den_item]
  simp only [escaped, den_seq]
  rcases hq with rfl | rfl <;> simp [Lang.one_mul']

theorem short_body_spec (q : Nat) (hq : q = 39 ∨ q = 34) : Body q (short_body q) where
  quote := hq
  not_nullable := rfl
  classes := classes_short q hq
  live := ⟨[q], by rw [accepts_cons, accepts_of_den ((short_quote q hq).trans den_empty.symm)]; rfl⟩
  plain := short_plain q
  backslash := short_backslash q hq
  lf := by rw [short_dead q 10 hq (Or.inl rfl), zero_add]

theorem long_trans (q c : Nat) :
    den ((long_body q).deriv c) =
      (den ((longstringitem q).deriv c) + ((if (c == q) = true then 1 else 0) * den (longstringitem q) +
        (if (c == q) = true then 1 else 0) * den (seq (char (· == q)) (longstringitem q)))) *
        den (long_body q) +
      (if (c == q) = true then 1 else 0) * den (seq (char (· == q)) (char (· == q))) := by
  unfold long_body
  rw [den_deriv_star_seq]
  unfold long_item
  rw [den_deriv_alt, den_deriv_alt, den_deriv_seq_char, den_deriv_seq_char, den_deriv_seq_char]

theorem long_one_trans (q c : Nat) :
    den ((long_one q).deriv c) =
      (den ((longstringitem q).deriv c) + (if (c == q) = true then 1 else 0) * den (longstringitem q)) *
        den (long_body q) + (if (c == q) = true then 1 else 0) * den (char (· == q)) := by
  unfold long_one
  rw [den_deriv_alt, den_deriv_seq _ _ _ (by simp only [nullable, longstringitem_nullable,
    Bool.false_and, Bool.or_false]), den_deriv_alt, den_deriv_seq_char, den_deriv_seq_char]

theorem long_two_trans (q c : Nat) :
    den ((long_two q).deriv c) = den ((longstringitem q).deriv c) * den (long_body q) +
      (if (c == q) = true then 1 else 0) := by
  unfold long_two
  rw [den_deriv_alt, den_deriv_seq _ _ _ (longstringitem_nullable q), den_quote]

theorem long_item_quote (q : Nat) (hq : q = 39 ∨ q = 34) : den ((longstringitem q).deriv q) = 0 := by
  rw [den_long_item, den_item, den_newline]
  rcases hq with rfl | rfl <;> simp [Lang.zero_mul']

theorem long_plain (q c : Nat) (h1 : c ≠ q) (h2 : c ≠ 92) (h3 : c ≠ 10) (h4 : c ≠ 13) :
    den ((long_body q).deriv c) = den (long_body q) := by
  rw [long_trans, den_long_item, den_item, den_newline]
  simp [beq_f h1, beq_f h2, beq_f h3, beq_f h4, Lang.zero_mul', Lang.one_mul']

theorem long_backslash (q : Nat) (hq : q = 39 ∨ q = 34) :
    den ((long_body q).deriv 92) = den (escaped (long_body q)) := by
  rw [long_trans, den_long_item, den_item, den_newline]
  simp only [escaped, den_seq]
  rcases hq with rfl | rfl <;> simp [Lang.zero_mul', Lang.one_mul']

theorem long_lf (q : Nat) (hq : q = 39 ∨ q = 34) :
    den ((long_body q).deriv 10) + den (long_body q) = den (long_body q) := by
  rw [long_trans, den_long_item, den_item, den_newline]
  rcases hq with rfl | rfl <;> simp [Lang.zero_mul', Lang.one_mul', Lang.add_self]

theorem long_cr (q : Nat) (hq : q = 39 ∨ q = 34) :
    den ((long_body q).deriv 13) = den (after_cr (long_body q)) := by
  rw [long_trans, den_long_item, den_item, den_newline]
  simp only [after_cr, den_alt, den_seq]
  rcases hq with rfl | rfl <;> simp [Lang.zero_mul', Lang.one_mul', Lang.add_mul'] <;>
    exact add_comm _ _

theorem long_quote (q : Nat) (hq : q = 39 ∨ q = 34) :
    den ((long_body q).deriv q) = den (long_one q) := by
  rw [long_trans, long_item_quote q hq]
  unfold long_one
  simp only [beq_self_eq_true, ↓reduceIte, Lang.one_mul', zero_add, den_alt, den_seq]

theorem long_one_quote (q : Nat) (hq : q = 39 ∨ q = 34) :
    den ((long_one q).deriv q) = den (long_two q) := by
  rw [long_one_trans, long_item_quote q hq]
  unfold long_two
  simp only [beq_self_eq_true, ↓reduceIte, Lang.one_mul', zero_add, den_alt, den_seq]

theorem long_two_quote (q : Nat) (hq : q = 39 ∨ q = 34) : den ((long_two q).deriv q) = 1 := by
  rw [long_two_trans, long_item_quote q hq]
  simp only [Lang.zero_mul', beq_self_eq_true, ↓reduceIte, zero_add]

theorem long_one_other (q c : Nat) (h : c ≠ q) :
    den ((long_one q).deriv c) = den ((long_body q).deriv c) := by
  rw [long_one_trans, long_trans, beq_f h]
  simp only [Bool.false_eq_true, ↓reduceIte, Lang.zero_mul', add_zero]

theorem long_two_other (q c : Nat) (h : c ≠ q) :
    den ((long_two q).deriv c) = den ((long_body q).deriv c) := by
  rw [long_two_trans, long_trans, beq_f h]
  simp only [Bool.false_eq_true, ↓reduceIte, Lang.zero_mul', add_zero]

theorem long_two_live (q : Nat) (hq : q = 39 ∨ q = 34) : ∃ v, (long_two q).accepts v = true :=
  ⟨[q], by rw [accepts_cons, accepts_of_den ((long_two_quote q hq).trans den_empty.symm)]; rfl⟩

theorem long_one_live (q : Nat) (hq : q = 39 ∨ q = 34) : ∃ v, (long_one q).accepts v = true := by
  obtain ⟨v, hv⟩ := long_two_live q hq
  exact ⟨q :: v, by rw [accepts_cons, accepts_of_den (long_one_quote q hq), hv]⟩

theorem long_body_spec (q : Nat) (hq : q = 39 ∨ q = 34) : Body q (long_body q) where
  quote := hq
  not_nullable := rfl
  classes := classes_long q hq
  live := by
    obtain ⟨v, hv⟩ := long_one_live q hq
    exact ⟨q :: v, by rw [accepts_cons, accepts_of_den (long_quote q hq), hv]⟩
  plain := long_plain q
  backslash := long_backslash q hq
  lf := long_lf q hq

end Proofs.Lexical.Strings
