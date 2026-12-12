import Proofs.Lexical.ReAlgebra
import Spec.Lexical.Strings

namespace Proofs.Lexical.Re

open Spec.Lexical Spec.Lexical.Re

def Classes : Re → Prop
  | .nothing => True
  | .empty => True
  | .char p => ∃ c, p c = true
  | .seq a b => Classes a ∧ Classes b
  | .alt a b => Classes a ∧ Classes b
  | .star a => Classes a

theorem classes_deriv (c : Nat) : ∀ r : Re, Classes r → Classes (r.deriv c)
  | .nothing, _ => trivial
  | .empty, _ => trivial
  | .char p, _ => by
    simp only [deriv]
    split
    · exact trivial
    · exact trivial
  | .seq a b, h => by
    simp only [deriv]
    split
    · exact ⟨⟨classes_deriv c a h.1, h.2⟩, classes_deriv c b h.2⟩
    · exact ⟨classes_deriv c a h.1, h.2⟩
  | .alt a b, h => ⟨classes_deriv c a h.1, classes_deriv c b h.2⟩
  | .star a, h => ⟨classes_deriv c a h, h⟩

theorem live_iff : ∀ r : Re, Classes r → (r.live = true ↔ ∃ v, r.accepts v = true)
  | .nothing, _ => by simp [live, accepts_nothing]
  | .empty, _ => ⟨fun _ => ⟨[], rfl⟩, fun _ => rfl⟩
  | .char p, h => by
    obtain ⟨c, hc⟩ := h
    exact ⟨fun _ => ⟨[c], by rw [accepts_char_single, hc]⟩, fun _ => rfl⟩
  | .seq a b, h => by
    rw [live, Bool.and_eq_true, live_iff a h.1, live_iff b h.2]
    constructor
    · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      exact ⟨u ++ v, (accepts_seq a b (u ++ v)).2 ⟨u, v, rfl, hu, hv⟩⟩
    · rintro ⟨w, hw⟩
      obtain ⟨u, v, -, hu, hv⟩ := (accepts_seq a b w).1 hw
      exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  | .alt a b, h => by
    rw [live, Bool.or_eq_true, live_iff a h.1, live_iff b h.2]
    constructor
    · rintro (⟨u, hu⟩ | ⟨u, hu⟩)
      · exact ⟨u, by rw [accepts_alt, hu, Bool.true_or]⟩
      · exact ⟨u, by rw [accepts_alt, hu, Bool.or_true]⟩
    · rintro ⟨u, hu⟩
      rw [accepts_alt, Bool.or_eq_true] at hu
      rcases hu with hu | hu
      · exact Or.inl ⟨u, hu⟩
      · exact Or.inr ⟨u, hu⟩
  | .star _, _ => ⟨fun _ => ⟨[], rfl⟩, fun _ => rfl⟩

theorem scanned_congr (w : List Nat) : ∀ a b : Re, Classes a → Classes b →
    (∀ v, a.accepts v = b.accepts v) → a.scanned w = b.scanned w := by
  induction w with
  | nil => intros; rfl
  | cons c w ih =>
    intro a b ha hb h
    have hd : ∀ v, (a.deriv c).accepts v = (b.deriv c).accepts v := fun v => by
      rw [← accepts_cons, ← accepts_cons, h]
    have hl : (a.deriv c).live = (b.deriv c).live := by
      apply Bool.eq_iff_iff.2
      rw [live_iff _ (classes_deriv c a ha), live_iff _ (classes_deriv c b hb)]
      simp only [hd]
    simp only [scanned, hl, ih _ _ (classes_deriv c a ha) (classes_deriv c b hb) hd]

theorem Lang.zero_mul' (a : Lang) : (0 : Lang) * a = 0 := by
  apply Lang.ext
  intro w
  constructor
  · rintro ⟨_, _, _, h, _⟩
    exact False.elim h
  · intro h
    exact False.elim h

theorem Lang.add_self (a : Lang) : a + a = a := by
  apply Lang.ext
  intro w
  exact ⟨fun h => h.elim id id, Or.inl⟩

theorem den_nothing : den nothing = 0 := by
  apply Lang.ext
  intro w
  constructor
  · intro h
    rw [mem_den, accepts_nothing] at h
    cases h
  · intro h
    exact False.elim h

theorem den_deriv_char (p : Nat → Bool) (c : Nat) :
    den ((char p).deriv c) = if p c = true then 1 else 0 := by
  simp only [deriv]
  split
  · exact den_empty
  · exact den_nothing

theorem den_deriv_alt (a b : Re) (c : Nat) :
    den ((alt a b).deriv c) = den (a.deriv c) + den (b.deriv c) := den_alt _ _

theorem den_deriv_seq (a b : Re) (c : Nat) (h : a.nullable = false) :
    den ((seq a b).deriv c) = den (a.deriv c) * den b := by
  simp only [deriv, h, Bool.false_eq_true, ↓reduceIte, den_seq]

theorem den_deriv_seq_char (p : Nat → Bool) (b : Re) (c : Nat) :
    den ((seq (char p) b).deriv c) = (if p c = true then 1 else 0) * den b := by
  rw [den_deriv_seq _ _ _ rfl, den_deriv_char]

theorem den_deriv_star_seq (a b : Re) (c : Nat) :
    den ((seq (star a) b).deriv c) = den (a.deriv c) * den (seq (star a) b) + den (b.deriv c) := by
  simp only [deriv, nullable, ↓reduceIte, den_alt, den_seq, Lang.mul_assoc']

theorem step_cons (r r' : Re) (c : Nat) (w : List Nat) (hd : den (r.deriv c) = den r')
    (hn : r.nullable = false) (hr : Classes r) (hr' : Classes r') (hl : ∃ v, r'.accepts v = true) :
    r.longest (c :: w) = (r'.longest w).map (· + 1) ∧ r.scanned (c :: w) = r'.scanned w + 1 := by
  constructor
  · rw [longest_cons_equiv r r' c w (fun v => by rw [accepts_cons]; exact accepts_of_den hd v)]
    cases r'.longest w <;> simp [hn]
  · have hlive : (r.deriv c).live = true := by
      rw [live_iff _ (classes_deriv c r hr)]
      obtain ⟨v, hv⟩ := hl
      exact ⟨v, (accepts_of_den hd v).trans hv⟩
    simp only [scanned, hlive, ↓reduceIte]
    rw [scanned_congr w _ _ (classes_deriv c r hr) hr' (accepts_of_den hd)]

theorem cons_congr (a b : Re) (c : Nat) (w : List Nat) (hd : den (a.deriv c) = den (b.deriv c))
    (hn : a.nullable = b.nullable) (ha : Classes a) (hb : Classes b) :
    a.longest (c :: w) = b.longest (c :: w) ∧ a.scanned (c :: w) = b.scanned (c :: w) := by
  constructor
  · simp only [longest, longest_of_den hd w, hn]
  · have hl : (a.deriv c).live = (b.deriv c).live := by
      apply Bool.eq_iff_iff.2
      rw [live_iff _ (classes_deriv c a ha), live_iff _ (classes_deriv c b hb)]
      simp only [accepts_of_den hd]
    simp only [scanned, hl,
      scanned_congr w _ _ (classes_deriv c a ha) (classes_deriv c b hb) (accepts_of_den hd)]

theorem dead_cons (r : Re) (c : Nat) (w : List Nat) (hd : den (r.deriv c) = 0)
    (hn : r.nullable = false) (hr : Classes r) :
    r.longest (c :: w) = none ∧ r.scanned (c :: w) = 0 := by
  have hz : ∀ v, (r.deriv c).accepts v = false := fun v => by
    rw [accepts_of_den (hd.trans den_nothing.symm), accepts_nothing]
  constructor
  · rw [longest_cons_of_none r c w (longest_of_dead _ hz w), hn]
    rfl
  · have hlive : (r.deriv c).live = false := by
      cases h : (r.deriv c).live
      · rfl
      · obtain ⟨v, hv⟩ := (live_iff _ (classes_deriv c r hr)).1 h
        rw [hz v] at hv
        cases hv
    simp only [scanned, hlive, Bool.false_eq_true, ↓reduceIte]

theorem nil_dead (r : Re) (hn : r.nullable = false) : r.longest [] = none ∧ r.scanned [] = 0 := by
  simp only [longest, hn, Bool.false_eq_true, ↓reduceIte, scanned, and_self]

end Proofs.Lexical.Re

namespace Proofs.Lexical.Strings

open Spec.Lexical Spec.Lexical.Re Proofs.Lexical.Re

theorem lit_one (s : String) (ch : Char) (h : s.toList = [ch]) : lit s = char (is ch) := by
  simp only [lit, h, List.map_cons, List.map_nil, seqs]

theorem lit_two (s : String) (a b : Char) (h : s.toList = [a, b]) :
    lit s = seq (char (is a)) (char (is b)) := by
  simp only [lit, h, List.map_cons, List.map_nil, seqs]

def any_byte : Re := char fun _ => true

def tail : Re := alt newline any_byte

def short_body (q : Nat) : Re := seq (star (stringitem q)) (char (· == q))

def long_item (q : Nat) : Re :=
  alt (longstringitem q) (alt (seq (char (· == q)) (longstringitem q))
    (seq (char (· == q)) (seq (char (· == q)) (longstringitem q))))

def long_body (q : Nat) : Re :=
  seq (star (long_item q)) (seq (char (· == q)) (seq (char (· == q)) (char (· == q))))

def long_one (q : Nat) : Re :=
  alt (seq (alt (longstringitem q) (seq (char (· == q)) (longstringitem q))) (long_body q))
    (seq (char (· == q)) (char (· == q)))

def long_two (q : Nat) : Re := alt (seq (longstringitem q) (long_body q)) (char (· == q))

def escaped (t : Re) : Re := seq tail t

def after_cr (t : Re) : Re := alt t (seq (char (is '\n')) t)

theorem newline_eq :
    newline = alt (seq (char (is '\r')) (char (is '\n'))) (alt (char (is '\r')) (char (is '\n'))) := by
  unfold newline
  rw [lit_two "\r\n" '\r' '\n' (by decide), lit_one "\r" '\r' (by decide),
    lit_one "\n" '\n' (by decide)]
  rfl

theorem stringitem_eq (q : Nat) :
    stringitem q = alt (stringchar q) (seq (char (is '\\')) tail) := by
  unfold stringitem stringescapeseq
  rw [lit_one "\\" '\\' (by decide)]
  rfl

theorem longstringitem_eq (q : Nat) : longstringitem q = alt (stringitem q) newline := rfl

theorem shortstring_eq (q : Nat) : shortstring q = seq (char (· == q)) (short_body q) := rfl

theorem longstring_eq (q : Nat) :
    longstring q = seq (char (· == q)) (seq (char (· == q)) (seq (char (· == q)) (long_body q))) :=
  rfl

theorem is_backslash (c : Nat) : is '\\' c = (c == 92) := rfl

theorem is_cr (c : Nat) : is '\r' c = (c == 13) := rfl

theorem is_lf (c : Nat) : is '\n' c = (c == 10) := rfl

theorem line_end_eq (c : Nat) : line_end c = (c == 10 || c == 13) := rfl

theorem beq_f {a b : Nat} (h : a ≠ b) : (a == b) = false := by simp [h]

theorem newline_nullable : newline.nullable = false := by rw [newline_eq]; rfl

theorem tail_nullable : tail.nullable = false := by
  simp only [tail, nullable, newline_nullable, any_byte, Bool.or_false]

theorem stringitem_nullable (q : Nat) : (stringitem q).nullable = false := by
  rw [stringitem_eq]; rfl

theorem longstringitem_nullable (q : Nat) : (longstringitem q).nullable = false := by
  simp only [longstringitem_eq, nullable, stringitem_nullable, newline_nullable, Bool.or_false]

theorem den_newline (c : Nat) :
    den (newline.deriv c) = (if (c == 13) = true then 1 else 0) * den (char (is '\n')) +
      ((if (c == 13) = true then 1 else 0) + (if (c == 10) = true then 1 else 0)) := by
  rw [newline_eq, den_deriv_alt, den_deriv_seq_char, den_deriv_alt, den_deriv_char, den_deriv_char,
    is_cr, is_lf]

theorem den_tail (c : Nat) : den (tail.deriv c) = den (newline.deriv c) + 1 := by
  rw [tail, den_deriv_alt, any_byte, den_deriv_char]
  rfl

theorem den_item (q c : Nat) :
    den ((stringitem q).deriv c) =
      (if (!(c == 92) && !(c == 10 || c == 13) && !(c == q)) = true then 1 else 0) +
      (if (c == 92) = true then 1 else 0) * den tail := by
  rw [stringitem_eq, den_deriv_alt, den_deriv_seq_char, stringchar, den_deriv_char, is_backslash]
  rfl

theorem den_long_item (q c : Nat) :
    den ((longstringitem q).deriv c) = den ((stringitem q).deriv c) + den (newline.deriv c) := by
  rw [longstringitem_eq, den_deriv_alt]

theorem den_quote (q c : Nat) : den ((char (· == q)).deriv c) = if (c == q) = true then 1 else 0 :=
  den_deriv_char _ _

end Proofs.Lexical.Strings
