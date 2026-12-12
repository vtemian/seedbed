import Proofs.Lexical.NumberCanon

namespace Proofs.Lexical.NumberCanon

open Spec.Lexical Re Model

theorem den_char_ext {p q : Nat → Bool} (h : ∀ x, p x = q x) : den (char p) = den (char q) := by
  have : p = q := funext h
  rw [this]

theorem den_char_add (p q : Nat → Bool) :
    den (char p) + den (char q) = den (char (fun x => p x || q x)) := by
  rw [← den_alt, den_char_or]

theorem longest_seq_char_nil' (p : Nat → Bool) (r : Re) : (seq (char p) r).longest [] = none := rfl

def bP (x : Nat) : Bool := x == 98 || x == 66

def oP (x : Nat) : Bool := x == 111 || x == 79

def xP (x : Nat) : Bool := x == 120 || x == 88

def letterP (x : Nat) : Bool := bP x || oP x || xP x

theorem den_zero_lit : den (lit "0") = den (char (fun x => x == 48)) := den_lit_char "0" '0' (by decide)

theorem den_bindigit : den bindigit = den (char bin_digit) := by
  rw [bindigit, den_alts_lit2 "0" "1" '0' '1' (by decide) (by decide)]
  apply den_char_ext
  intro x
  apply Bool.eq_iff_iff.2
  simp only [is, bin_digit, between, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · subst h
      decide
    · subst h
      decide
  · intro h
    have h' : 48 ≤ x ∧ x ≤ 49 := by simpa using h
    have : x = 48 ∨ x = 49 := by scalar_tac
    simpa using this

theorem den_hexdigit : den hexdigit = den (char hex_digit) := by
  rw [show hexdigit = alt digit (alt (range 'a' 'f') (range 'A' 'F')) from rfl, den_alt, den_alt, digit,
    range, range, range, den_char_add, den_char_add]
  apply den_char_ext
  intro x
  simp only [hex_digit, Bool.or_assoc]

def pre (p : Nat → Bool) (v : List Nat) : Option Nat :=
  if p (v.getD 0 0) then some (Model.run p v)
  else if is '_' (v.getD 0 0) && p (v.getD 1 0) then some (Model.run p (v.drop 1) + 1) else none

def Body (p : Nat → Bool) : Re :=
  alt (seq (char p) (G p)) (seq (char (is '_')) (seq (char p) (G p)))

theorem longest_Body (p : Nat → Bool) (hp : p 95 = false) (hp0 : p 0 = false) (v : List Nat) :
    (Body p).longest v = pre p v := by
  have hs : ∀ u, (seq (char p) (G p)).longest u =
      if p (u.getD 0 0) then some (Model.run p u) else none := by
    intro u
    cases u with
    | nil => simp [longest_seq_char_nil', hp0]
    | cons c u =>
      rw [longest_seq_char_cons, longest_G p hp]
      simp only [List.getD_cons_zero]
      cases hc : p c
      · rfl
      · simp only [↓reduceIte, Option.map_some, Re.run_cons_pos p c u hc]
  rw [Body, longest_alt, hs]
  cases v with
  | nil => simp [longest_seq_char_nil', pre, hp0]
  | cons c v =>
    rw [longest_seq_char_cons, hs]
    simp only [pre, List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero]
    cases hc : p c
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hu : is '_' c
      · rfl
      · cases hv : p (v.getD 0 0)
        · simp
        · simp
    · have h95 : is '_' c = false := by
        cases hu : is '_' c
        · rfl
        · have : c = 95 := by simpa [is] using hu
          rw [this, hp] at hc
          cases hc
      simp [h95]

theorem den_plus_body (P : Re) (p : Nat → Bool) (hP : den P = den (char p)) :
    den (plus (seqs [opt (lit "_"), P])) = den (Body p) := by
  simp only [plus, seqs, Body, G, den_seq, den_star, den_opt, den_alt, hP, den_underscore]
  simp only [Lang.add_mul', Lang.one_mul', Lang.mul_assoc']

def radixP (letter : Nat → Bool) (p : Nat → Bool) : Re :=
  seq (char (fun x => x == 48)) (seq (char letter) (Body p))

theorem den_bininteger : den bininteger = den (radixP bP bin_digit) := by
  rw [show bininteger = seq (lit "0") (seq (alts [lit "b", lit "B"]) (plus (seqs [opt (lit "_"), bindigit])))
    from rfl, den_seq, den_seq, den_plus_body bindigit bin_digit den_bindigit, den_zero_lit,
    den_alts_lit2 "b" "B" 'b' 'B' (by decide) (by decide), radixP, den_seq, den_seq]
  rfl

theorem den_octinteger : den octinteger = den (radixP oP oct_digit) := by
  rw [show octinteger = seq (lit "0") (seq (alts [lit "o", lit "O"]) (plus (seqs [opt (lit "_"), octdigit])))
    from rfl, den_seq, den_seq, den_plus_body octdigit oct_digit rfl, den_zero_lit,
    den_alts_lit2 "o" "O" 'o' 'O' (by decide) (by decide), radixP, den_seq, den_seq]
  rfl

theorem den_hexinteger : den hexinteger = den (radixP xP hex_digit) := by
  rw [show hexinteger = seq (lit "0") (seq (alts [lit "x", lit "X"]) (plus (seqs [opt (lit "_"), hexdigit])))
    from rfl, den_seq, den_seq, den_plus_body hexdigit hex_digit den_hexdigit, den_zero_lit,
    den_alts_lit2 "x" "X" 'x' 'X' (by decide) (by decide), radixP, den_seq, den_seq]
  rfl

theorem longest_radixP (letter p : Nat → Bool) (hp : p 95 = false) (hp0 : p 0 = false) (w : List Nat) :
    (radixP letter p).longest w =
      if w.getD 0 0 = 48 ∧ letter (w.getD 1 0) = true then (pre p (w.drop 2)).map (· + 2) else none := by
  match w with
  | [] => rfl
  | [c] =>
    rw [radixP, longest_seq_char_cons, longest_seq_char_nil']
    simp [pre, hp0, is]
  | c :: r :: v =>
    rw [radixP, longest_seq_char_cons, longest_seq_char_cons, longest_Body p hp hp0]
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero, beq_iff_eq]
    by_cases hc : c = 48
    · by_cases hr : letter r = true
      · simp only [hc, hr, ↓reduceIte, and_self, Option.map_map]
        cases pre p v <;> rfl
      · simp [hc, hr]
    · simp [hc]

theorem hp_bin : bin_digit 95 = false := rfl

theorem hp_oct : oct_digit 95 = false := rfl

theorem hp_hex : hex_digit 95 = false := rfl

theorem longest_Pref (w : List Nat) : Pref.longest w =
    if w.getD 0 0 = 48 then
      (if bP (w.getD 1 0) then (pre bin_digit (w.drop 2)).map (· + 2)
       else if oP (w.getD 1 0) then (pre oct_digit (w.drop 2)).map (· + 2)
       else if xP (w.getD 1 0) then (pre hex_digit (w.drop 2)).map (· + 2) else none)
    else none := by
  rw [Pref, longest_alt, longest_alt, longest_of_den den_bininteger, longest_of_den den_octinteger,
    longest_of_den den_hexinteger, longest_radixP _ _ hp_bin rfl, longest_radixP _ _ hp_oct rfl,
    longest_radixP _ _ hp_hex rfl]
  generalize w.getD 1 0 = r
  generalize w.getD 0 0 = c0
  generalize w.drop 2 = v
  by_cases h0 : c0 = 48
  · simp only [h0, true_and, ↓reduceIte]
    cases hb : bP r
    · cases ho : oP r
      · cases hx : xP r
        · rfl
        · simp
      · have hx : xP r = false := by
          simp [oP] at ho
          rcases ho with rfl | rfl <;> rfl
        simp [hx]
        cases pre oct_digit v <;> rfl
    · have ho : oP r = false := by
        simp [bP] at hb
        rcases hb with rfl | rfl <;> rfl
      have hx : xP r = false := by
        simp [bP] at hb
        rcases hb with rfl | rfl <;> rfl
      simp [ho, hx]
      cases pre bin_digit v <;> rfl
  · simp [h0]

def basePrefixR : Re := seq (char (fun x => x == 48)) (seq (char letterP) (alt empty (char (is '_'))))

theorem den_base_prefix : den base_prefix = den basePrefixR := by
  have hl : den (alts [lit "b", lit "B", lit "o", lit "O", lit "x", lit "X"]) = den (char letterP) := by
    simp only [alts, den_alt, den_lit_char "b" 'b' (by decide), den_lit_char "B" 'B' (by decide),
      den_lit_char "o" 'o' (by decide), den_lit_char "O" 'O' (by decide), den_lit_char "x" 'x' (by decide),
      den_lit_char "X" 'X' (by decide), den_char_add]
    apply den_char_ext
    intro x
    simp only [letterP, bP, oP, xP, is, Bool.or_assoc]
    rfl
  rw [show base_prefix = seq (lit "0") (seq (alts [lit "b", lit "B", lit "o", lit "O", lit "x", lit "X"])
    (opt (lit "_"))) from rfl, den_seq, den_seq, hl, den_zero_lit, den_opt, basePrefixR, den_seq, den_seq,
    den_alt, den_empty, den_underscore]

def basePrefixLen (w : List Nat) : Option Nat :=
  if w.getD 0 0 = 48 ∧ letterP (w.getD 1 0) = true then
    some (if is '_' (w.getD 2 0) then 3 else 2)
  else none

theorem longest_base_prefix (w : List Nat) : base_prefix.longest w = basePrefixLen w := by
  rw [longest_of_den den_base_prefix, basePrefixR]
  match w with
  | [] => rfl
  | [c] =>
    rw [longest_seq_char_cons, longest_seq_char_nil']
    have hl : letterP 0 = false := rfl
    simp [basePrefixLen, hl]
  | c :: r :: v =>
    rw [longest_seq_char_cons, longest_seq_char_cons, longest_alt, longest_empty]
    simp only [basePrefixLen, List.getD_cons_zero, List.getD_cons_succ, beq_iff_eq]
    by_cases hc : c = 48
    · by_cases hr : letterP r = true
      · simp only [hc, hr, ↓reduceIte, and_self]
        cases v with
        | nil => rfl
        | cons d v =>
          rw [longest_char_cons]
          simp only [List.getD_cons_zero]
          cases is '_' d <;> rfl
      · simp [hc, hr]
    · simp [hc]

end Proofs.Lexical.NumberCanon
