import Proofs.Lexical.ReAlgebra

namespace Proofs.Lexical.NumberCanon

open Spec.Lexical Re Model

def jP (x : Nat) : Bool := x == 106 || x == 74

def eP (x : Nat) : Bool := x == 101 || x == 69

def sP (x : Nat) : Bool := x == 43 || x == 45

def dotP (x : Nat) : Bool := x == 46

theorem classes (c : Nat) (h : dec_digit c = true ∨ c = 95) :
    jP c = false ∧ eP c = false ∧ dotP c = false ∧ sP c = false := by
  rcases h with h | rfl
  · simp [dec_digit, between] at h
    simp [jP, eP, dotP, sP]
    scalar_tac
  · decide

theorem den_alts_lit2 (s1 s2 : String) (c1 c2 : Char) (h1 : ascii s1 = [c1.toNat])
    (h2 : ascii s2 = [c2.toNat]) :
    den (alts [lit s1, lit s2]) = den (char (fun x => is c1 x || is c2 x)) := by
  rw [show alts [lit s1, lit s2] = alt (lit s1) (lit s2) from rfl, den_alt, den_lit_char s1 c1 h1,
    den_lit_char s2 c2 h2, ← den_alt, den_char_or]

theorem den_JJ : den (alts [lit "j", lit "J"]) = den (char jP) :=
  den_alts_lit2 "j" "J" 'j' 'J' (by decide) (by decide)

theorem den_eE : den (alts [lit "e", lit "E"]) = den (char eP) :=
  den_alts_lit2 "e" "E" 'e' 'E' (by decide) (by decide)

theorem den_pm : den (alts [lit "+", lit "-"]) = den (char sP) :=
  den_alts_lit2 "+" "-" '+' '-' (by decide) (by decide)

theorem den_dot : den (lit ".") = den (char dotP) := den_lit_char "." '.' (by decide)

def Jq : Re := opt (alts [lit "j", lit "J"])

def Ex : Re := seq exponent Jq

def EJ : Re := alt Jq Ex

def Frac : Re := alt EJ (seq digitpart EJ)

def Tl : Re := alt Jq (alt (seq (lit ".") Frac) Ex)

def Dec : Re := seq digitpart Tl

def Dot : Re := seq (lit ".") (seq digitpart EJ)

def Pref : Re := alt bininteger (alt octinteger hexinteger)

def Canon : Re := alt Dec (alt Dot Pref)

theorem den_number_as_read_split :
    den number_as_read = den Canon + (den decinteger + den zerointeger) := by
  simp only [number_as_read, NUMBER, integer, floatnumber, imagnumber, Canon, Dec, Dot, Pref, Tl, Frac,
    EJ, Ex, Jq, alts, seqs, opt, den_alt, den_seq, den_empty]
  simp only [Lang.mul_add', Lang.add_mul', Lang.mul_one', Lang.one_mul', Lang.mul_assoc']
  abel

theorem digitpart_eq : digitpart = seq (char dec_digit) (G dec_digit) := rfl

theorem decint_digitpart (v : List Nat) (h : decinteger.accepts v = true) :
    digitpart.accepts v = true := by
  rw [show decinteger = seq nonzerodigit (G dec_digit) from rfl, accepts_seq] at h
  rw [digitpart_eq, accepts_seq]
  obtain ⟨u, x, rfl, hu, hx⟩ := h
  refine ⟨u, x, rfl, ?_, hx⟩
  rw [nonzerodigit, range, accepts_char] at hu
  rw [accepts_char]
  obtain ⟨c, rfl, hc⟩ := hu
  refine ⟨c, rfl, ?_⟩
  simp [between] at hc
  simp [dec_digit, between]
  scalar_tac

theorem star_mono' {a b : Lang} (h : ∀ u, a.mem u → b.mem u) (w : List Nat)
    (hw : (Lang.star a).mem w) : (Lang.star b).mem w := by
  obtain ⟨ws, rfl, hws⟩ := hw
  exact ⟨ws, rfl, fun u hu => h u (hws u hu)⟩

theorem star_append' {a : Lang} (x y : List Nat) (hx : (Lang.star a).mem x)
    (hy : (Lang.star a).mem y) : (Lang.star a).mem (x ++ y) := by
  obtain ⟨ws1, rfl, h1⟩ := hx
  obtain ⟨ws2, rfl, h2⟩ := hy
  exact ⟨ws1 ++ ws2, by simp, fun u hu => (List.mem_append.1 hu).elim (h1 u) (h2 u)⟩

theorem zero_digitpart (v : List Nat) (h : zerointeger.accepts v = true) :
    digitpart.accepts v = true := by
  have hz : ∀ u, (den (lit "0")).mem u → (den (char dec_digit)).mem u := by
    intro u hu
    have h0 : ascii "0" = [48] := by decide
    rw [mem_den, accepts_lit, beq_iff_eq, h0] at hu
    rw [mem_den, accepts_char]
    exact ⟨48, hu, rfl⟩
  rw [← mem_den] at h ⊢
  rw [show zerointeger = seq (seq (lit "0") (star (lit "0"))) (star (seq (opt (lit "_")) (lit "0")))
    from rfl, den_seq, den_seq, den_star, den_star, den_seq, den_opt] at h
  rw [digitpart_eq, den_seq, G, den_star, den_seq, den_opt]
  obtain ⟨zx, y, rfl, ⟨z, x, rfl, hzz, hx⟩, hy⟩ := h
  refine ⟨z, x ++ y, by simp, hz z hzz, star_append' x y (star_mono' ?_ x hx) (star_mono' ?_ y hy)⟩
  · intro u hu
    exact ⟨[], u, rfl, Or.inl rfl, hz u hu⟩
  · intro u hu
    obtain ⟨u1, u2, rfl, h1, h2⟩ := hu
    exact ⟨u1, u2, rfl, h1, hz u2 h2⟩

theorem digitpart_canon (v : List Nat) (h : digitpart.accepts v = true) : Canon.accepts v = true := by
  rw [Canon, accepts_alt, Dec, Bool.or_eq_true]
  left
  rw [accepts_seq]
  exact ⟨v, [], by simp, h, rfl⟩

theorem den_number_as_read : den number_as_read = den Canon := by
  rw [den_number_as_read_split]
  apply Lang.ext
  intro w
  constructor
  · rintro (h | h | h)
    · exact h
    · exact digitpart_canon w (decint_digitpart w h)
    · exact digitpart_canon w (zero_digitpart w h)
  · intro h
    exact Or.inl h

theorem longest_char_cons (p : Nat → Bool) (c : Nat) (w : List Nat) :
    (char p).longest (c :: w) = if p c then some 1 else none := by
  have h : den (seq (char p) empty) = den (char p) := by rw [den_seq, den_empty, Lang.mul_one']
  rw [← longest_of_den h, longest_seq_char_cons, longest_empty]
  cases p c <;> rfl

def jq (v : List Nat) : Nat := if jP (v.getD 0 0) then 1 else 0

theorem den_Jq : den Jq = den (alt empty (char jP)) := by
  rw [Jq, den_opt, den_JJ, den_alt, den_empty]

theorem longest_Jq (v : List Nat) : Jq.longest v = some (jq v) := by
  rw [longest_of_den den_Jq, longest_alt, longest_empty]
  cases v with
  | nil => rfl
  | cons c v =>
    rw [longest_char_cons]
    simp only [jq, List.getD_cons_zero]
    cases jP c <;> rfl

theorem accepts_Jq_cons (c : Nat) (v : List Nat) (h : jP c = false) : Jq.accepts (c :: v) = false := by
  rw [accepts_of_den den_Jq, accepts_alt, accepts_empty]
  have : (char jP).accepts (c :: v) = false := by
    have hc : den (seq (char jP) empty) = den (char jP) := by rw [den_seq, den_empty, Lang.mul_one']
    rw [← accepts_of_den hc, accepts_seq_char_cons, h, Bool.false_and]
  rw [this]
  rfl

theorem longest_digitpart_seq (b : Re) (hb : ∀ c v, (dec_digit c = true ∨ c = 95) → b.accepts (c :: v) = false)
    (v : List Nat) : (seq digitpart b).longest v =
      if dec_digit (v.getD 0 0) then (b.longest (v.drop (Model.run dec_digit v))).map (Model.run dec_digit v + ·)
      else none := by
  have h : den (seq digitpart b) = den (seq (char dec_digit) (seq (G dec_digit) b)) := by
    simp only [digitpart_eq, den_seq, Lang.mul_assoc']
  rw [longest_of_den h]
  cases v with
  | nil => rfl
  | cons c v =>
    rw [longest_seq_char_cons, longest_seq_run dec_digit rfl b hb]
    simp only [List.getD_cons_zero]
    cases hc : dec_digit c
    · rfl
    · simp only [↓reduceIte, Re.run_cons_pos dec_digit c v hc, List.drop_succ_cons]
      cases b.longest (v.drop (Model.run dec_digit v)) with
      | none => rfl
      | some n =>
        simp only [Option.map_some]
        exact congrArg some (by scalar_tac)

def r1 (u : List Nat) : Option Nat :=
  if dec_digit (u.getD 0 0) then some (Model.run dec_digit u + jq (u.drop (Model.run dec_digit u))) else none

def ex (v : List Nat) : Option Nat :=
  if eP (v.getD 0 0) then
    if sP (v.getD 1 0) then (r1 (v.drop 2)).map (· + 2) else (r1 (v.drop 1)).map (· + 1)
  else none

theorem hb_Jq (c : Nat) (v : List Nat) (h : dec_digit c = true ∨ c = 95) : Jq.accepts (c :: v) = false :=
  accepts_Jq_cons c v (classes c h).1

theorem longest_r1 (u : List Nat) : (seq digitpart Jq).longest u = r1 u := by
  rw [longest_digitpart_seq Jq hb_Jq, r1]
  split
  · rw [longest_Jq]
    rfl
  · rfl

theorem den_Ex : den Ex = den (seq (char eP) (alt (seq digitpart Jq) (seq (char sP) (seq digitpart Jq)))) := by
  simp only [Ex, exponent, seqs, den_seq, den_opt, den_alt, den_eE, den_pm, Lang.add_mul', Lang.one_mul',
    Lang.mul_assoc']

theorem longest_Ex (v : List Nat) : Ex.longest v = ex v := by
  rw [longest_of_den den_Ex]
  cases v with
  | nil => rfl
  | cons c v =>
    rw [longest_seq_char_cons, longest_alt, longest_r1]
    simp only [ex, List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero]
    cases hc : eP c
    · rfl
    · simp only [↓reduceIte]
      cases v with
      | nil => rfl
      | cons x y =>
        rw [longest_seq_char_cons, longest_r1]
        simp only [List.getD_cons_zero, List.drop_succ_cons, List.drop_zero]
        cases hx : sP x
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases r1 (x :: y) <;> rfl
        · have hr : r1 (x :: y) = none := by
            simp only [r1, List.getD_cons_zero]
            have : dec_digit x = false := by
              cases hd : dec_digit x
              · rfl
              · rw [(classes x (Or.inl hd)).2.2.2] at hx
                cases hx
            simp [this]
          simp only [hr, ↓reduceIte]
          cases r1 y <;> rfl

theorem ex_head (v : List Nat) (k : Nat) (h : ex v = some k) : eP (v.getD 0 0) = true := by
  unfold ex at h
  split at h
  · assumption
  · cases h

theorem jq_of_eP (v : List Nat) (h : eP (v.getD 0 0) = true) : jq v = 0 := by
  have : jP (v.getD 0 0) = false := by
    revert h
    generalize v.getD 0 0 = x
    intro h
    simp [eP] at h
    simp [jP]
    scalar_tac
  unfold jq
  rw [this]
  rfl

def ej (v : List Nat) : Nat :=
  match ex v with
  | some k => k
  | none => jq v

theorem longest_EJ (v : List Nat) : EJ.longest v = some (ej v) := by
  rw [EJ, longest_alt, longest_Jq, longest_Ex, ej]
  cases h : ex v with
  | none => rfl
  | some k =>
    rw [jq_of_eP v (ex_head v k h)]
    simp

theorem accepts_Ex_cons (c : Nat) (v : List Nat) (h : eP c = false) : Ex.accepts (c :: v) = false := by
  rw [accepts_of_den den_Ex, accepts_seq_char_cons, h, Bool.false_and]

theorem hb_EJ (c : Nat) (v : List Nat) (h : dec_digit c = true ∨ c = 95) : EJ.accepts (c :: v) = false := by
  rw [EJ, accepts_alt, hb_Jq c v h, accepts_Ex_cons c v (classes c h).2.1]
  rfl

def frac (v : List Nat) : Nat :=
  if dec_digit (v.getD 0 0) then Model.run dec_digit v + ej (v.drop (Model.run dec_digit v)) else ej v

theorem ej_of_digit (v : List Nat) (h : dec_digit (v.getD 0 0) = true) : ej v = 0 := by
  have hc := classes _ (Or.inl h)
  have hex : ex v = none := by
    unfold ex
    rw [hc.2.1]
    rfl
  unfold ej
  rw [hex]
  unfold jq
  rw [hc.1]
  rfl

theorem longest_Frac (v : List Nat) : Frac.longest v = some (frac v) := by
  rw [Frac, longest_alt, longest_EJ, longest_digitpart_seq EJ hb_EJ, longest_EJ, frac]
  cases hd : dec_digit (v.getD 0 0)
  · rfl
  · rw [ej_of_digit v hd]
    simp

def tl (v : List Nat) : Nat := if dotP (v.getD 0 0) then frac (v.drop 1) + 1 else ej v

theorem longest_Tl (v : List Nat) : Tl.longest v = some (tl v) := by
  have hd : den (seq (lit ".") Frac) = den (seq (char dotP) Frac) := by rw [den_seq, den_seq, den_dot]
  rw [Tl, longest_alt, longest_alt, longest_of_den hd, longest_Jq, longest_Ex]
  cases v with
  | nil => rfl
  | cons c v =>
    rw [longest_seq_char_cons, longest_Frac]
    simp only [tl, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero]
    cases hc : dotP c
    · simp only [Bool.false_eq_true, ↓reduceIte, ej]
      cases h : ex (c :: v) with
      | none => rfl
      | some k =>
        rw [jq_of_eP (c :: v) (ex_head (c :: v) k h)]
        simp
    · have hne : eP c = false := by
        simp [dotP] at hc
        simp [eP, hc]
      have hj : jP c = false := by
        simp [dotP] at hc
        simp [jP, hc]
      simp only [↓reduceIte, Option.map_some, ex, List.getD_cons_zero, hne, Bool.false_eq_true, jq, hj]
      simp

theorem hb_Tl (c : Nat) (v : List Nat) (h : dec_digit c = true ∨ c = 95) : Tl.accepts (c :: v) = false := by
  have hd : den (seq (lit ".") Frac) = den (seq (char dotP) Frac) := by rw [den_seq, den_seq, den_dot]
  rw [Tl, accepts_alt, accepts_alt, accepts_of_den hd, accepts_seq_char_cons, hb_Jq c v h,
    accepts_Ex_cons c v (classes c h).2.1, (classes c h).2.2.1]
  rfl

theorem longest_Dec (v : List Nat) : Dec.longest v =
    if dec_digit (v.getD 0 0) then some (Model.run dec_digit v + tl (v.drop (Model.run dec_digit v))) else none := by
  rw [Dec, longest_digitpart_seq Tl hb_Tl]
  split
  · rw [longest_Tl]
    rfl
  · rfl

theorem longest_Dot (v : List Nat) : Dot.longest v =
    if dotP (v.getD 0 0) ∧ dec_digit (v.getD 1 0) then
      some (Model.run dec_digit (v.drop 1) + ej ((v.drop 1).drop (Model.run dec_digit (v.drop 1))) + 1)
    else none := by
  have hd : den Dot = den (seq (char dotP) (seq digitpart EJ)) := by simp only [Dot, den_seq, den_dot]
  rw [longest_of_den hd]
  cases v with
  | nil => rfl
  | cons c v =>
    rw [longest_seq_char_cons, longest_digitpart_seq EJ hb_EJ]
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero]
    cases dotP c
    · simp
    · cases hd : dec_digit (v.getD 0 0)
      · simp
      · simp [longest_EJ]

end Proofs.Lexical.NumberCanon
