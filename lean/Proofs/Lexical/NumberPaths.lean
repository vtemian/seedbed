import Proofs.Lexical.NumberFacts

namespace Proofs.Lexical.NumberCanon

open Spec.Lexical Re Model

def ESe : Re := seq (char eP) (char sP)

def EST : Re := alt ESe (seq (char dotP) (alt ESe (seq digitpart ESe)))

def ESr : Re := alt (seq digitpart EST) (seq (char dotP) (seq digitpart ESe))

theorem den_exponent_sign : den exponent_sign = den ESr := by
  rw [exponent_sign]
  simp only [seqs, den_seq]
  rw [den_eE, den_pm]
  simp only [alts, den_alt, den_seq, den_opt, den_dot, ESr, EST, ESe]
  simp only [Lang.mul_add', Lang.add_mul', Lang.mul_one', Lang.mul_assoc']
  abel

theorem longest_ESe (x : List Nat) : ESe.longest x = es2 x := by
  cases x with
  | nil => rfl
  | cons c y =>
    rw [ESe, longest_seq_char_cons]
    cases y with
    | nil =>
      show (if eP c = true then ((char sP).longest []).map (· + 1) else none) =
        (if (eP c && sP 0) = true then some 2 else none)
      cases eP c <;> rfl
    | cons d z =>
      show (if eP c = true then ((char sP).longest (d :: z)).map (· + 1) else none) =
        (if (eP c && sP d) = true then some 2 else none)
      rw [longest_char_cons]
      cases eP c <;> cases sP d <;> rfl

theorem hb_ESe (c : Nat) (v : List Nat) (h : dec_digit c = true ∨ c = 95) : ESe.accepts (c :: v) = false := by
  rw [ESe, accepts_seq_char_cons, (classes c h).2.1]
  rfl

theorem hb_EST (c : Nat) (v : List Nat) (h : dec_digit c = true ∨ c = 95) : EST.accepts (c :: v) = false := by
  rw [EST, accepts_alt, hb_ESe c v h, accepts_seq_char_cons, (classes c h).2.2.1]
  rfl

theorem longest_ES2 (y : List Nat) : (alt ESe (seq digitpart ESe)).longest y =
    if dec_digit (y.getD 0 0) then (es2 (y.drop (Model.run dec_digit y))).map (Model.run dec_digit y + ·)
    else es2 y := by
  rw [longest_alt, longest_ESe, longest_digitpart_seq ESe hb_ESe, longest_ESe]
  cases h : dec_digit (y.getD 0 0)
  · cases es2 y <;> rfl
  · have hn : es2 y = none := by
      unfold es2
      rw [(classes _ (Or.inl h)).2.1]
      rfl
    rw [hn]

theorem longest_EST_nodot (x : List Nat) (h : dotP (x.getD 0 0) = false) : EST.longest x = es2 x := by
  have hn : (seq (char dotP) (alt ESe (seq digitpart ESe))).longest x = none := by
    cases x with
    | nil => rfl
    | cons c y =>
      rw [longest_seq_char_cons, show dotP c = false from h]
      rfl
  rw [EST, longest_alt, longest_ESe, hn]
  cases es2 x <;> rfl

theorem longest_EST_dot (y : List Nat) :
    EST.longest (46 :: y) = ((alt ESe (seq digitpart ESe)).longest y).map (· + 1) := by
  have hn : ESe.longest (46 :: y) = none := by
    rw [longest_ESe]
    rfl
  rw [EST, longest_alt, hn, longest_seq_char_cons]
  cases (alt ESe (seq digitpart ESe)).longest y <;> rfl

theorem es_dec (w : List Nat) (hd : dec_digit (w.getD 0 0) = true) :
    exponent_sign.longest w =
      (EST.longest (w.drop (Model.run dec_digit w))).map (Model.run dec_digit w + ·) := by
  have hn : (seq (char dotP) (seq digitpart ESe)).longest w = none := by
    cases w with
    | nil => rfl
    | cons c y =>
      rw [longest_seq_char_cons, (classes c (Or.inl hd)).2.2.1]
      rfl
  rw [longest_of_den den_exponent_sign, ESr, longest_alt, longest_digitpart_seq EST hb_EST, hn]
  simp only [hd, ↓reduceIte]
  cases EST.longest (w.drop (Model.run dec_digit w)) <;> rfl

theorem es_dot (v : List Nat) (hd : dec_digit (v.getD 0 0) = true) :
    exponent_sign.longest (46 :: v) =
      ((es2 (v.drop (Model.run dec_digit v))).map (Model.run dec_digit v + ·)).map (· + 1) := by
  have h0 : dec_digit ((46 :: v).getD 0 0) = false := rfl
  rw [longest_of_den den_exponent_sign, ESr, longest_alt, longest_digitpart_seq EST hb_EST, h0,
    longest_seq_char_cons, longest_digitpart_seq ESe hb_ESe, longest_ESe, hd]
  rfl

theorem nar_dec (w : List Nat) (hd : dec_digit (w.getD 0 0) = true) (hp : Pref.longest w = none) :
    number_as_read.longest w = some (Model.run dec_digit w + tl (w.drop (Model.run dec_digit w))) := by
  have hdot : Dot.longest w = none := by
    rw [longest_Dot]
    split
    · next h => exact absurd h.1 (by rw [(classes _ (Or.inl hd)).2.2.1]; decide)
    · rfl
  rw [longest_of_den den_number_as_read, Canon, longest_alt, longest_alt, longest_Dec, hdot, hp]
  simp only [hd, ↓reduceIte]

theorem nar_dot (v : List Nat) (hd : dec_digit (v.getD 0 0) = true) :
    number_as_read.longest (46 :: v) =
      some (Model.run dec_digit v + ej (v.drop (Model.run dec_digit v)) + 1) := by
  have hDec : Dec.longest (46 :: v) = none := by
    rw [longest_Dec]
    rfl
  have hP : Pref.longest (46 :: v) = none := by
    rw [longest_Pref]
    rfl
  have hDot : Dot.longest (46 :: v) =
      some (Model.run dec_digit v + ej (v.drop (Model.run dec_digit v)) + 1) := by
    rw [longest_Dot]
    split
    · rfl
    · next h => exact absurd ⟨rfl, hd⟩ h
  rw [longest_of_den den_number_as_read, Canon, longest_alt, longest_alt, hDec, hDot, hP]

theorem any_getD (w : List Nat) (n : Nat) (f : Nat → Bool) (h0 : f 0 = false) :
    w[n]?.any f = f (w.getD n 0) := by
  rw [List.getD_eq_getElem?_getD]
  cases w[n]? with
  | none => exact h0.symm
  | some a => rfl

theorem oneOf_eq (x : Nat) : oneOf ".eEjJ" x = float_tail x := by
  have hl : ".eEjJ".toList = ['.', 'e', 'E', 'j', 'J'] := by decide
  unfold oneOf float_tail
  rw [hl]
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc]

theorem lz_eq (w : List Nat) (n : Nat) :
    leading_zeros w n = if NUMBER.accepts (w.take n) || float_tail (w.getD n 0) then none else some 0 := by
  unfold leading_zeros
  rw [any_getD w n (oneOf ".eEjJ") (by decide), oneOf_eq]

theorem ubd_eq (w : List Nat) (n : Nat) :
    underscore_between_digits w n = if is '_' (w.getD n 0) then some n else none := by
  unfold underscore_between_digits
  rw [any_getD w n (is '_') (by decide)]

theorem getD_mem_take : ∀ (w : List Nat) (n p : Nat), p < n → p < w.length → w.getD p 0 ∈ w.take n
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, _ + 1, 0, _, _ => List.mem_cons.2 (Or.inl rfl)
  | c :: w, n + 1, p + 1, h1, h2 =>
    List.mem_cons_of_mem c (getD_mem_take w n p (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2))

theorem bad_of_ft (x : Nat) (h : float_tail x = true) : bad x := by
  rintro (h' | rfl)
  · simp [dec_digit, between] at h'
    simp [float_tail, is] at h
    scalar_tac
  · exact absurd h (by decide)

theorem lz_none_bad (w : List Nat) (n p : Nat) (hN : number_as_read.longest w = some n) (hp : p < n)
    (hb : bad (w.getD p 0)) : leading_zeros w n = none := by
  obtain ⟨hn, hacc, _⟩ := (longest_eq_some _ _ _).1 hN
  have hNum := num_of_bad _ hacc ⟨_, getD_mem_take w n p hp (by scalar_tac), hb⟩
  rw [lz_eq, hNum]
  rfl

theorem lz_none_le (w : List Nat) (n p : Nat) (hN : number_as_read.longest w = some n) (hp : p ≤ n)
    (hc : float_tail (w.getD p 0) = true) : leading_zeros w n = none := by
  rcases Nat.lt_or_eq_of_le hp with h | rfl
  · exact lz_none_bad w n p hN h (bad_of_ft _ hc)
  · rw [lz_eq, hc, Bool.or_true]
    rfl

theorem ft_false (t : Nat) (h : float_tail t = false) : eP t = false ∧ jP t = false ∧ dotP t = false := by
  simp [float_tail, is] at h
  refine ⟨?_, ?_, ?_⟩ <;> simp [eP, jP, dotP] <;> scalar_tac

theorem ej_zero (x : List Nat) (he : eP (x.getD 0 0) = false) (hj : jP (x.getD 0 0) = false) : ej x = 0 := by
  have hx : ex x = none := by
    unfold ex
    rw [he]
    rfl
  unfold ej
  rw [hx]
  unfold jq
  rw [hj]
  rfl

theorem tl_nodot (x : List Nat) (h : dotP (x.getD 0 0) = false) : tl x = ej x := by
  unfold tl
  rw [h]
  rfl

theorem frac_dig (y : List Nat) (h : dec_digit (y.getD 0 0) = true) :
    frac y = Model.run dec_digit y + ej (y.drop (Model.run dec_digit y)) := by
  unfold frac
  rw [h]
  rfl

theorem frac_nodig (y : List Nat) (h : dec_digit (y.getD 0 0) = false) : frac y = ej y := by
  unfold frac
  rw [h]
  rfl

theorem run_stop (p : Nat → Bool) (hp0 : p 0 = false) (hp95 : p 95 = false) : ∀ w : List Nat,
    p ((w.drop (Model.run p w)).getD 0 0) = false ∧
      (is '_' ((w.drop (Model.run p w)).getD 0 0) = true → p ((w.drop (Model.run p w)).getD 1 0) = false)
  | [] => ⟨hp0, fun h => by simp [is] at h⟩
  | [c] => by
    by_cases h : p c = true
    · have hr : Model.run p [c] = 1 := by simp [Model.run, h]
      rw [hr]
      exact ⟨hp0, fun h => by simp [is] at h⟩
    · have hr : Model.run p [c] = 0 := by simp [Model.run, h]
      rw [hr]
      exact ⟨by simpa using h, fun _ => hp0⟩
  | c :: d :: w => by
    by_cases h : p c = true
    · have hr : Model.run p (c :: d :: w) = Model.run p (d :: w) + 1 := by simp [Model.run, h]
      rw [hr]
      exact run_stop p hp0 hp95 (d :: w)
    · by_cases h2 : (is '_' c && p d) = true
      · have hr : Model.run p (c :: d :: w) = Model.run p w + 2 := by simp [Model.run, h, h2]
        rw [hr]
        exact run_stop p hp0 hp95 w
      · have hr : Model.run p (c :: d :: w) = 0 := by simp [Model.run, h, h2]
        rw [hr]
        refine ⟨by simpa using h, fun hu => ?_⟩
        have hu' : is '_' c = true := hu
        simpa [hu'] using h2

theorem dp_take (c : Nat) (v : List Nat) (hd : dec_digit c = true) :
    digitpart.accepts ((c :: v).take (Model.run dec_digit v + 1)) = true := by
  rw [digitpart_eq, List.take_succ_cons, accepts_seq_char_cons, hd]
  exact ((longest_eq_some _ _ _).1 (longest_G dec_digit rfl v)).2.1

theorem getD_drop0 (w : List Nat) (a : Nat) : (w.drop a).getD 0 0 = w.getD a 0 := by
  simp

theorem dd2 (w : List Nat) (a b k : Nat) (h : a + b = k) : (w.drop a).drop b = w.drop k :=
  (List.drop_drop ..).trans (congrArg (fun k => w.drop k) (by scalar_tac))

theorem map_add_eq (o : Option Nat) (f g : Nat → Nat) (h : ∀ k, f k = g k) : o.map f = o.map g := by
  cases o with
  | none => rfl
  | some k => exact congrArg some (h k)

end Proofs.Lexical.NumberCanon
