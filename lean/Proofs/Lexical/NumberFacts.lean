import Proofs.Lexical.NumberSteps

namespace Proofs.Lexical.NumberCanon

open Spec.Lexical Re Model

def AllL (P : Nat → Prop) (L : Lang) : Prop := ∀ w, L.mem w → ∀ x ∈ w, P x

def SomeL (P : Nat → Prop) (L : Lang) : Prop := ∀ w, L.mem w → ∃ x ∈ w, P x

theorem all_mul {P : Nat → Prop} {a b : Lang} (ha : AllL P a) (hb : AllL P b) : AllL P (a * b) := by
  rintro w ⟨u, v, rfl, hu, hv⟩ x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact ha u hu x hx
  · exact hb v hv x hx

theorem all_add {P : Nat → Prop} {a b : Lang} (ha : AllL P a) (hb : AllL P b) : AllL P (a + b) := by
  rintro w (h | h) x hx
  · exact ha w h x hx
  · exact hb w h x hx

theorem all_one {P : Nat → Prop} : AllL P 1 := by
  rintro w rfl x hx
  cases hx

theorem all_star {P : Nat → Prop} {a : Lang} (ha : AllL P a) : AllL P (Lang.star a) := by
  rintro w ⟨ws, rfl, h⟩ x hx
  obtain ⟨u, hu, hxu⟩ := List.mem_flatten.1 hx
  exact ha u (h u hu) x hxu

theorem all_char {P : Nat → Prop} (p : Nat → Bool) (h : ∀ x, p x = true → P x) : AllL P (den (char p)) := by
  intro w hw x hx
  rw [mem_den, accepts_char] at hw
  obtain ⟨c, rfl, hc⟩ := hw
  simp only [List.mem_singleton] at hx
  subst hx
  exact h x hc

theorem some_mul_l {P : Nat → Prop} {a b : Lang} (ha : SomeL P a) : SomeL P (a * b) := by
  rintro w ⟨u, v, rfl, hu, _⟩
  obtain ⟨x, hx, hp⟩ := ha u hu
  exact ⟨x, List.mem_append_left _ hx, hp⟩

theorem some_mul_r {P : Nat → Prop} {a b : Lang} (hb : SomeL P b) : SomeL P (a * b) := by
  rintro w ⟨u, v, rfl, _, hv⟩
  obtain ⟨x, hx, hp⟩ := hb v hv
  exact ⟨x, List.mem_append_right _ hx, hp⟩

theorem some_add {P : Nat → Prop} {a b : Lang} (ha : SomeL P a) (hb : SomeL P b) : SomeL P (a + b) := by
  rintro w (h | h)
  · exact ha w h
  · exact hb w h

theorem some_char {P : Nat → Prop} (p : Nat → Bool) (h : ∀ x, p x = true → P x) : SomeL P (den (char p)) := by
  intro w hw
  rw [mem_den, accepts_char] at hw
  obtain ⟨c, rfl, hc⟩ := hw
  exact ⟨c, by simp, h c hc⟩

def good (x : Nat) : Prop := dec_digit x = true ∨ x = 95

def bad (x : Nat) : Prop := ¬ good x

theorem all_dp : AllL good (den digitpart) := by
  rw [digitpart_eq, den_seq, G, den_star, den_seq, den_opt, den_underscore]
  exact all_mul (all_char _ (fun x h => Or.inl h))
    (all_star (all_mul (all_add all_one (all_char _ (fun x h => Or.inr (by simpa [is] using h))))
      (all_char _ (fun x h => Or.inl h))))

def zp (x : Nat) : Prop := x = 48 ∨ x = 95

theorem zerointeger_eq :
    zerointeger = seq (seq (lit "0") (star (lit "0"))) (star (seq (opt (lit "_")) (lit "0"))) := rfl

theorem all_zero : AllL zp (den zerointeger) := by
  rw [zerointeger_eq, den_seq, den_seq, den_star, den_star, den_seq, den_opt, den_zero_lit, den_underscore]
  have hz : AllL zp (den (char (fun x => x == 48))) := all_char _ (fun x h => Or.inl (by simpa using h))
  have hu : AllL zp (den (char (is '_'))) := all_char _ (fun x h => Or.inr (by simpa [is] using h))
  exact all_mul (all_mul hz (all_star hz)) (all_star (all_mul (all_add all_one hu) hz))

theorem bad_of (x : Nat) (h : dec_digit x = false) (h95 : x ≠ 95) : bad x := by
  rintro (h' | h')
  · rw [h] at h'
    cases h'
  · exact h95 h'

theorem dd_of_eq (x : Nat) (h : x = 46 ∨ x = 101 ∨ x = 69 ∨ x = 106 ∨ x = 74) : bad x := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> exact bad_of _ rfl (by decide)

theorem some_dot : SomeL bad (den (lit ".")) := by
  rw [den_dot]
  exact some_char _ (fun x hx => dd_of_eq x (Or.inl (by simpa [dotP] using hx)))

theorem some_exponent : SomeL bad (den exponent) := by
  rw [show exponent = seq (alts [lit "e", lit "E"]) (seq (opt (alts [lit "+", lit "-"])) digitpart) from rfl,
    den_seq, den_eE]
  refine some_mul_l (some_char _ (fun x hx => dd_of_eq x ?_))
  simp only [eP, Bool.or_eq_true, beq_iff_eq] at hx
  rcases hx with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

theorem some_float : SomeL bad (den floatnumber) := by
  rw [show floatnumber = alt (seq digitpart (seq (lit ".") (seq (opt digitpart) (opt exponent))))
    (alt (seq (lit ".") (seq digitpart (opt exponent))) (seq digitpart exponent)) from rfl]
  simp only [den_alt, den_seq]
  exact some_add (some_mul_r (some_mul_l some_dot))
    (some_add (some_mul_l some_dot) (some_mul_r some_exponent))

theorem some_imag : SomeL bad (den imagnumber) := by
  rw [show imagnumber = seq (alt floatnumber digitpart) (alts [lit "j", lit "J"]) from rfl, den_seq, den_JJ]
  refine some_mul_r (some_char _ (fun x hx => dd_of_eq x ?_))
  simp only [jP, Bool.or_eq_true, beq_iff_eq] at hx
  rcases hx with h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

theorem number_as_read_eq : number_as_read = alt NUMBER digitpart := rfl

theorem NUMBER_eq : NUMBER = alt (alt decinteger (alt bininteger (alt octinteger (alt hexinteger zerointeger))))
    (alt floatnumber imagnumber) := rfl

theorem num_of_bad (u : List Nat) (hL : number_as_read.accepts u = true) (hb : ∃ x ∈ u, bad x) :
    NUMBER.accepts u = true := by
  rw [number_as_read_eq, accepts_alt, Bool.or_eq_true] at hL
  rcases hL with h | h
  · exact h
  · obtain ⟨x, hx, hbx⟩ := hb
    exact absurd (all_dp u h x hx) hbx

theorem dec_number (u : List Nat) (h : digitpart.accepts u = true) (h0 : u.getD 0 0 ≠ 48) :
    NUMBER.accepts u = true := by
  have hd : decinteger.accepts u = true := by
    rw [digitpart_eq] at h
    rw [show decinteger = seq (char (between '1' '9')) (G dec_digit) from rfl]
    cases u with
    | nil => simp [accepts_nil, nullable] at h
    | cons c v =>
      rw [accepts_seq_char_cons, Bool.and_eq_true] at h ⊢
      refine ⟨?_, h.2⟩
      have h1 := h.1
      simp only [List.getD_cons_zero] at h0
      simp [dec_digit, between] at h1
      simp [between]
      scalar_tac
  rw [NUMBER_eq, accepts_alt, accepts_alt, hd]
  rfl

theorem star_mono_on {a b : Lang} (P : Nat → Prop) (h : ∀ u, a.mem u → (∀ y ∈ u, P y) → b.mem u)
    (w : List Nat) (hw : (Lang.star a).mem w) (hP : ∀ y ∈ w, P y) : (Lang.star b).mem w := by
  obtain ⟨ws, rfl, hws⟩ := hw
  exact ⟨ws, rfl, fun u hu => h u (hws u hu) (fun y hy => hP y (List.mem_flatten.2 ⟨u, hu, hy⟩))⟩

theorem dz (u : List Nat) (hu : (den (char dec_digit)).mem u) (hP : ∀ y ∈ u, zp y) :
    (den (char (fun x => x == 48))).mem u := by
  rw [mem_den, accepts_char] at hu
  obtain ⟨c, rfl, hc⟩ := hu
  rw [mem_den, accepts_char]
  refine ⟨c, rfl, ?_⟩
  rcases hP c (by simp) with h | h
  · simp [h]
  · subst h
    cases hc

theorem zero_number (u : List Nat) (h : digitpart.accepts u = true) (hz : ∀ x ∈ u, zp x) :
    NUMBER.accepts u = true := by
  have h0 : zerointeger.accepts u = true := by
    rw [← mem_den] at h ⊢
    rw [digitpart_eq, den_seq, G, den_star, den_seq, den_opt] at h
    rw [zerointeger_eq, den_seq, den_seq, den_star, den_star, den_seq, den_opt, den_zero_lit]
    obtain ⟨d, x, rfl, hd, hx⟩ := h
    have hzd : ∀ y ∈ d, zp y := fun y hy => hz y (List.mem_append_left _ hy)
    have hzx : ∀ y ∈ x, zp y := fun y hy => hz y (List.mem_append_right _ hy)
    refine ⟨d ++ [], x, by simp, ⟨d, [], rfl, dz d hd hzd, ⟨[], rfl, fun _ h => nomatch h⟩⟩, ?_⟩
    refine star_mono_on zp ?_ x hx hzx
    rintro u ⟨u1, u2, rfl, h1, h2⟩ hu
    exact ⟨u1, u2, rfl, h1, dz u2 h2 (fun y hy => hu y (List.mem_append_right _ hy))⟩
  rw [NUMBER_eq, accepts_alt, accepts_alt, accepts_alt, accepts_alt, accepts_alt, accepts_alt, h0]
  simp

theorem good_not_letter (x : Nat) (h : good x) : bP x = false ∧ oP x = false ∧ xP x = false := by
  rcases h with h | rfl
  · simp [dec_digit, between] at h
    simp [bP, oP, xP]
    scalar_tac
  · decide

theorem radixP_cons (letter p : Nat → Bool) (d : Nat) (v : List Nat) (hd : letter d = false) :
    (radixP letter p).accepts (48 :: d :: v) = false := by
  rw [radixP, accepts_seq_char_cons, accepts_seq_char_cons, hd]
  simp

theorem lz_not_number (u : List Nat) (hall : ∀ x ∈ u, good x) (h0 : u.getD 0 0 = 48)
    (hnz : ∃ x ∈ u, ¬ zp x) : NUMBER.accepts u = false := by
  obtain ⟨x, hx, hzx⟩ := hnz
  match u, hall, h0, hx with
  | [], _, _, hx => cases hx
  | [c], _, h0, hx =>
    simp only [List.getD_cons_zero] at h0
    simp only [List.mem_singleton] at hx
    subst hx
    exact absurd (Or.inl h0) hzx
  | c :: d :: v, hall, h0, hx' =>
    simp only [List.getD_cons_zero] at h0
    subst h0
    have hgd := good_not_letter d (hall d (by simp))
    have hdec : decinteger.accepts (48 :: d :: v) = false := by
      rw [show decinteger = seq (char (between '1' '9')) (G dec_digit) from rfl, accepts_seq_char_cons]
      rfl
    have hz : zerointeger.accepts (48 :: d :: v) = false := by
      cases hzz : zerointeger.accepts (48 :: d :: v)
      · rfl
      · exact absurd (all_zero _ hzz x hx') hzx
    have hf : floatnumber.accepts (48 :: d :: v) = false := by
      cases hff : floatnumber.accepts (48 :: d :: v)
      · rfl
      · obtain ⟨y, hy, hby⟩ := some_float _ hff
        exact absurd (hall y hy) hby
    have hi : imagnumber.accepts (48 :: d :: v) = false := by
      cases hii : imagnumber.accepts (48 :: d :: v)
      · rfl
      · obtain ⟨y, hy, hby⟩ := some_imag _ hii
        exact absurd (hall y hy) hby
    rw [NUMBER_eq]
    simp only [accepts_alt, hdec, hz, hf, hi, accepts_of_den den_bininteger, accepts_of_den den_octinteger,
      accepts_of_den den_hexinteger, radixP_cons _ _ d v hgd.1, radixP_cons _ _ d v hgd.2.1,
      radixP_cons _ _ d v hgd.2.2]
    rfl

end Proofs.Lexical.NumberCanon
