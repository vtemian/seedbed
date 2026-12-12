import Aeneas
import Spec.Lexical.SourceCharacter

namespace Proofs.Lexical

open Spec Spec.Lexical

def lead_width (b : Nat) : Nat :=
  if b < 0x80 then 1 else if b < 0xE0 then 2 else if b < 0xF0 then 3 else 4

def decode_at (w : List Nat) (width : Nat) : Option (Nat × Nat) :=
  let c := payload (w.take width)
  if scalar_value c && utf8 c == w.take width then some (c, width) else none

end Proofs.Lexical

namespace Spec.Lexical

open Proofs.Lexical

theorem decode_eq (w : List Nat) : decode w = [1, 2, 3, 4].findSome? (decode_at w) := rfl

theorem utf8_lead (c : Nat) : ∃ b rest, utf8 c = b :: rest ∧ (utf8 c).length = lead_width b := by
  unfold utf8
  split_ifs with h1 h2 h3
  · exact ⟨c, [], rfl, by simp [lead_width, h1]⟩
  · refine ⟨_, _, rfl, ?_⟩
    simp only [lead_width, List.length_cons, List.length_nil]
    split_ifs <;> scalar_tac
  · refine ⟨_, _, rfl, ?_⟩
    simp only [lead_width, List.length_cons, List.length_nil]
    split_ifs <;> scalar_tac
  · refine ⟨_, _, rfl, ?_⟩
    simp only [lead_width, List.length_cons, List.length_nil]
    split_ifs <;> scalar_tac

theorem utf8_ne_nil (c : Nat) : utf8 c ≠ [] := by
  obtain ⟨b, rest, h, _⟩ := utf8_lead c
  rw [h]
  exact List.cons_ne_nil b rest

theorem utf8_length_pos (c : Nat) : 1 ≤ (utf8 c).length :=
  List.length_pos_iff.2 (utf8_ne_nil c)

theorem scalar_value_lt (c : Nat) (h : scalar_value c = true) : c < 0x110000 := by
  simp only [scalar_value, Bool.and_eq_true, decide_eq_true_eq] at h
  scalar_tac

theorem payload_utf8 (c : Nat) (h : c < 0x110000) : payload (utf8 c) = c := by
  unfold utf8
  split_ifs with h1 h2 h3 <;> simp only [payload] <;> scalar_tac

theorem decode_at_some (w : List Nat) (k c n : Nat) (h : decode_at w k = some (c, n)) :
    scalar_value c = true ∧ utf8 c = w.take k ∧ n = k := by
  unfold decode_at at h
  dsimp only at h
  split at h
  · next hc =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨hc.1, hc.2, rfl⟩
  · cases h

theorem decode_sound (w : List Nat) (c n : Nat) (h : decode w = some (c, n)) :
    scalar_value c = true ∧ utf8 c <+: w := by
  rw [decode_eq] at h
  obtain ⟨k, _, hk⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨h1, h2, _⟩ := decode_at_some w k c n hk
  exact ⟨h1, h2 ▸ List.take_prefix k w⟩

theorem decode_at_none (w : List Nat) (c k : Nat) (hp : utf8 c <+: w) (hk1 : 1 ≤ k)
    (hk : k < (utf8 c).length) : decode_at w k = none := by
  unfold decode_at
  dsimp only
  split
  · next hc =>
    exfalso
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨_, he⟩ := hc
    generalize payload (w.take k) = d at he
    have hle := hp.length_le
    have hlen : (utf8 d).length = k := by
      rw [he, List.length_take]
      scalar_tac
    obtain ⟨b, rest, hb, hbw⟩ := utf8_lead c
    obtain ⟨b', rest', hb', hbw'⟩ := utf8_lead d
    obtain ⟨t, rfl⟩ := hp
    rw [hb'] at he
    rw [hb] at he
    cases k with
    | zero => exact absurd hk1 (by decide)
    | succ k =>
      simp only [List.cons_append, List.take_succ_cons, List.cons.injEq] at he
      rw [he.1] at hbw'
      rw [← hbw', hlen] at hbw
      rw [hbw] at hk
      exact Nat.lt_irrefl _ hk
  · rfl

theorem decode_of_prefix (w : List Nat) (c : Nat) (hs : scalar_value c = true) (hp : utf8 c <+: w) :
    decode w = some (c, (utf8 c).length) := by
  have hat : decode_at w (utf8 c).length = some (c, (utf8 c).length) := by
    unfold decode_at
    dsimp only
    rw [← List.prefix_iff_eq_take.1 hp, payload_utf8 c (scalar_value_lt c hs)]
    simp [hs]
  obtain ⟨b, rest, _, hw⟩ := utf8_lead c
  have hn : ∀ k, 1 ≤ k → k < (utf8 c).length → decode_at w k = none :=
    fun k hk1 hk => decode_at_none w c k hp hk1 hk
  rw [decode_eq]
  unfold lead_width at hw
  split_ifs at hw
  · rw [hw] at hat ⊢
    simp only [List.findSome?_cons, hat]
  · rw [hw] at hat hn ⊢
    simp only [List.findSome?_cons, hat, hn 1 (by decide) (by decide)]
  · rw [hw] at hat hn ⊢
    simp only [List.findSome?_cons, hat, hn 1 (by decide) (by decide), hn 2 (by decide) (by decide)]
  · rw [hw] at hat hn ⊢
    simp only [List.findSome?_cons, hat, hn 1 (by decide) (by decide), hn 2 (by decide) (by decide),
      hn 3 (by decide) (by decide)]

theorem decode_eq_some (w : List Nat) (c n : Nat) :
    decode w = some (c, n) ↔ scalar_value c = true ∧ utf8 c <+: w ∧ n = (utf8 c).length := by
  constructor
  · intro h
    obtain ⟨hs, hp⟩ := decode_sound w c n h
    refine ⟨hs, hp, ?_⟩
    rw [decode_of_prefix w c hs hp] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact h.2.symm
  · rintro ⟨hs, hp, rfl⟩
    exact decode_of_prefix w c hs hp

theorem decode_eq_none (w : List Nat) :
    decode w = none ↔ ∀ c, scalar_value c = true → ¬ utf8 c <+: w := by
  constructor
  · intro h c hs hp
    rw [decode_of_prefix w c hs hp] at h
    cases h
  · intro h
    cases hd : decode w with
    | none => rfl
    | some p =>
      obtain ⟨c, n⟩ := p
      obtain ⟨hs, hp⟩ := decode_sound w c n hd
      exact absurd hp (h c hs)

theorem decode_nil : decode [] = none := by
  rw [decode_eq_none]
  intro c _ hp
  exact utf8_ne_nil c (List.eq_nil_of_prefix_nil hp)

theorem decode_ascii (b : Nat) (w : List Nat) (hb : b < 0x80) : decode (b :: w) = some (b, 1) := by
  have hu : utf8 b = [b] := by simp [utf8, hb]
  have hs : scalar_value b = true := by
    simp only [scalar_value, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not]
    refine ⟨by scalar_tac, Or.inl (by scalar_tac)⟩
  have := decode_of_prefix (b :: w) b hs (by rw [hu]; exact List.prefix_cons_inj b |>.2 (List.nil_prefix))
  rw [hu] at this
  exact this

theorem decode_width (w : List Nat) (c n : Nat) (h : decode w = some (c, n)) :
    1 ≤ n ∧ n ≤ 4 ∧ n ≤ w.length := by
  obtain ⟨_, hp, rfl⟩ := (decode_eq_some w c n).1 h
  obtain ⟨b, rest, _, hw⟩ := utf8_lead c
  refine ⟨utf8_length_pos c, ?_, hp.length_le⟩
  rw [hw]
  unfold lead_width
  split_ifs <;> decide

theorem characters_go_fuel (w : List Nat) (f g : Nat) (hf : w.length ≤ f) (hg : w.length ≤ g) :
    characters.go f w = characters.go g w := by
  induction f generalizing w g with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hf)]
    cases g with
    | zero => rfl
    | succ g => simp only [characters.go, decode_nil]
  | succ f ih =>
    cases g with
    | zero =>
      rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hg)]
      simp only [characters.go, decode_nil]
    | succ g =>
      simp only [characters.go]
      cases hd : decode w with
      | none => rfl
      | some p =>
        obtain ⟨c, n⟩ := p
        obtain ⟨h1, _, h3⟩ := decode_width w c n hd
        simp only
        congr 1
        apply ih
        · rw [List.length_drop]
          scalar_tac
        · rw [List.length_drop]
          scalar_tac

theorem characters_of_decode (w : List Nat) (c n : Nat) (h : decode w = some (c, n)) :
    characters w = (c, n) :: characters (w.drop n) := by
  obtain ⟨h1, _, h3⟩ := decode_width w c n h
  unfold characters
  obtain ⟨k, hk⟩ : ∃ k, w.length = k + 1 := ⟨w.length - 1, by scalar_tac⟩
  rw [hk]
  simp only [characters.go, h]
  congr 1
  apply characters_go_fuel
  · rw [List.length_drop]
    scalar_tac
  · exact Nat.le_refl _

theorem characters_of_decode_none (w : List Nat) (h : decode w = none) : characters w = [] := by
  unfold characters
  cases w.length with
  | zero => rfl
  | succ k => simp only [characters.go, h]

end Spec.Lexical
