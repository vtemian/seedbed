import Proofs.Lexical.SourceCharacter

namespace Spec.Lexical

theorem decode_some_bytes (w : List Nat) (c n : Nat) (h : decode w = some (c, n)) :
    (c < 0x80 ∧ n = 1 ∧ w.getD 0 0 = c) ∨
    (0x80 ≤ c ∧ c < 0x800 ∧ n = 2 ∧ w.getD 0 0 = 0xC0 + c / 0x40 ∧
      w.getD 1 0 = 0x80 + c % 0x40) ∨
    (0x800 ≤ c ∧ c < 0x10000 ∧ (c < 0xD800 ∨ 0xDFFF < c) ∧ n = 3 ∧
      w.getD 0 0 = 0xE0 + c / 0x1000 ∧ w.getD 1 0 = 0x80 + c / 0x40 % 0x40 ∧
      w.getD 2 0 = 0x80 + c % 0x40) ∨
    (0x10000 ≤ c ∧ c < 0x110000 ∧ n = 4 ∧ w.getD 0 0 = 0xF0 + c / 0x40000 ∧
      w.getD 1 0 = 0x80 + c / 0x1000 % 0x40 ∧ w.getD 2 0 = 0x80 + c / 0x40 % 0x40 ∧
      w.getD 3 0 = 0x80 + c % 0x40) := by
  obtain ⟨hs, ⟨t, rfl⟩, rfl⟩ := (decode_eq_some w c n).1 h
  have hlt := scalar_value_lt c hs
  simp only [scalar_value, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not] at hs
  unfold utf8
  split_ifs with h1 h2 h3
  · exact Or.inl ⟨h1, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨by scalar_tac, h2, rfl, rfl, rfl⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨by scalar_tac, h3, ?_, rfl, rfl, rfl, rfl⟩))
    rcases hs.2 with h | h
    · exact Or.inl (by scalar_tac)
    · exact Or.inr (by scalar_tac)
  · exact Or.inr (Or.inr (Or.inr ⟨by scalar_tac, hlt, rfl, rfl, rfl, rfl, rfl⟩))

theorem decode_none_of (w : List Nat)
    (H : ∀ c n : Nat,
      (c < 0x80 ∧ n = 1 ∧ w.getD 0 0 = c) ∨
      (0x80 ≤ c ∧ c < 0x800 ∧ n = 2 ∧ w.getD 0 0 = 0xC0 + c / 0x40 ∧
        w.getD 1 0 = 0x80 + c % 0x40) ∨
      (0x800 ≤ c ∧ c < 0x10000 ∧ (c < 0xD800 ∨ 0xDFFF < c) ∧ n = 3 ∧
        w.getD 0 0 = 0xE0 + c / 0x1000 ∧ w.getD 1 0 = 0x80 + c / 0x40 % 0x40 ∧
        w.getD 2 0 = 0x80 + c % 0x40) ∨
      (0x10000 ≤ c ∧ c < 0x110000 ∧ n = 4 ∧ w.getD 0 0 = 0xF0 + c / 0x40000 ∧
        w.getD 1 0 = 0x80 + c / 0x1000 % 0x40 ∧ w.getD 2 0 = 0x80 + c / 0x40 % 0x40 ∧
        w.getD 3 0 = 0x80 + c % 0x40) → False) :
    decode w = none := by
  cases hd : decode w with
  | none => rfl
  | some p => exact absurd (decode_some_bytes w p.1 p.2 hd) (H p.1 p.2)

theorem decode_two_some (w : List Nat) (a b : Nat) (ha : w.getD 0 0 = a) (hb : w.getD 1 0 = b)
    (h1 : 0xC2 ≤ a) (h2 : a ≤ 0xDF) (h3 : 0x80 ≤ b) (h4 : b ≤ 0xBF) :
    decode w = some ((a - 0xC0) * 0x40 + (b - 0x80), 2) := by
  rcases w with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp at ha
    scalar_tac
  · simp at hb
    scalar_tac
  simp only [List.getD_cons_zero, List.getD_cons_succ] at ha hb
  subst ha hb
  have hc : utf8 ((x - 0xC0) * 0x40 + (y - 0x80)) = [x, y] := by
    unfold utf8
    split_ifs with g1 g2
    · scalar_tac
    · simp only [List.cons.injEq, and_true]
      constructor <;> scalar_tac
    · scalar_tac
    · scalar_tac
  refine (decode_eq_some _ _ _).2 ⟨?_, ?_, ?_⟩
  · simp only [scalar_value, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not]
    constructor <;> scalar_tac
  · rw [hc]
    exact ⟨t, rfl⟩
  · rw [hc]
    rfl

theorem decode_three_some (w : List Nat) (a b c : Nat) (ha : w.getD 0 0 = a)
    (hb : w.getD 1 0 = b) (hc : w.getD 2 0 = c)
    (h1 : 0xE0 ≤ a) (h2 : a ≤ 0xEF) (h3 : 0x80 ≤ b) (h4 : b ≤ 0xBF) (h5 : 0x80 ≤ c)
    (h6 : c ≤ 0xBF) (h7 : a = 0xE0 → 0xA0 ≤ b) (h8 : a = 0xED → b ≤ 0x9F) :
    decode w = some ((a - 0xE0) * 0x1000 + (b - 0x80) * 0x40 + (c - 0x80), 3) := by
  rcases w with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩
  · simp at ha
    scalar_tac
  · simp at hb
    scalar_tac
  · simp at hc
    scalar_tac
  simp only [List.getD_cons_zero, List.getD_cons_succ] at ha hb hc
  subst ha hb hc
  have hu : utf8 ((x - 0xE0) * 0x1000 + (y - 0x80) * 0x40 + (z - 0x80)) = [x, y, z] := by
    unfold utf8
    split_ifs with g1 g2 g3
    · scalar_tac
    · scalar_tac
    · simp only [List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_⟩ <;> scalar_tac
    · scalar_tac
  refine (decode_eq_some _ _ _).2 ⟨?_, ?_, ?_⟩
  · simp only [scalar_value, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not]
    constructor <;> scalar_tac
  · rw [hu]
    exact ⟨t, rfl⟩
  · rw [hu]
    rfl

theorem decode_four_some (w : List Nat) (a b c d : Nat) (ha : w.getD 0 0 = a)
    (hb : w.getD 1 0 = b) (hc : w.getD 2 0 = c) (hd : w.getD 3 0 = d)
    (h1 : 0xF0 ≤ a) (h2 : a ≤ 0xF4) (h3 : 0x80 ≤ b) (h4 : b ≤ 0xBF) (h5 : 0x80 ≤ c)
    (h6 : c ≤ 0xBF) (h7 : 0x80 ≤ d) (h8 : d ≤ 0xBF) (h9 : a = 0xF0 → 0x90 ≤ b)
    (h10 : a = 0xF4 → b ≤ 0x8F) :
    decode w = some ((a - 0xF0) * 0x40000 + (b - 0x80) * 0x1000 + (c - 0x80) * 0x40 + (d - 0x80),
      4) := by
  rcases w with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, t⟩⟩⟩⟩
  · simp at ha
    scalar_tac
  · simp at hb
    scalar_tac
  · simp at hc
    scalar_tac
  · simp at hd
    scalar_tac
  simp only [List.getD_cons_zero, List.getD_cons_succ] at ha hb hc hd
  subst ha hb hc hd
  have hu : utf8 ((x - 0xF0) * 0x40000 + (y - 0x80) * 0x1000 + (z - 0x80) * 0x40 + (u - 0x80)) =
      [x, y, z, u] := by
    unfold utf8
    split_ifs with g1 g2 g3
    · scalar_tac
    · scalar_tac
    · scalar_tac
    · simp only [List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> scalar_tac
  refine (decode_eq_some _ _ _).2 ⟨?_, ?_, ?_⟩
  · simp only [scalar_value, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not]
    constructor <;> scalar_tac
  · rw [hu]
    exact ⟨t, rfl⟩
  · rw [hu]
    rfl

theorem drop_getD (s : List Nat) (p i : Nat) : (s.drop p).getD i 0 = s.getD (p + i) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

end Spec.Lexical
