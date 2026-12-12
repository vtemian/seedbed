import Proofs.Lexical.LineMap
import Proofs.Lexical.Re
import Proofs.Lexical.StringKind
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Lines

open Spec.Lexical Spec.Lexical.Re

theorem takeWhile_takeWhile_of (P Q : Nat → Bool) (h : ∀ b, Q b = true → P b = true)
    (l : List Nat) : (l.takeWhile P).takeWhile Q = l.takeWhile Q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases hq : Q a = true
    · simp [h a hq, hq, ih]
    · cases hp : P a <;> simp [hp, hq]

theorem drop_takeWhile_of (P : Nat → Bool) (l : List Nat) (n : Nat)
    (h : n ≤ (l.takeWhile P).length) : (l.takeWhile P).drop n = (l.drop n).takeWhile P := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    cases n with
    | zero => simp
    | succ n =>
      by_cases hp : P a = true
      · simp only [List.takeWhile_cons, hp, ↓reduceIte, List.length_cons] at h ⊢
        simp only [List.drop_succ_cons]
        exact ih n (by scalar_tac)
      · simp [hp] at h

theorem head_takeWhile_of (P Q : Nat → Bool) (h : ∀ b, Q b = true → P b = true) (l : List Nat) :
    (l.takeWhile P).head?.any Q = l.head?.any Q := by
  cases l with
  | nil => rfl
  | cons a l =>
    by_cases hp : P a = true
    · simp [hp]
    · have hq : Q a = false := by
        cases hq : Q a
        · rfl
        · exact absurd (h a hq) hp
      simp [hp, hq]

theorem isPrefixOf_takeWhile (P : Nat → Bool) (x : List Nat) (hx : ∀ a ∈ x, P a = true)
    (u : List Nat) : x.isPrefixOf (u.takeWhile P) = x.isPrefixOf u := by
  induction x generalizing u with
  | nil => simp
  | cons a x ih =>
    cases u with
    | nil => rfl
    | cons b u =>
      by_cases hp : P b = true
      · simp only [List.takeWhile_cons, hp, ↓reduceIte, List.isPrefixOf_cons_cons]
        rw [ih (fun y hy => hx y (List.mem_cons_of_mem a hy)) u]
      · have hab : (a == b) = false := by
          cases hb : (a == b)
          · rfl
          · rw [beq_iff_eq] at hb
            subst hb
            exact absurd (hx a List.mem_cons_self) hp
        simp [hp, List.isPrefixOf_cons_cons, hab]

theorem length_takeWhile_pos (P : Nat → Bool) (l : List Nat) :
    (0 < (l.takeWhile P).length) = (l.head?.any P = true) := by
  cases l with
  | nil => simp
  | cons a l => cases hp : P a <;> simp [hp]

theorem lt_of_head_any (Q : Nat → Bool) (l : List Nat) (n : Nat)
    (h : (l.drop n).head?.any Q = true) : n < l.length := by
  rcases Nat.lt_or_ge n l.length with g | g
  · exact g
  · rw [List.drop_eq_nil_of_le g] at h
    simp at h

def line (u : List Nat) : List Nat := u.takeWhile (· != 10)

theorem not_nl_of_colon (b : Nat) (h : oneOf ":=" b = true) : (b != 10) = true := by
  simp only [oneOf, is] at h
  simp at h
  rcases h with h | h <;> subst h <;> rfl

theorem not_nl_of_space (b : Nat) (h : oneOf " \t" b = true) : (b != 10) = true := by
  simp only [oneOf, is] at h
  simp at h
  rcases h with h | h <;> subst h <;> rfl

theorem not_nl_of_ws (b : Nat) (h : whitespace b = true) : (b != 10) = true := by
  simp only [whitespace, oneOf, is] at h
  simp at h
  rcases h with (h | h) | h <;> subst h <;> rfl

theorem not_nl_of_name (b : Nat) (h : encoding_name_character b = true) : (b != 10) = true := by
  simp only [encoding_name_character, ascii_name_character, oneOf, is, between] at h
  simp at h
  simp only [bne_iff_ne, ne_eq]
  scalar_tac

theorem coding_at_line (u : List Nat) : coding_at (line u) = coding_at u := by
  have hc : ∀ a ∈ ascii "coding", (a != 10) = true := by decide
  have hs := isPrefixOf_takeWhile (· != 10) (ascii "coding") hc u
  unfold coding_at line
  simp only [starts]
  by_cases h1 : (ascii "coding").isPrefixOf u = true
  · have h6 : 6 ≤ (u.takeWhile (· != 10)).length := by
      have hp := List.isPrefixOf_iff_prefix.1 (hs.trans h1)
      have hl : (ascii "coding").length = 6 := by decide
      rw [← hl]
      exact hp.length_le
    have e6 : ((u.takeWhile (· != 10)).drop 6).head?.any (oneOf ":=") =
        (u.drop 6).head?.any (oneOf ":=") := by
      rw [drop_takeWhile_of _ _ _ h6, head_takeWhile_of _ _ not_nl_of_colon]
    by_cases h2 : (u.drop 6).head?.any (oneOf ":=") = true
    · have h7 : 7 ≤ (u.takeWhile (· != 10)).length :=
        lt_of_head_any _ _ _ (e6.trans h2)
      have e7 := drop_takeWhile_of (· != 10) u 7 h7
      have ek : ((u.takeWhile (· != 10)).drop 7).takeWhile (oneOf " \t") =
          (u.drop 7).takeWhile (oneOf " \t") := by
        rw [e7, takeWhile_takeWhile_of _ _ not_nl_of_space]
      have hk : 7 + ((u.drop 7).takeWhile (oneOf " \t")).length ≤ (u.takeWhile (· != 10)).length := by
        have hle : ((u.drop 7).takeWhile (oneOf " \t")).length ≤
            ((u.takeWhile (· != 10)).drop 7).length := by
          rw [← ek]
          exact (List.takeWhile_prefix _).length_le
        rw [List.length_drop] at hle
        scalar_tac
      have ek2 := drop_takeWhile_of (· != 10) u _ hk
      simp only [ek, hs, h1, e6, h2, ek2, head_takeWhile_of _ _ not_nl_of_name, Bool.true_and]
    · simp only [hs, h1, e6, h2, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · simp only [hs, h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem line_drop (u : List Nat) (p : Nat) (h : p ≤ (line u).length) :
    coding_at ((line u).drop p) = coding_at (u.drop p) := by
  unfold line at h ⊢
  rw [drop_takeWhile_of _ _ _ h]
  exact coding_at_line (u.drop p)

theorem findSome_shift (G F : Nat → Option Nat) (start : Nat) :
    ∀ (n a : Nat), (∀ p, a ≤ p → p < a + n → (G p).map (start + ·) = F (start + p)) →
      ((List.range' a n).findSome? G).map (start + ·) = (List.range' (start + a) n).findSome? F
  | 0, a, _ => rfl
  | n + 1, a, h => by
    simp only [List.range'_succ, List.findSome?_cons]
    have ha := h a (Nat.le_refl a) (by scalar_tac)
    cases hg : G a with
    | some v =>
      rw [hg] at ha
      rw [← ha]
      rfl
    | none =>
      rw [hg] at ha
      rw [← ha]
      simp only []
      rw [findSome_shift G F start n (a + 1) (fun p h1 h2 => h p (by scalar_tac) (by scalar_tac))]
      rfl

theorem findSome_skip (G : Nat → Option Nat) (h0 L : Nat) (hl : h0 < L)
    (hg : ∀ p, p ≤ h0 → G p = none) :
    (List.range L).findSome? G = (List.range' (h0 + 1) (L - (h0 + 1))).findSome? G := by
  have hr : List.range L = List.range' 0 (h0 + 1) ++ List.range' (h0 + 1) (L - (h0 + 1)) := by
    have ha := List.range'_append (s := 0) (m := h0 + 1) (n := L - (h0 + 1)) (step := 1)
    simp only [Nat.zero_add, Nat.one_mul] at ha
    rw [ha, List.range_eq_range']
    congr 1
    scalar_tac
  rw [hr, List.findSome?_append]
  have hn : (List.range' 0 (h0 + 1)).findSome? G = none := by
    rw [List.findSome?_eq_none_iff]
    intro x hx
    rw [List.mem_range'_1] at hx
    exact hg x (by scalar_tac)
  rw [hn]
  rfl

theorem star_any (w : List Nat) : (star (char fun _ => true)).accepts w = true := by
  rw [accepts_star_iff]
  refine ⟨w.map fun x => [x], ?_, ?_⟩
  · induction w with
    | nil => rfl
    | cons a w ih => simpa using ih
  · intro u hu
    simp only [List.mem_map] at hu
    obtain ⟨x, _, rfl⟩ := hu
    rw [accepts_char_single]

theorem seq_char_cons (p : Nat → Bool) (r : Re) (c : Nat) (w : List Nat) :
    (seq (char p) r).accepts (c :: w) = (p c && r.accepts w) := by
  rw [accepts_cons]
  simp only [deriv, nullable, Bool.false_eq_true, ↓reduceIte]
  cases hp : p c
  · simp [accepts_seq_nothing]
  · simp [accepts_seq_empty]

theorem seq_char_nil (p : Nat → Bool) (r : Re) : (seq (char p) r).accepts [] = false := rfl

theorem seq_assoc (a b c : Re) (w : List Nat) :
    (seq (seq a b) c).accepts w = (seq a (seq b c)).accepts w := by
  apply Bool.eq_iff_iff.2
  simp only [accepts_seq]
  constructor
  · rintro ⟨u, v, rfl, ⟨x, y, rfl, hx, hy⟩, hv⟩
    exact ⟨x, y ++ v, by simp, hx, y, v, rfl, hy, hv⟩
  · rintro ⟨x, u, rfl, hx, y, v, rfl, hy, hv⟩
    exact ⟨x ++ y, v, by simp, ⟨x, y, rfl, hx, hy⟩, hv⟩

theorem seq_congr_right (a b c : Re) (h : ∀ v, b.accepts v = c.accepts v) (w : List Nat) :
    (seq a b).accepts w = (seq a c).accepts w := by
  apply Bool.eq_iff_iff.2
  simp only [accepts_seq, h]

def low (k : Nat) : Nat → Bool := fun b => lower b == k

def normalTail : Re := opt (seqs [char (oneOf "-_"), star (char fun _ => true)])

theorem normal_flat (w : List Nat) : normal_utf_8.accepts w =
    (seq (char (low 117)) (seq (char (low 116)) (seq (char (low 102))
      (seq (char (oneOf "-_")) (seq (char (is '8')) normalTail))))).accepts w := by
  have e : normal_utf_8 = seq (seq (char (low 117)) (seq (char (low 116)) (char (low 102))))
      (seq (char (oneOf "-_")) (seq (char (is '8')) normalTail)) := rfl
  rw [e, seq_assoc]
  exact seq_congr_right _ _ _ (fun v => seq_assoc _ _ _ v) w

theorem normalTail_accepts (w : List Nat) :
    normalTail.accepts w = (w.isEmpty || w.head?.any (oneOf "-_")) := by
  unfold normalTail
  rw [accepts_opt]
  cases w with
  | nil => rfl
  | cons y r =>
    simp only [List.isEmpty_cons, Bool.false_or, List.head?_cons, Option.any_some]
    show (seq (char (oneOf "-_")) (star (char fun _ => true))).accepts (y :: r) = oneOf "-_" y
    rw [seq_char_cons, star_any, Bool.and_true]

theorem normal_utf_8_accepts (w : List Nat) : normal_utf_8.accepts w =
    (5 ≤ w.length && low 117 (w.getD 0 0) && low 116 (w.getD 1 0) && low 102 (w.getD 2 0) &&
      oneOf "-_" (w.getD 3 0) && is '8' (w.getD 4 0) &&
      (w.length == 5 || oneOf "-_" (w.getD 5 0))) := by
  rw [normal_flat]
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨x, _ | ⟨y, rest⟩⟩⟩⟩⟩
  all_goals simp only [seq_char_cons, seq_char_nil, Bool.and_false]
  · simp
  · simp
  · simp
  · simp
  · simp
  · rw [normalTail_accepts]
    cases rest with
    | nil => simp [Bool.and_assoc]
    | cons z r => simp [Bool.and_assoc]

theorem char_nil (p : Nat → Bool) : (char p).accepts [] = false := rfl

theorem char_cons (p : Nat → Bool) (x : Nat) (rest : List Nat) :
    (char p).accepts (x :: rest) = (p x && rest.isEmpty) := by
  rw [accepts_cons]
  simp only [deriv]
  cases hp : p x
  · simp [accepts_nothing]
  · simp [accepts_empty]

theorem utf8_alias_accepts (w : List Nat) : utf8_alias.accepts w =
    (w.length == 4 && low 117 (w.getD 0 0) && low 116 (w.getD 1 0) && low 102 (w.getD 2 0) &&
      low 56 (w.getD 3 0)) := by
  have e : utf8_alias = seq (char (low 117)) (seq (char (low 116)) (seq (char (low 102))
      (char (low 56)))) := rfl
  rw [e]
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨x, rest⟩⟩⟩⟩
  all_goals simp only [seq_char_cons, seq_char_nil, Bool.and_false]
  · simp
  · simp
  · simp
  · simp [char_nil]
  · rw [char_cons]
    cases rest with
    | nil => simp [Bool.and_assoc]
    | cons z r => simp

end Proofs.Lexical.Lines
