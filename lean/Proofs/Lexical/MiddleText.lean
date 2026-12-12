import Proofs.Lexical.StringRes
import Spec.Lexical.FStrings

namespace Proofs.Lexical.Middles

open Spec.Lexical Spec.Lexical.Re Proofs.Lexical.Re Proofs.Lexical.Strings

theorem is_open (c : Nat) : is '{' c = (c == 123) := rfl

theorem is_close (c : Nat) : is '}' c = (c == 125) := rfl

theorem nat_beq_comm (a b : Nat) : (a == b) = (b == a) :=
  Bool.eq_iff_iff.2 (by rw [beq_iff_eq, beq_iff_eq]; exact eq_comm)

theorem prefix_one (x : Nat) (hx : x ≠ 0) (w : List Nat) :
    [x].isPrefixOf w = (w.getD 0 0 == x) := by
  rcases w with _ | ⟨a, w⟩
  · simp [List.isPrefixOf, Ne.symm hx]
  · simp [List.isPrefixOf, eq_comm]

theorem prefix_two (x y : Nat) (hx : x ≠ 0) (hy : y ≠ 0) (w : List Nat) :
    [x, y].isPrefixOf w = (w.getD 0 0 == x && w.getD 1 0 == y) := by
  rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩
  · simp [List.isPrefixOf, Ne.symm hx]
  · simp [List.isPrefixOf, Ne.symm hy]
  · simp only [List.isPrefixOf, List.getD_cons_zero, List.getD_cons_succ, Bool.and_true]
    rw [nat_beq_comm x a, nat_beq_comm y b]

theorem prefix_three (x y z : Nat) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (w : List Nat) :
    [x, y, z].isPrefixOf w = (w.getD 0 0 == x && w.getD 1 0 == y && w.getD 2 0 == z) := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, w⟩⟩⟩
  · simp [List.isPrefixOf, Ne.symm hx]
  · simp [List.isPrefixOf, Ne.symm hy]
  · simp [List.isPrefixOf, Ne.symm hz]
  · simp only [List.isPrefixOf, List.getD_cons_zero, List.getD_cons_succ, Bool.and_true, Bool.and_assoc]
    rw [nat_beq_comm x a, nat_beq_comm y b, nat_beq_comm z c]

theorem starts_eq (t : String) (l : List Nat) (h : ascii t = l) (w : List Nat) :
    starts t w = l.isPrefixOf w := by
  unfold starts
  rw [h]

theorem starts_open (w : List Nat) : starts "{" w = (w.getD 0 0 == 123) :=
  (starts_eq "{" [123] (by decide) w).trans (prefix_one 123 (by decide) w)

theorem starts_close (w : List Nat) : starts "}" w = (w.getD 0 0 == 125) :=
  (starts_eq "}" [125] (by decide) w).trans (prefix_one 125 (by decide) w)

theorem starts_open2 (w : List Nat) : starts "{{" w = (w.getD 0 0 == 123 && w.getD 1 0 == 123) :=
  (starts_eq "{{" [123, 123] (by decide) w).trans (prefix_two 123 123 (by decide) (by decide) w)

theorem starts_close2 (w : List Nat) : starts "}}" w = (w.getD 0 0 == 125 && w.getD 1 0 == 125) :=
  (starts_eq "}}" [125, 125] (by decide) w).trans (prefix_two 125 125 (by decide) (by decide) w)

theorem starts_esc_open (w : List Nat) : starts "\\{" w = (w.getD 0 0 == 92 && w.getD 1 0 == 123) :=
  (starts_eq "\\{" [92, 123] (by decide) w).trans (prefix_two 92 123 (by decide) (by decide) w)

theorem starts_esc_close (w : List Nat) : starts "\\}" w = (w.getD 0 0 == 92 && w.getD 1 0 == 125) :=
  (starts_eq "\\}" [92, 125] (by decide) w).trans (prefix_two 92 125 (by decide) (by decide) w)

theorem starts_esc_named (w : List Nat) :
    starts "\\N{" w = (w.getD 0 0 == 92 && w.getD 1 0 == 78 && w.getD 2 0 == 123) :=
  (starts_eq "\\N{" [92, 78, 123] (by decide) w).trans
    (prefix_three 92 78 123 (by decide) (by decide) (by decide) w)

theorem quote_prefix (s : Interpolated) (hq : s.quote.char ≠ 0) (w : List Nat) :
    (f_quote s).isPrefixOf w = (w.getD 0 0 == s.quote.char &&
      (!s.quote.triple || (w.getD 1 0 == s.quote.char && w.getD 2 0 == s.quote.char))) := by
  rcases s with ⟨t, r, ⟨q, tr⟩, o⟩
  cases tr
  · simp only [f_quote, Quote.text, Bool.false_eq_true, ↓reduceIte, List.replicate, prefix_one q hq,
      Bool.not_false, Bool.true_or, Bool.and_true]
  · simp only [f_quote, Quote.text, ↓reduceIte, List.replicate, prefix_three q q q hq hq hq,
      Bool.not_true, Bool.false_or, Bool.and_assoc]

theorem quote_head (s : Interpolated) (hq : s.quote.char ≠ 0) (b : Nat) (v : List Nat)
    (hb : b ≠ s.quote.char) : (f_quote s).isPrefixOf (b :: v) = false := by
  rw [quote_prefix s hq]
  simp [hb]

theorem starts_length (t : String) (w : List Nat) (h : starts t w = true) :
    (ascii t).length ≤ w.length :=
  (List.isPrefixOf_iff_prefix.1 h).length_le

theorem longest_pos (r : Re) (hr : r.nullable = false) (w : List Nat) (n : Nat)
    (h : r.longest w = some n) : 1 ≤ n ∧ n ≤ w.length := by
  obtain ⟨h1, h2, _⟩ := (longest_eq_some r w n).1 h
  refine ⟨?_, h1⟩
  rcases n with _ | n
  · rw [List.take_zero, accepts_nil, hr] at h2
    cases h2
  · exact Nat.succ_le_succ (Nat.zero_le n)

theorem stringescapeseq_eq : stringescapeseq = seq (char (is '\\')) tail := by
  unfold stringescapeseq
  rw [lit_one "\\" '\\' (by decide)]
  rfl

theorem stringescapeseq_nullable : stringescapeseq.nullable = false := by
  rw [stringescapeseq_eq]
  rfl

theorem middle_bound (m : Middle) (w : List Nat) (n : Nat) (h : FSTRING_MIDDLE m w = some n) :
    1 ≤ n ∧ n ≤ w.length := by
  obtain ⟨o, ho, hn⟩ := List.exists_of_findSome?_eq_some h
  simp only [id] at hn
  subst hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with ho | ho | ho | ho
  · unfold middle_character at ho
    split at ho
    · split at ho
      · cases ho
      · cases ho
        simp
    · cases ho
  · unfold middle_escape at ho
    split at ho
    · rename_i hs
      cases ho
      rcases Bool.or_eq_true_iff.1 hs with g | g
      · have := starts_length "\\{" w g
        rw [show (ascii "\\{").length = 2 by decide] at this
        exact ⟨Nat.le_refl 1, by scalar_tac⟩
      · have := starts_length "\\}" w g
        rw [show (ascii "\\}").length = 2 by decide] at this
        exact ⟨Nat.le_refl 1, by scalar_tac⟩
    · split at ho
      · rename_i g
        cases ho
        have := starts_length "\\N{" w (Bool.and_eq_true_iff.1 g).1
        rw [show (ascii "\\N{").length = 3 by decide] at this
        exact ⟨by decide, this⟩
      · exact longest_pos _ stringescapeseq_nullable w n ho.symm
  · unfold doubled_brace at ho
    split at ho
    · rename_i hs
      cases ho
      rcases Bool.or_eq_true_iff.1 hs with g | g
      · have := starts_length "{{" w (Bool.and_eq_true_iff.1 g).1
        rw [show (ascii "{{").length = 2 by decide] at this
        exact ⟨by decide, this⟩
      · have := starts_length "}}" w (Bool.and_eq_true_iff.1 g).1
        rw [show (ascii "}}").length = 2 by decide] at this
        exact ⟨by decide, this⟩
    · cases ho
  · unfold middle_newline at ho
    split at ho
    · exact longest_pos _ newline_nullable w n ho.symm
    · cases ho

theorem go_succ (m : Middle) (f : Nat) (named : Bool) (w : List Nat) :
    middle_length.go m (f + 1) named w =
      if named && starts "}" w then middle_length.go m f false (w.drop 1) + 1
      else if ends_middle m w then 0
      else
        match FSTRING_MIDDLE m w with
        | some n => middle_length.go m f (named_escape m w || named && (doubled_brace m w).isNone)
            (w.drop n) + n
        | none => 0 := by
  rfl

theorem go_nil (m : Middle) : ∀ (f : Nat) (named : Bool), middle_length.go m f named [] = 0
  | 0, _ => by simp only [middle_length.go]
  | f + 1, named => by
    rw [go_succ]
    have hs : starts "}" [] = false := by rw [starts_close]; rfl
    simp only [hs, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · cases hn : FSTRING_MIDDLE m [] with
      | none => rfl
      | some n =>
        obtain ⟨h1, h2⟩ := middle_bound m [] n hn
        rw [List.length_nil] at h2
        exact absurd (Nat.le_trans h1 h2) (by decide)

theorem go_fuel (m : Middle) : ∀ (f g : Nat) (named : Bool) (w : List Nat), w.length ≤ f →
    w.length ≤ g → middle_length.go m f named w = middle_length.go m g named w
  | 0, g, named, w, hf, _ => by
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hf), go_nil, go_nil]
  | f + 1, 0, named, w, _, hg => by
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hg), go_nil, go_nil]
  | f + 1, g + 1, named, w, hf, hg => by
    rw [go_succ, go_succ]
    by_cases h1 : (named && starts "}" w) = true
    · simp only [h1, ↓reduceIte]
      rw [go_fuel m f g false (w.drop 1) (by simp only [List.length_drop]; scalar_tac)
        (by simp only [List.length_drop]; scalar_tac)]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : ends_middle m w = true
      · simp only [h2, ↓reduceIte]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        cases hn : FSTRING_MIDDLE m w with
        | none => rfl
        | some n =>
          have := middle_bound m w n hn
          simp only []
          rw [go_fuel m f g _ (w.drop n) (by simp only [List.length_drop]; scalar_tac)
            (by simp only [List.length_drop]; scalar_tac)]

def text_from (m : Middle) (named : Bool) (w : List Nat) : Nat := middle_length.go m w.length named w

theorem text_named (m : Middle) (w : List Nat) (h : starts "}" w = true) :
    text_from m true w = text_from m false (w.drop 1) + 1 := by
  have hl := starts_length "}" w h
  rw [show (ascii "}").length = 1 by decide] at hl
  obtain ⟨f, hf⟩ : ∃ f, w.length = f + 1 := ⟨w.length - 1, by scalar_tac⟩
  unfold text_from
  rw [hf, go_succ]
  simp only [Bool.true_and, h, ↓reduceIte]
  rw [go_fuel m f _ false _ (by simp only [List.length_drop]; scalar_tac) (Nat.le_refl _)]

theorem text_step (m : Middle) (named : Bool) (w : List Nat) (n : Nat)
    (hb : (named && starts "}" w) = false) (he : ends_middle m w = false)
    (hn : FSTRING_MIDDLE m w = some n) :
    text_from m named w =
      text_from m (named_escape m w || named && (doubled_brace m w).isNone) (w.drop n) + n := by
  have hl := middle_bound m w n hn
  obtain ⟨f, hf⟩ : ∃ f, w.length = f + 1 := ⟨w.length - 1, by scalar_tac⟩
  unfold text_from
  rw [hf, go_succ]
  simp only [hb, he, hn, Bool.false_eq_true, ↓reduceIte]
  rw [go_fuel m f _ _ _ (by simp only [List.length_drop]; scalar_tac) (Nat.le_refl _)]

theorem text_stop (m : Middle) (named : Bool) (w : List Nat) (hb : (named && starts "}" w) = false)
    (he : ends_middle m w = true) : text_from m named w = 0 := by
  unfold text_from
  rcases w with _ | ⟨a, w⟩
  · exact go_nil m _ _
  · rw [List.length_cons, go_succ]
    simp only [hb, he, Bool.false_eq_true, ↓reduceIte]

theorem text_none (m : Middle) (named : Bool) (w : List Nat) (hb : (named && starts "}" w) = false)
    (he : ends_middle m w = false) (hn : FSTRING_MIDDLE m w = none) : text_from m named w = 0 := by
  unfold text_from
  rcases w with _ | ⟨a, w⟩
  · exact go_nil m _ _
  · rw [List.length_cons, go_succ]
    simp only [hb, he, hn, Bool.false_eq_true, ↓reduceIte]

theorem text_nil (m : Middle) (named : Bool) : text_from m named [] = 0 := go_nil m _ _

theorem text_le (m : Middle) : ∀ (f : Nat) (named : Bool) (w : List Nat),
    middle_length.go m f named w ≤ w.length
  | 0, named, w => by simp only [middle_length.go, Nat.zero_le]
  | f + 1, named, w => by
    rw [go_succ]
    by_cases h1 : (named && starts "}" w) = true
    · simp only [h1, ↓reduceIte]
      have hl := starts_length "}" w (Bool.and_eq_true_iff.1 h1).2
      rw [show (ascii "}").length = 1 by decide] at hl
      have := text_le m f false (w.drop 1)
      simp only [List.length_drop] at this
      scalar_tac
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      split
      · exact Nat.zero_le _
      · cases hn : FSTRING_MIDDLE m w with
        | none => exact Nat.zero_le _
        | some n =>
          have hb := middle_bound m w n hn
          have := text_le m f (named_escape m w || named && (doubled_brace m w).isNone) (w.drop n)
          simp only [List.length_drop] at this
          simp only []
          scalar_tac

theorem plain_text (m : Middle) (named : Bool) (b : Nat) (v : List Nat)
    (h92 : b ≠ 92) (h10 : b ≠ 10) (h13 : b ≠ 13) (h123 : b ≠ 123) (h125 : b ≠ 125)
    (hq : (f_quote m.string).isPrefixOf (b :: v) = false) :
    text_from m named (b :: v) = text_from m named v + 1 := by
  have e1 : starts "}" (b :: v) = false := by simp [starts_close, h125]
  have e2 : ends_middle m (b :: v) = false := by
    simp [ends_middle, opens_field, closes_field, hq, starts_open, starts_close, h123, h125]
  have e3 : FSTRING_MIDDLE m (b :: v) = some 1 := by
    simp [FSTRING_MIDDLE, middle_character, is_backslash, line_end_eq, is_open, is_close, h92, h10,
      h13, h123, h125, hq]
  have e4 : named_escape m (b :: v) = false := by simp [named_escape, starts_esc_named, h92]
  have e5 : doubled_brace m (b :: v) = none := by
    simp [doubled_brace, starts_open2, starts_close2, h123, h125]
  rw [text_step m named _ 1 (by simp [e1]) e2 e3, e4, e5]
  simp

theorem text_high (m : Middle) (hq : m.string.quote.char = 39 ∨ m.string.quote.char = 34) (named : Bool) :
    ∀ (u v : List Nat), (∀ c ∈ u, 128 ≤ c) →
      text_from m named (u ++ v) = text_from m named v + u.length
  | [], v, _ => by simp
  | c :: u, v, hu => by
    have hc : 128 ≤ c := hu c List.mem_cons_self
    rw [List.cons_append, plain_text m named c _ (by scalar_tac) (by scalar_tac) (by scalar_tac)
      (by scalar_tac) (by scalar_tac) (quote_head _ (by scalar_tac) c _ (by scalar_tac)),
      text_high m hq named u v (fun x hx => hu x (List.mem_cons_of_mem c hx)), List.length_cons]
    scalar_tac

end Proofs.Lexical.Middles
