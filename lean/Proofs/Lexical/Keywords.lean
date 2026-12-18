import Aeneas
import SeedbedPython.Funs
import Proofs.Parser.Bridge
import Spec.Lexical.Names
import Proofs.Lexical.Re
open Aeneas Aeneas.Std Result

namespace seedbed_python.lexer.keywords

open parser Spec.Lexical

theorem word_is_loop_eq (source word : Slice U8) (start index : Usize)
    (h : start.val + word.length ≤ source.length) (hi : index.val ≤ word.length) :
    word_is_loop source start word index ⦃ b =>
      b = ((source.val.drop (start.val + index.val)).take (word.length - index.val) ==
        word.val.drop index.val) ⦄ := by
  unfold word_is_loop
  dsimp only
  split
  next hlt =>
    step as ⟨i1, hi1⟩
    step as ⟨b1, hb1⟩
    step as ⟨b2, hb2⟩
    have hk : start.val + index.val < source.val.length := by scalar_tac
    have hw : index.val < word.val.length := by scalar_tac
    have hd : List.drop (start.val + index.val) source.val =
        b1 :: List.drop (start.val + index.val + 1) source.val := by
      rw [List.drop_eq_getElem_cons hk, hb1]
      simp only [hi1]
    have hm : word.length - index.val = (word.length - (index.val + 1)) + 1 := by scalar_tac
    have hd2 : List.drop index.val word.val = b2 :: List.drop (index.val + 1) word.val := by
      rw [List.drop_eq_getElem_cons hw, hb2]
    rw [hd, hm, hd2, List.take_succ_cons, List.cons_beq_cons]
    split
    next hne =>
      simp only [WP.spec_ok]
      simp only [bne_iff_ne, ne_eq] at hne
      simp [hne]
    next heq =>
      step as ⟨index1, hindex1⟩
      apply WP.spec_mono (word_is_loop_eq source word start index1 h (by scalar_tac))
      intro b hb
      rw [hb, hindex1]
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq
      simp [heq, Nat.add_assoc]
  next hge =>
    simp only [WP.spec_ok]
    have : index.val = word.val.length := by scalar_tac
    simp [this]
termination_by word.length - index.val
decreasing_by scalar_decr_tac

def text (source : Slice U8) (start e : Usize) : List Nat :=
  ((specSrc source).drop start.val).take (e.val - start.val)

theorem word_is_eq (source word : Slice U8) (start e : Usize)
    (h1 : start.val ≤ e.val) (h2 : e.val ≤ source.length) :
    word_is source start e word ⦃ b => b = (text source start e == word.val.map (·.val)) ⦄ := by
  have hmap : text source start e =
      ((source.val.drop start.val).take (e.val - start.val)).map (·.val) := by
    simp [text, specSrc, List.map_drop, List.map_take]
  have hinj : ∀ l1 l2 : List U8, (l1.map (·.val) == l2.map (·.val)) = (l1 == l2) := by
    intro l1 l2
    apply Bool.eq_iff_iff.2
    simp only [beq_iff_eq]
    exact (List.map_injective_iff.2 (fun x y h => UScalar.eq_of_val_eq h)).eq_iff
  rw [hmap, hinj]
  unfold word_is
  step as ⟨i, hi⟩
  split
  · next hne =>
    simp only [WP.spec_ok]
    symm
    rw [beq_eq_false_iff_ne]
    intro heq
    have hl := congrArg List.length heq
    simp only [List.length_take, List.length_drop] at hl
    simp only [bne_iff_ne, ne_eq] at hne
    apply hne
    scalar_tac
  · next heq =>
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq
    apply WP.spec_mono (word_is_loop_eq source word start 0#usize (by scalar_tac) (by simp))
    intro b hb
    rw [hb]
    have : e.val - start.val = word.length := by scalar_tac
    simp [this]

def keyword_bytes : List (List Nat × token.TokenKind) :=
  [ ([70, 97, 108, 115, 101], .KwFalse)
  , ([78, 111, 110, 101], .KwNone)
  , ([84, 114, 117, 101], .KwTrue)
  , ([97, 110, 100], .KwAnd)
  , ([97, 115], .KwAs)
  , ([97, 115, 115, 101, 114, 116], .KwAssert)
  , ([97, 115, 121, 110, 99], .KwAsync)
  , ([97, 119, 97, 105, 116], .KwAwait)
  , ([98, 114, 101, 97, 107], .KwBreak)
  , ([99, 108, 97, 115, 115], .KwClass)
  , ([99, 111, 110, 116, 105, 110, 117, 101], .KwContinue)
  , ([100, 101, 102], .KwDef)
  , ([100, 101, 108], .KwDel)
  , ([101, 108, 105, 102], .KwElif)
  , ([101, 108, 115, 101], .KwElse)
  , ([101, 120, 99, 101, 112, 116], .KwExcept)
  , ([102, 105, 110, 97, 108, 108, 121], .KwFinally)
  , ([102, 111, 114], .KwFor)
  , ([102, 114, 111, 109], .KwFrom)
  , ([103, 108, 111, 98, 97, 108], .KwGlobal)
  , ([105, 102], .KwIf)
  , ([105, 109, 112, 111, 114, 116], .KwImport)
  , ([105, 110], .KwIn)
  , ([105, 115], .KwIs)
  , ([108, 97, 109, 98, 100, 97], .KwLambda)
  , ([110, 111, 110, 108, 111, 99, 97, 108], .KwNonlocal)
  , ([110, 111, 116], .KwNot)
  , ([111, 114], .KwOr)
  , ([112, 97, 115, 115], .KwPass)
  , ([114, 97, 105, 115, 101], .KwRaise)
  , ([114, 101, 116, 117, 114, 110], .KwReturn)
  , ([116, 114, 121], .KwTry)
  , ([119, 104, 105, 108, 101], .KwWhile)
  , ([119, 105, 116, 104], .KwWith)
  , ([121, 105, 101, 108, 100], .KwYield) ]

theorem keyword_bytes_eq : keywords.map (fun p => (ascii p.1, p.2)) = keyword_bytes := by
  decide +kernel

theorem name_kind_bytes (T : List Nat) :
    name_kind T = match keyword_bytes.find? (fun p => p.1 == T) with
      | some p => p.2
      | none => .Name := by
  unfold name_kind
  rw [← keyword_bytes_eq, List.find?_map]
  simp only [Function.comp_def]
  cases keywords.find? (fun k => ascii k.1 == T) <;> rfl

theorem name_kind_outside (T : List Nat) (h : ¬ (2 ≤ T.length ∧ T.length ≤ 8)) :
    name_kind T = .Name := by
  have hall : keyword_bytes.all (fun p => 2 ≤ p.1.length && p.1.length ≤ 8) = true := by
    decide
  rw [name_kind_bytes, List.find?_eq_none.mpr ?_]
  intro p hp heq
  have hl := List.all_eq_true.mp hall p hp
  rw [beq_iff_eq.mp heq] at hl
  exact h (by simpa using hl)

theorem text_length (source : Slice U8) (start e : Usize) (h2 : e.val ≤ source.length) :
    (text source start e).length = e.val - start.val := by
  rw [text, List.length_take, List.length_drop, specSrc, List.length_map]
  exact Nat.min_eq_left (Nat.sub_le_sub_right h2 _)

def chain : List (List Nat × token.TokenKind) → List Nat → token.TokenKind
  | [], _ => .Name
  | (w, k) :: rest, T => if w == T then k else chain rest T

def letters : List Nat := [70, 78, 84, 97, 98, 99, 100, 101, 102, 103, 105, 108, 110, 111, 112, 114, 116, 119, 121]

theorem chain_find (L : List (List Nat × token.TokenKind)) (T : List Nat) :
    chain L T = match L.find? (fun p => p.1 == T) with
      | some p => p.2
      | none => .Name := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨w, k⟩ := p
    cases h : (w == T) <;> simp [chain, h, ih]

theorem chain_head (L : List (List Nat × token.TokenKind)) (T : List Nat) (x : Nat)
    (h : T.head? = some x) :
    chain L T = chain (L.filter (fun p => p.1.head? == some x)) T := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨w, k⟩ := p
    rw [List.filter_cons]
    by_cases hw : (w.head? == some x) = true
    · simp only [hw, ↓reduceIte, chain, ih]
    · have hne : (w == T) = false := by
        rw [beq_eq_false_iff_ne]
        rintro rfl
        rw [h] at hw
        simp at hw
      simp only [hw, Bool.false_eq_true, ↓reduceIte, chain, hne, ih]

theorem name_kind_head (T : List Nat) (x : Nat) (h : T.head? = some x) :
    name_kind T = chain (keyword_bytes.filter (fun p => p.1.head? == some x)) T := by
  rw [name_kind_bytes, ← chain_find, chain_head keyword_bytes T x h]

theorem name_kind_other (T : List Nat) (x : Nat) (h : T.head? = some x) (hx : x ∉ letters) :
    name_kind T = .Name := by
  rw [name_kind_head T x h]
  have hall : keyword_bytes.all (fun p => p.1.head?.any (fun y => letters.contains y)) = true := by
    decide
  have hnil : keyword_bytes.filter (fun p => p.1.head? == some x) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp hpx
    have hy := List.all_eq_true.1 hall p hp
    simp only [beq_iff_eq] at hpx
    rw [hpx] at hy
    simp only [Option.any_some, List.contains_iff_mem] at hy
    exact hx hy
  rw [hnil]
  rfl

theorem name_kind_70 (T : List Nat) (h : T.head? = some 70) :
    name_kind T = chain [([70, 97, 108, 115, 101], .KwFalse)] T := by
  rw [name_kind_head T 70 h]
  rfl

theorem name_kind_78 (T : List Nat) (h : T.head? = some 78) :
    name_kind T = chain [([78, 111, 110, 101], .KwNone)] T := by
  rw [name_kind_head T 78 h]
  rfl

theorem name_kind_84 (T : List Nat) (h : T.head? = some 84) :
    name_kind T = chain [([84, 114, 117, 101], .KwTrue)] T := by
  rw [name_kind_head T 84 h]
  rfl

theorem name_kind_97 (T : List Nat) (h : T.head? = some 97) :
    name_kind T = chain [([97, 110, 100], .KwAnd), ([97, 115], .KwAs), ([97, 115, 115, 101, 114, 116], .KwAssert), ([97, 115, 121, 110, 99], .KwAsync), ([97, 119, 97, 105, 116], .KwAwait)] T := by
  rw [name_kind_head T 97 h]
  rfl

theorem name_kind_98 (T : List Nat) (h : T.head? = some 98) :
    name_kind T = chain [([98, 114, 101, 97, 107], .KwBreak)] T := by
  rw [name_kind_head T 98 h]
  rfl

theorem name_kind_99 (T : List Nat) (h : T.head? = some 99) :
    name_kind T = chain [([99, 108, 97, 115, 115], .KwClass), ([99, 111, 110, 116, 105, 110, 117, 101], .KwContinue)] T := by
  rw [name_kind_head T 99 h]
  rfl

theorem name_kind_100 (T : List Nat) (h : T.head? = some 100) :
    name_kind T = chain [([100, 101, 102], .KwDef), ([100, 101, 108], .KwDel)] T := by
  rw [name_kind_head T 100 h]
  rfl

theorem name_kind_101 (T : List Nat) (h : T.head? = some 101) :
    name_kind T = chain [([101, 108, 105, 102], .KwElif), ([101, 108, 115, 101], .KwElse), ([101, 120, 99, 101, 112, 116], .KwExcept)] T := by
  rw [name_kind_head T 101 h]
  rfl

theorem name_kind_102 (T : List Nat) (h : T.head? = some 102) :
    name_kind T = chain [([102, 105, 110, 97, 108, 108, 121], .KwFinally), ([102, 111, 114], .KwFor), ([102, 114, 111, 109], .KwFrom)] T := by
  rw [name_kind_head T 102 h]
  rfl

theorem name_kind_103 (T : List Nat) (h : T.head? = some 103) :
    name_kind T = chain [([103, 108, 111, 98, 97, 108], .KwGlobal)] T := by
  rw [name_kind_head T 103 h]
  rfl

theorem name_kind_105 (T : List Nat) (h : T.head? = some 105) :
    name_kind T = chain [([105, 102], .KwIf), ([105, 109, 112, 111, 114, 116], .KwImport), ([105, 110], .KwIn), ([105, 115], .KwIs)] T := by
  rw [name_kind_head T 105 h]
  rfl

theorem name_kind_108 (T : List Nat) (h : T.head? = some 108) :
    name_kind T = chain [([108, 97, 109, 98, 100, 97], .KwLambda)] T := by
  rw [name_kind_head T 108 h]
  rfl

theorem name_kind_110 (T : List Nat) (h : T.head? = some 110) :
    name_kind T = chain [([110, 111, 110, 108, 111, 99, 97, 108], .KwNonlocal), ([110, 111, 116], .KwNot)] T := by
  rw [name_kind_head T 110 h]
  rfl

theorem name_kind_111 (T : List Nat) (h : T.head? = some 111) :
    name_kind T = chain [([111, 114], .KwOr)] T := by
  rw [name_kind_head T 111 h]
  rfl

theorem name_kind_112 (T : List Nat) (h : T.head? = some 112) :
    name_kind T = chain [([112, 97, 115, 115], .KwPass)] T := by
  rw [name_kind_head T 112 h]
  rfl

theorem name_kind_114 (T : List Nat) (h : T.head? = some 114) :
    name_kind T = chain [([114, 97, 105, 115, 101], .KwRaise), ([114, 101, 116, 117, 114, 110], .KwReturn)] T := by
  rw [name_kind_head T 114 h]
  rfl

theorem name_kind_116 (T : List Nat) (h : T.head? = some 116) :
    name_kind T = chain [([116, 114, 121], .KwTry)] T := by
  rw [name_kind_head T 116 h]
  rfl

theorem name_kind_119 (T : List Nat) (h : T.head? = some 119) :
    name_kind T = chain [([119, 104, 105, 108, 101], .KwWhile), ([119, 105, 116, 104], .KwWith)] T := by
  rw [name_kind_head T 119 h]
  rfl

theorem name_kind_121 (T : List Nat) (h : T.head? = some 121) :
    name_kind T = chain [([121, 105, 101, 108, 100], .KwYield)] T := by
  rw [name_kind_head T 121 h]
  rfl

theorem text_head (source : Slice U8) (start e : Usize) (h1 : start.val < e.val)
    (h2 : e.val ≤ source.length) (b : U8) (hb : b = source.val[start.val]'(by scalar_tac)) :
    (text source start e).head? = some b.val := by
  have hlt : start.val < source.val.length := by scalar_tac
  have hpos : e.val - start.val = (e.val - start.val - 1) + 1 := by scalar_tac
  simp only [text, specSrc]
  rw [hpos, List.head?_take, List.head?_drop, List.getElem?_map, List.getElem?_eq_getElem hlt, hb]
  simp

theorem step_chain (source s : Slice U8) (start e : Usize) (K : token.TokenKind) (w : List Nat)
    (L : List (List Nat × token.TokenKind)) (rest : Result token.TokenKind)
    (h1 : start.val ≤ e.val) (h2 : e.val ≤ source.length) (hs : s.val.map (·.val) = w)
    (hrest : rest ⦃ k => k = chain L (text source start e) ⦄) :
    (do
      let b ← word_is source start e s
      if b then ok K else rest) ⦃ k => k = chain ((w, K) :: L) (text source start e) ⦄ := by
  step with word_is_eq source s start e h1 h2 as ⟨b, hb⟩
  rw [hs] at hb
  simp only [chain]
  have hc : (w == text source start e) = (text source start e == w) := by
    cases h : (text source start e == w)
    · rw [beq_eq_false_iff_ne] at h ⊢
      exact fun hh => h hh.symm
    · rw [beq_iff_eq] at h ⊢
      exact h.symm
  rw [hc, ← hb]
  split
  · simp
  · apply WP.spec_mono hrest
    intro k hk
    simp [hk]

theorem one_chain (source word : Slice U8) (start e : Usize) (kind : token.TokenKind) (w : List Nat)
    (h1 : start.val ≤ e.val) (h2 : e.val ≤ source.length) (hs : word.val.map (·.val) = w) :
    one source start e word kind ⦃ k => k = chain [(w, kind)] (text source start e) ⦄ := by
  unfold one
  exact step_chain source word start e kind w [] (ok .Name) h1 h2 hs (by simp [chain])

theorem keyword_eq (source : Slice U8) (start e : Usize) (h1 : start.val < e.val)
    (h2 : e.val ≤ source.length) :
    keyword source start e ⦃ k => k = name_kind (text source start e) ⦄ := by
  unfold keyword
  step as ⟨len, hlen⟩
  have skip : ¬ (2 ≤ len.val ∧ len.val ≤ 8) →
      token.TokenKind.Name = name_kind (text source start e) := by
    intro ho
    apply Eq.symm
    apply name_kind_outside
    rwa [text_length _ _ _ h2, ← hlen]
  split
  case isFalse =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact skip (by scalar_tac)
  split
  case isFalse =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact skip (by scalar_tac)
  simp only [bind_ok, ↓reduceIte]
  step as ⟨b, hb⟩
  split
  case h_1 =>
    rw [name_kind_70 _ (text_head source start e h1 h2 _ hb)]
    step as ⟨s0, hs0⟩
    exact one_chain source s0 start e _ _ (Nat.le_of_lt h1) h2 (by simp [hs0])
  case h_2 =>
    rw [name_kind_78 _ (text_head source start e h1 h2 _ hb)]
    step as ⟨s0, hs0⟩
    exact one_chain source s0 start e _ _ (Nat.le_of_lt h1) h2 (by simp [hs0])
  case h_3 =>
    rw [name_kind_84 _ (text_head source start e h1 h2 _ hb)]
    step as ⟨s0, hs0⟩
    exact one_chain source s0 start e _ _ (Nat.le_of_lt h1) h2 (by simp [hs0])
  case h_4 =>
    rw [name_kind_97 _ (text_head source start e h1 h2 _ hb)]
    unfold keyword_a
    step as ⟨s0, hs0⟩
    apply step_chain source s0 start e _ _ _ _ (Nat.le_of_lt h1) h2 (by simp [hs0])
    step as ⟨s1, hs1⟩
    apply step_chain source s1 start e _ _ _ _ (Nat.le_of_lt h1) h2 (by simp [hs1])
    step as ⟨s2, hs2⟩
    apply step_chain source s2 start e _ _ _ _ (Nat.le_of_lt h1) h2 (by simp [hs2])
    step as ⟨s3, hs3⟩
    apply step_chain source s3 start e _ _ _ _ (Nat.le_of_lt h1) h2 (by simp [hs3])
    step as ⟨s4, hs4⟩
    exact one_chain source s4 start e _ _ (Nat.le_of_lt h1) h2 (by simp [hs4])
  case h_5 =>
    rw [name_kind_98 _ (text_head source start e h1 h2 _ hb)]
    step as ⟨s0, hs0⟩
    exact one_chain source s0 start e _ _ (Nat.le_of_lt h1) h2 (by simp [hs0])
  case h_6 =>
    rw [name_kind_99 _ (text_head source start e h1 h2 _ hb)]
    unfold keyword_c
    step as ⟨s0, hs0⟩
    apply step_chain source s0 start e _ _ _ _ (Nat.le_of_lt h1) h2 (by simp [hs0])
    step as ⟨s1, hs1⟩
    exact one_chain source s1 start e _ _ (Nat.le_of_lt h1) h2 (by simp [hs1])
  case h_7 =>
    rw [name_kind_100 _ (text_head source start e h1 h2 _ hb)]
    unfold keyword_d
    step as ⟨s0, hs0⟩
    apply step_chain source s0 start e _ _ _ _ (Nat.le_of_lt h1) h2 (by simp [hs0])
    step as ⟨s1, hs1⟩
    exact one_chain source s1 start e _ _ (Nat.le_of_lt h1) h2 (by simp [hs1])
  case h_8 =>
    rw [name_kind_101 _ (text_head source start e h1 h2 _ hb)]
    unfold keyword_e
    step as ⟨s0, hs0⟩
    apply step_chain source s0 start e _ _ _ _ (Nat.le_of_lt h1) h2 (by simp [hs0])
    step as ⟨s1, hs1⟩
    apply step_chain source s1 start e _ _ _ _ (Nat.le_of_lt h1) h2 (by simp [hs1])
    step as ⟨s2, hs2⟩
    exact one_chain source s2 start e _ _ (Nat.le_of_lt h1) h2 (by simp [hs2])
  case h_9 =>
    rw [name_kind_102 _ (text_head source start e h1 h2 _ hb)]
    unfold keyword_f
    step as ⟨s0, hs0⟩
    apply step_chain source s0 start e _ _ _ _ (Nat.le_of_lt h1) h2 (by simp [hs0])
    step as ⟨s1, hs1⟩
    apply step_chain source s1 start e _ _ _ _ (Nat.le_of_lt h1) h2 (by simp [hs1])
    step as ⟨s2, hs2⟩
    exact one_chain source s2 start e _ _ (Nat.le_of_lt h1) h2 (by simp [hs2])
  case h_10 =>
    rw [name_kind_103 _ (text_head source start e h1 h2 _ hb)]
    step as ⟨s0, hs0⟩
    exact one_chain source s0 start e _ _ (Nat.le_of_lt h1) h2 (by simp [hs0])
  case h_11 =>
    rw [name_kind_105 _ (text_head source start e h1 h2 _ hb)]
    unfold keyword_i
    step as ⟨s0, hs0⟩
    apply step_chain source s0 start e _ _ _ _ (Nat.le_of_lt h1) h2 (by simp [hs0])
    step as ⟨s1, hs1⟩
    apply step_chain source s1 start e _ _ _ _ (Nat.le_of_lt h1) h2 (by simp [hs1])
    step as ⟨s2, hs2⟩
    apply step_chain source s2 start e _ _ _ _ (Nat.le_of_lt h1) h2 (by simp [hs2])
    step as ⟨s3, hs3⟩
    exact one_chain source s3 start e _ _ (Nat.le_of_lt h1) h2 (by simp [hs3])
  case h_12 =>
    rw [name_kind_108 _ (text_head source start e h1 h2 _ hb)]
    step as ⟨s0, hs0⟩
    exact one_chain source s0 start e _ _ (Nat.le_of_lt h1) h2 (by simp [hs0])
  case h_13 =>
    rw [name_kind_110 _ (text_head source start e h1 h2 _ hb)]
    unfold keyword_n
    step as ⟨s0, hs0⟩
    apply step_chain source s0 start e _ _ _ _ (Nat.le_of_lt h1) h2 (by simp [hs0])
    step as ⟨s1, hs1⟩
    exact one_chain source s1 start e _ _ (Nat.le_of_lt h1) h2 (by simp [hs1])
  case h_14 =>
    rw [name_kind_111 _ (text_head source start e h1 h2 _ hb)]
    step as ⟨s0, hs0⟩
    exact one_chain source s0 start e _ _ (Nat.le_of_lt h1) h2 (by simp [hs0])
  case h_15 =>
    rw [name_kind_112 _ (text_head source start e h1 h2 _ hb)]
    step as ⟨s0, hs0⟩
    exact one_chain source s0 start e _ _ (Nat.le_of_lt h1) h2 (by simp [hs0])
  case h_16 =>
    rw [name_kind_114 _ (text_head source start e h1 h2 _ hb)]
    unfold keyword_r
    step as ⟨s0, hs0⟩
    apply step_chain source s0 start e _ _ _ _ (Nat.le_of_lt h1) h2 (by simp [hs0])
    step as ⟨s1, hs1⟩
    exact one_chain source s1 start e _ _ (Nat.le_of_lt h1) h2 (by simp [hs1])
  case h_17 =>
    rw [name_kind_116 _ (text_head source start e h1 h2 _ hb)]
    step as ⟨s0, hs0⟩
    exact one_chain source s0 start e _ _ (Nat.le_of_lt h1) h2 (by simp [hs0])
  case h_18 =>
    rw [name_kind_119 _ (text_head source start e h1 h2 _ hb)]
    unfold keyword_w
    step as ⟨s0, hs0⟩
    apply step_chain source s0 start e _ _ _ _ (Nat.le_of_lt h1) h2 (by simp [hs0])
    step as ⟨s1, hs1⟩
    exact one_chain source s1 start e _ _ (Nat.le_of_lt h1) h2 (by simp [hs1])
  case h_19 =>
    rw [name_kind_121 _ (text_head source start e h1 h2 _ hb)]
    step as ⟨s0, hs0⟩
    exact one_chain source s0 start e _ _ (Nat.le_of_lt h1) h2 (by simp [hs0])
  case h_20 =>
    rename_i _ n70 n78 n84 n97 n98 n99 n100 n101 n102 n103 n105 n108 n110 n111 n112 n114 n116 n119 n121
    simp only [WP.spec_ok]
    have hx : b.val ∉ letters := by
      simp only [letters, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => n70 (UScalar.eq_of_val_eq h), fun h => n78 (UScalar.eq_of_val_eq h), fun h => n84 (UScalar.eq_of_val_eq h), fun h => n97 (UScalar.eq_of_val_eq h), fun h => n98 (UScalar.eq_of_val_eq h), fun h => n99 (UScalar.eq_of_val_eq h), fun h => n100 (UScalar.eq_of_val_eq h), fun h => n101 (UScalar.eq_of_val_eq h), fun h => n102 (UScalar.eq_of_val_eq h), fun h => n103 (UScalar.eq_of_val_eq h), fun h => n105 (UScalar.eq_of_val_eq h), fun h => n108 (UScalar.eq_of_val_eq h), fun h => n110 (UScalar.eq_of_val_eq h), fun h => n111 (UScalar.eq_of_val_eq h), fun h => n112 (UScalar.eq_of_val_eq h), fun h => n114 (UScalar.eq_of_val_eq h), fun h => n116 (UScalar.eq_of_val_eq h), fun h => n119 (UScalar.eq_of_val_eq h), fun h => n121 (UScalar.eq_of_val_eq h)⟩
    exact (name_kind_other _ b.val (text_head source start e h1 h2 b hb) hx).symm

theorem keyword_spec_eq (source : Slice U8) (start e : Usize) (h1 : start.val < e.val)
    (h2 : e.val ≤ source.length) :
    keyword source start e ⦃ k =>
      k = name_kind (((specSrc source).drop start.val).take (e.val - start.val)) ⦄ :=
  keyword_eq source start e h1 h2

end seedbed_python.lexer.keywords

namespace Spec.Lexical

open Re

theorem NAME_longest_nil : NAME.longest [] = none := rfl

theorem NAME_longest_cons (c : Nat) (w : List Nat) :
    NAME.longest (c :: w) =
      if name_start c then some ((w.takeWhile name_continue).length + 1) else none := by
  rw [show NAME = seq (char name_start) (star (char name_continue)) from rfl,
    longest_seq_char_cons, longest_star_char]
  rfl

end Spec.Lexical
