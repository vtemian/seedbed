import Proofs.Lexical.StringKind
open Aeneas Aeneas.Std Result

namespace seedbed_python.lexer.string

open parser Proofs.Lexical.Strings Spec.Lexical

theorem getD_bang (source : Slice U8) (i : Nat) :
    (source.val[i]!).val = (specSrc source).getD i 0 := by
  rcases Nat.lt_or_ge i source.length with h | h
  · rw [lexer.cursor.getElem!_of_lt _ _ (by scalar_tac), byte_getD source i (by scalar_tac)]
  · rw [lexer.cursor.getElem!_eq_zero source i h]
    have : (specSrc source).length ≤ i := by
      simp only [specSrc, List.length_map]
      scalar_tac
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none this]

theorem drop_getD (s : List Nat) (j q : Nat) (rest : List Nat) (h : s.drop j = q :: rest)
    (k : Nat) : s.getD (j + 1 + k) 0 = rest.getD k 0 := by
  have e : rest = s.drop (j + 1) := by
    rw [← List.drop_drop, h, List.drop_succ_cons, List.drop_zero]
  rw [e, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem lex_string_eq (source : Slice U8) (start quote_at : Usize) (pfx : U8)
    (hp : scan_prefix source start = ok (quote_at, pfx))
    (hq : (specSrc source).getD quote_at.val 0 = 39 ∨ (specSrc source).getD quote_at.val 0 = 34) :
    lex_string source start quote_at pfx ⦃ r =>
      specEnd r = (strings (specSrc source) start.val).map Spec.Tok.stop ⦄ := by
  have hs := scan_prefix_eq source start
  rw [hp, WP.spec_ok] at hs
  obtain ⟨hqa, hpf⟩ := hs
  generalize hqv : (specSrc source).getD quote_at.val 0 = q at hq
  have hq0 : 0 < q := by rcases hq with h | h <;> rw [h] <;> decide
  have hlt : quote_at.val < source.length := lexer.name.lt_of_getD source _ (by rw [hqv]; exact hq0)
  have hslen : quote_at.val < (specSrc source).length := by
    simp only [specSrc, List.length_map]
    scalar_tac
  have hcons : (specSrc source).drop quote_at.val = q :: (specSrc source).drop (quote_at.val + 1) := by
    rw [← hqv]
    exact drop_getD_cons _ quote_at.val hslen
  have hw : (specSrc source).drop (start.val + (string_prefix ((specSrc source).drop start.val)).length) =
      q :: (specSrc source).drop (quote_at.val + 1) := by
    rw [← hqa]
    exact hcons
  rw [strings_eq _ _ q hq _ hw, ← hqa]
  unfold lex_string
  step with literal_prefix_eq pfx _ hpf as ⟨o, ho⟩
  cases hi : incompatible_prefix (string_prefix ((specSrc source).drop start.val))
  · rw [hi] at ho
    simp only [Bool.false_eq_true, ↓reduceIte] at ho ⊢
    cases o with
    | none => simp at ho
    | some kind =>
      simp only [Option.map_some, Option.some.injEq] at ho
      rw [← ho]
      dsimp only
      step as ⟨quote, hquote⟩
      have hqq : quote.val = q := by
        rw [hquote, ← hqv]
        exact byte_getD source _ (by scalar_tac)
      step as ⟨i, hi1⟩
      step with lexer.cursor.byte_at_eq_spec as ⟨i1, hi1v⟩
      have hd1 : i1.val = ((specSrc source).drop (quote_at.val + 1)).getD 0 0 := by
        rw [hi1v, getD_bang, hi1]
        exact drop_getD _ _ _ _ hcons 0
      have hsingle : scan_single source quote_at kind ⦃ r => specEnd r =
          res (bytes_of kind) (shortstring q) quote_at.val quote_at.val
            (q :: (specSrc source).drop (quote_at.val + 1)) ⦄ := by
        apply WP.spec_mono (scan_single_eq source quote_at kind q hqv hq)
        intro r hr
        rw [hr, short_open (bytes_of kind) q hq]
      split
      · rename_i heq
        have hr0 : ((specSrc source).drop (quote_at.val + 1)).getD 0 0 = q := by
          rw [← hd1, ← hqq, heq]
        have hlt1 : quote_at.val + 1 < source.length := lexer.name.lt_of_getD source _ (by
          rw [show quote_at.val + 1 = quote_at.val + 1 + 0 from rfl, drop_getD _ _ _ _ hcons 0, hr0]
          exact hq0)
        step as ⟨i2, hi2⟩
        step with lexer.cursor.byte_at_eq_spec as ⟨i3, hi3v⟩
        have hd2 : i3.val = ((specSrc source).drop (quote_at.val + 1)).getD 1 0 := by
          rw [hi3v, getD_bang, hi2]
          exact drop_getD _ _ _ _ hcons 1
        split
        · rename_i heq2
          have hr1 : ((specSrc source).drop (quote_at.val + 1)).getD 1 0 = q := by
            rw [← hd2, ← hqq, heq2]
          have g1 : (specSrc source).getD (quote_at.val + 1) 0 = q := by
            rw [show quote_at.val + 1 = quote_at.val + 1 + 0 from rfl, drop_getD _ _ _ _ hcons 0, hr0]
          have g2 : (specSrc source).getD (quote_at.val + 1 + 1) 0 = q := by
            rw [drop_getD _ _ _ _ hcons 1, hr1]
          have hlt2 : quote_at.val + 2 < source.length :=
            lexer.name.lt_of_getD source _ (by rw [show quote_at.val + 2 = quote_at.val + 1 + 1 from rfl, g2]; exact hq0)
          have hcons2 : (specSrc source).drop (quote_at.val + 1) =
              q :: q :: (specSrc source).drop (quote_at.val + 1 + 1 + 1) := by
            have l1 : quote_at.val + 1 < (specSrc source).length := by
              simp only [specSrc, List.length_map]
              scalar_tac
            have l2 : quote_at.val + 1 + 1 < (specSrc source).length := by
              simp only [specSrc, List.length_map]
              scalar_tac
            rw [drop_getD_cons _ (quote_at.val + 1) l1, drop_getD_cons _ (quote_at.val + 1 + 1) l2, g1, g2]
          rw [decide_eq_true ⟨hr0, hr1⟩]
          apply WP.spec_mono (scan_triple_eq source quote_at kind q hqv hq hlt2)
          intro r hr
          rw [hr, hcons2]
          simp only [stringcontent, ↓reduceIte]
          rw [long_open (bytes_of kind) q hq]
        · rename_i hne2
          have hn : ¬(((specSrc source).drop (quote_at.val + 1)).getD 0 0 = q ∧
              ((specSrc source).drop (quote_at.val + 1)).getD 1 0 = q) := by
            rintro ⟨_, h2⟩
            apply hne2
            apply UScalar.eq_of_val_eq
            rw [hd2, hqq, h2]
          rw [decide_eq_false hn]
          simp only [stringcontent, Bool.false_eq_true, ↓reduceIte]
          exact hsingle
      · rename_i hne
        have hn : ¬(((specSrc source).drop (quote_at.val + 1)).getD 0 0 = q ∧
            ((specSrc source).drop (quote_at.val + 1)).getD 1 0 = q) := by
          rintro ⟨h1, _⟩
          apply hne
          apply UScalar.eq_of_val_eq
          rw [hd1, hqq, h1]
        rw [decide_eq_false hn]
        simp only [stringcontent, Bool.false_eq_true, ↓reduceIte]
        exact hsingle
  · rw [hi] at ho
    simp only [↓reduceIte] at ho ⊢
    cases o with
    | none => simp [specEnd, specErr]
    | some kind => simp at ho

end seedbed_python.lexer.string
