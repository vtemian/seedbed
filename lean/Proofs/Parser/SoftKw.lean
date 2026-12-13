import Proofs.Parser.ListSpec
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem same_text_loop_iff (source : Slice U8) (i : Usize) (word : Slice U8) (index : Usize)
    (hi : index.val ≤ word.length) (h : i.val + word.length ≤ source.length) :
    same_text_loop source i word index ⦃ b => b = true ↔
      ∀ j, index.val ≤ j → j < word.length → source.val[i.val + j]? = word.val[j]? ⦄ := by
  unfold same_text_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    split
    · rename_i hne
      simp only [WP.spec_ok]
      constructor
      · intro hb; cases hb
      · intro hall
        apply absurd (hall index.val (Nat.le_refl _) (by scalar_tac))
        have e1 : source.val[i.val + index.val]? = some i3 := by
          rw [hi3, List.getElem?_eq_getElem (by scalar_tac)]
          simp only [hi2]
        have e2 : word.val[index.val]? = some i4 := by
          rw [hi4, List.getElem?_eq_getElem (by scalar_tac)]
        rw [e1, e2]
        intro hh
        have := Option.some.inj hh
        rw [this] at hne
        simp at hne
    · rename_i heq
      step as ⟨index1, hindex1⟩
      step with same_text_loop_iff source i word index1 (by scalar_tac) h as ⟨b, hb⟩
      constructor
      · intro hbt j hj hjl
        rcases Nat.eq_or_lt_of_le hj with e | e
        · rw [← e]
          have e1 : source.val[i.val + index.val]? = some i3 := by
            rw [hi3, List.getElem?_eq_getElem (by scalar_tac)]
            simp only [hi2]
          have e2 : word.val[index.val]? = some i4 := by
            rw [hi4, List.getElem?_eq_getElem (by scalar_tac)]
          rw [e1, e2]
          have : i3 = i4 := UScalar.eq_of_val_eq (by simpa using heq)
          rw [this]
        · exact hb.mp hbt j (by scalar_tac) hjl
      · intro hall
        apply hb.mpr
        intro j hj hjl
        exact hall j (by scalar_tac) hjl
  · rename_i hge
    simp only [WP.spec_ok]
    constructor
    · intro _ j hj hjl
      scalar_tac
    · intro _; trivial
termination_by word.length - index.val
decreasing_by scalar_decr_tac


theorem same_text_iff (source : Slice U8) (range : text.TextRange) (word : Slice U8) :
    same_text source range word ⦃ b => b = true ↔
      (range.start.val ≤ range.«end».val ∧ range.«end».val ≤ source.length ∧
        range.«end».val - range.start.val = word.length ∧
        ∀ j, j < word.length → source.val[range.start.val + j]? = word.val[j]?) ⦄ := by
  unfold same_text
  split
  · rename_i h
    simp only [WP.spec_ok]
    constructor
    · intro hb; cases hb
    · intro hall; scalar_tac
  · rename_i h1
    dsimp only
    split
    · rename_i h2
      simp only [WP.spec_ok]
      constructor
      · intro hb; cases hb
      · intro hall; scalar_tac
    · rename_i h2
      step as ⟨i1, hi1⟩
      split
      · rename_i h3
        simp only [WP.spec_ok]
        constructor
        · intro hb; cases hb
        · intro hall
          obtain ⟨-, -, hlen, -⟩ := hall
          have e : i1 = word.len := UScalar.eq_of_val_eq (by
            have : i1.val = word.length := by scalar_tac
            rw [this]
            simp [Slice.len])
          rw [e] at h3
          simp at h3
      · rename_i h3
        have h3' : i1.val = word.length := by
          simpa using h3
        step with same_text_loop_iff source range.start word 0#usize (by scalar_tac) (by scalar_tac) as ⟨b, hb⟩
        constructor
        · intro hbt
          refine ⟨by scalar_tac, by scalar_tac, by scalar_tac, fun j hj => ?_⟩
          exact hb.mp hbt j (by scalar_tac) hj
        · rintro ⟨-, -, -, hall⟩
          exact hb.mpr (fun j _ hj => hall j hj)

theorem textOf_iff (L W : List U8) (start n : Nat) (hn : start + n ≤ L.length) :
    ((L.map (fun b => b.val)).drop start).take n = W.map (fun b => b.val) ↔
      n = W.length ∧ ∀ j, j < W.length → L[start + j]? = W[j]? := by
  constructor
  · intro h
    have hl := congrArg List.length h
    simp only [List.length_take, List.length_drop, List.length_map] at hl
    have hnW : n = W.length := by scalar_tac
    refine ⟨hnW, fun j hj => ?_⟩
    have hj' := congrFun (congrArg (fun l => fun i => l[i]?) h) j
    simp only [List.getElem?_take, List.getElem?_drop, List.getElem?_map] at hj'
    have hjn : j < n := by scalar_tac
    simp only [hjn, ↓reduceIte] at hj'
    cases e1 : L[start + j]? with
    | none => cases e2 : W[j]? <;> simp_all
    | some a =>
      cases e2 : W[j]? with
      | none => simp_all
      | some b =>
        simp only [e1, e2, Option.map_some] at hj'
        have := Option.some.inj hj'
        rw [UScalar.eq_of_val_eq this]
  · rintro ⟨hnW, hall⟩
    apply List.ext_getElem?
    intro j
    simp only [List.getElem?_take, List.getElem?_drop, List.getElem?_map]
    by_cases hj : j < n
    · simp only [hj, ↓reduceIte]
      rw [hall j (by scalar_tac)]
    · simp only [hj, ↓reduceIte]
      have : W[j]? = none := List.getElem?_eq_none (by scalar_tac)
      rw [this]
      rfl


theorem at_soft_keyword_iff (toks : alloc.vec.Vec token.Token) (source : Slice U8) (s : Parser) (pos : Usize)
    (word : Slice U8) (hg : Good toks s) :
    at_soft_keyword source s pos word ⦃ b => b = true ↔
      Spec.softAt (specSrc source) (specToks toks) pos.val (word.val.map (fun u => u.val)) = true ⦄ := by
  have ht := hg.1
  unfold at_soft_keyword
  step with at_kind_spec s pos .Name (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨b, hb⟩
  split
  · rename_i hbt
    obtain ⟨hlt, hkn⟩ := hb.mp hbt
    step as ⟨t, htt⟩
    step with same_text_iff source t.range word as ⟨b2, hb2⟩
    subst ht
    have hq : (specToks s.tokens)[pos.val]? = some (specTok s.tokens.val[pos.val]) := by
      simp [specToks, hlt]
    have htk : t = s.tokens.val[pos.val] := by
      rw [htt]
    subst htk
    simp only [Spec.softAt, hq, hkn, specTok, specSrc, Spec.textOf, Bool.and_eq_true, decide_eq_true_eq,
      decide_true, Bool.true_and]
    rw [hb2]
    simp only [decide_eq_true_eq, List.length_map]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      exact decide_eq_true ((textOf_iff source.val word.val _ _ (by scalar_tac)).mpr ⟨h3, h4⟩)
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h3' := (textOf_iff source.val word.val _ _ (by scalar_tac)).mp (of_decide_eq_true h3)
      exact ⟨h1, h2, h3'.1, h3'.2⟩
  · rename_i hbt
    subst ht
    simp only [WP.spec_ok]
    constructor
    · intro h; cases h
    · intro hs
      exfalso
      apply hbt
      apply hb.mpr
      unfold Spec.softAt at hs
      cases hq : (specToks s.tokens)[pos.val]? with
      | none => simp [hq] at hs
      | some t0 =>
        simp only [hq, Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp (by simpa [specToks, List.getElem?_map] using hq)
        obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp ha
        refine ⟨hlt, ?_⟩
        rw [hget]
        simpa [specTok] using hs.1.1.1

end seedbed_python.parser
