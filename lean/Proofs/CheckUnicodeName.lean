import Proofs.CheckBase
import Proofs.CheckUnicodeValue
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

theorem unicode_edge_eq (index : Usize) :
    check.unicode_edge index ⦃ r => r.val = Spec.Check.unicodeEdge index.val ⦄ := by
  unfold check.unicode_edge Spec.Check.unicodeEdge
  split
  · have large : index.val ≥ 81920 := by scalar_tac
    simp [large]
  · have small : ¬ index.val ≥ 81920 := by scalar_tac
    rw [ite_eq_right small]
    step as ⟨row, hr⟩
    step as ⟨group, hg⟩
    step as ⟨column, hc⟩
    step as ⟨page, hp⟩
    step as ⟨word, hw⟩
    step as ⟨lane, hl⟩
    step as ⟨shift, hs⟩
    step as ⟨part, hv, _⟩
    have read : Spec.Check.unicodeWord row.val column.val = word.val := by
      have r : row.val < check.unicode.PAGES.val.length := by scalar_tac
      have c : column.val < page.val.length := by scalar_tac
      unfold Spec.Check.unicodeWord
      rw [List.getElem?_eq_getElem r, ← hp]
      simp only [List.getElem?_eq_getElem c, hw]
    apply WP.spec_mono (unicode_value_eq part)
    intro value h
    rw [h, hv, Nat.shiftRight_eq_div_pow, ← read, hr, hc, hg, hs, hl]

private theorem lowercase_key (byte : Usize) :
    (if 97#usize ≤ byte then if byte ≤ 122#usize then ok true else ok false else ok false) =
      ok (decide (97 ≤ byte.val ∧ byte.val ≤ 122)) := by
  split_ifs
  · have low : 97 ≤ byte.val ∧ byte.val ≤ 122 := by scalar_tac
    simp [low]
  · have high : ¬ byte.val ≤ 122 := by scalar_tac
    simp [high]
  · have low : ¬ 97 ≤ byte.val := by scalar_tac
    simp [low]

theorem unicode_move_eq (state : Usize) (letter : U8) :
    check.unicode_move state letter ⦃ r => r.val = Spec.Check.unicodeMove state.val letter.val ⦄ := by
  unfold check.unicode_move Spec.Check.unicodeMove
  split
  · have large : state.val ≥ 81920 := by scalar_tac
    simp [large]
  · have small : ¬ state.val ≥ 81920 := by scalar_tac
    rw [ite_eq_right small]
    step as ⟨byte, hb⟩
    rw [lowercase_key, bind_ok]
    have key_eq :
        (if decide (97 ≤ byte.val ∧ byte.val ≤ 122) then byte - 32#usize else ok byte) ⦃ k =>
          k.val = (if 97 ≤ letter.val ∧ letter.val ≤ 122 then letter.val - 32 else letter.val) ∧
          k.val ≤ 255 ⦄ := by
      simp only [decide_eq_true_eq, hb]
      split
      · step as ⟨k, hk⟩
        scalar_tac
      · simp only [WP.spec_ok]
        scalar_tac
    apply WP.spec_bind key_eq
    intro key hkey
    obtain ⟨hk, bound⟩ := hkey
    step as ⟨i, hi⟩
    step with unicode_edge_eq i as ⟨edge, he⟩
    step as ⟨tag, ht⟩
    have ht' : tag.val = edge.val % 256 := ht
    simp only [← hk, ← hi, ← he, ← ht']
    split
    next hit =>
      have same : tag.val = key.val := UScalar.val_eq_of_eq hit
      step as ⟨result, hr⟩
      rw [ite_eq_left same]
      exact hr
    next miss =>
      have diff : tag.val ≠ key.val := fun h => miss (UScalar.eq_of_val_eq h)
      simp [diff]

theorem unicode_name_loop_eq (source : Slice U8) (stop : Usize) (n : Nat) :
    ∀ (state pos : Usize), stop.val - pos.val = n →
    check.unicode_name_loop source stop state pos ⦃ r =>
      r = Spec.Check.unicodeTail (parser.specSrc source) n pos.val state.val ⦄ := by
  induction n with
  | zero =>
    intro state pos hn
    have done : ¬ pos < stop := by scalar_tac
    unfold check.unicode_name_loop
    simp only [done, ↓reduceIte, WP.spec_ok, Spec.Check.unicodeTail]
    rfl
  | succ n ih =>
    intro state pos hn
    have more : pos < stop := by scalar_tac
    unfold check.unicode_name_loop
    simp only [more, ↓reduceIte]
    step with byte_at_eq source pos as ⟨b, hb⟩
    step with unicode_move_eq state b as ⟨s, hs⟩
    unfold Spec.Check.byteAt at hb
    simp only [Spec.Check.unicodeTail, ← hb, ← hs]
    split
    · have zero : s.val = 0 := by scalar_tac
      simp [zero]
    · have nz : s.val ≠ 0 := by scalar_tac
      step as ⟨nextPos, hp⟩
      simpa only [nz, ↓reduceIte, hp] using ih s nextPos (by scalar_tac)

theorem unicode_name_eq (source : Slice U8) (start stop : Usize) :
    check.unicode_name source start stop ⦃ r =>
      r = Spec.Check.unicodeName (parser.specSrc source) start.val stop.val ⦄ :=
  unicode_name_loop_eq source stop _ check.unicode.ROOT start rfl

end seedbed_python.checkpass
