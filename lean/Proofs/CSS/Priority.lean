import Proofs.CSS.Spelling
import Proofs.CSS.Token
import Spec.CSS.Priority
open Aeneas Aeneas.Std Result

namespace Spec.CSS

theorem skipTrivia_step {ts : List Token} {i : Nat} {t : Token} (hit : ts[i]? = some t) :
    skipTrivia ts i = if trivia t.kind then skipTrivia ts (i + 1) else i := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp hit
  unfold skipTrivia
  rw [List.drop_eq_getElem_cons lt, List.takeWhile_cons]
  split <;> simp [Nat.add_assoc, Nat.add_comm 1]

end Spec.CSS

namespace seedbed_css

theorem token_hit (ts : Slice token.Token) (i : Usize) (t : token.Token)
    (lt : i.val < ts.length) (eq : t = ts.val[i.val]) :
    (ts.val.map specToken)[i.val]? = some (specToken t) := by
  rw [List.getElem?_map, List.getElem?_eq_getElem lt, ← eq]
  rfl

namespace priority

@[step]
theorem trivia_spec (k : token.CssKind) :
    trivia k ⦃ r => r = Spec.CSS.trivia (specKind k) ⦄ := by
  cases k <;> simp [trivia, Spec.CSS.trivia, specKind]

theorem skip_trivia_loop_spec (ts : Slice token.Token) (i : Usize) :
    skip_trivia_loop ts i ⦃ r => r.val = Spec.CSS.skipTrivia (ts.val.map specToken) i.val ⦄ := by
  unfold skip_trivia_loop
  dsimp only
  split
  · step as ⟨t, ht⟩
    step as ⟨b, hb⟩
    rw [Spec.CSS.skipTrivia_step (token_hit ts i t (by scalar_tac) ht)]
    simp only [specToken, ← hb]
    split
    · step as ⟨j, hj⟩
      rw [← hj]
      exact skip_trivia_loop_spec ts j
    · simp
  · rw [Spec.CSS.skipTrivia, List.drop_eq_nil_of_le (by simp; scalar_tac)]
    simp
termination_by ts.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem skip_trivia_spec (ts : Slice token.Token) (i : Usize) :
    skip_trivia ts i ⦃ r => r.val = Spec.CSS.skipTrivia (ts.val.map specToken) i.val ⦄ :=
  skip_trivia_loop_spec ts i

@[step]
theorem item_end_spec (ts : Slice token.Token) (i : Usize) :
    item_end ts i ⦃ r => r = Spec.CSS.itemEnd (ts.val.map specToken) i.val ⦄ := by
  unfold item_end Spec.CSS.itemEnd
  dsimp only
  split
  · rw [List.getElem?_eq_none (by simp; scalar_tac)]
    simp
  · step as ⟨t, ht⟩
    rw [token_hit ts i t (by scalar_tac) ht]
    cases h : t.kind <;> simp [specToken, h, specKind]

@[step]
theorem bang_spec (src : Slice U8) (t : token.Token) :
    bang src t ⦃ b => b = Spec.CSS.bang (specSource src) (specToken t) ⦄ := by
  cases h : t.kind <;> simp [bang, Spec.CSS.bang, specToken, h, specKind]
  step as ⟨s, hs⟩
  simp [← hs, specScalar, u32_eq_iff]
  exact Bool.eq_iff_iff.mpr (by simp)

@[step]
theorem priority_word_spec (src : Slice U8) (t : token.Token) :
    priority_word src t ⦃ b => b = Spec.CSS.priorityWord (specSource src) (specToken t) ⦄ := by
  cases h : t.kind <;> simp [priority_word, Spec.CSS.priorityWord, specToken, h, specKind, lift]
  step as ⟨b, hb⟩
  exact hb

@[step]
theorem is_important_spec (src : Slice U8) (ts : Slice token.Token) (i : Usize) :
    is_important src ts i ⦃ b =>
      b = Spec.CSS.important (specSource src) (ts.val.map specToken) i.val ⦄ := by
  unfold is_important Spec.CSS.important
  dsimp only
  split
  · rw [List.getElem?_eq_none (by simp; scalar_tac)]
    simp
  · step as ⟨t, ht⟩
    step as ⟨b, hb⟩
    rw [token_hit ts i t (by scalar_tac) ht]
    dsimp only
    rw [← hb]
    split
    case isFalse bad => split <;> simp [bad]
    next good =>
      step as ⟨j, hj⟩
      step as ⟨word, hw⟩
      simp only [good, ← hj, ← hw, Bool.true_and]
      split
      · step as ⟨w, hit⟩
        step as ⟨c, hc⟩
        rw [token_hit ts word w (by scalar_tac) hit]
        simp only [← hc]
        split
        next yes =>
          step as ⟨k, hk⟩
          step as ⟨stop, hs⟩
          simp only [yes, Bool.true_and, ← hk, ← hs]
          exact item_end_spec ts stop
        next no => simp [no]
      · rw [List.getElem?_eq_none (by simp; scalar_tac)]
        simp

end priority
end seedbed_css
