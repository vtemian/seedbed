import Proofs.PHP.Opening
import Spec.PHP.Html
open Aeneas Aeneas.Std Result

namespace seedbed_php.tags

theorem html_end_loop_spec (src : Slice U8) (pos : Usize) :
    html_end_loop src pos ⦃ r => r.val = Spec.PHP.htmlEnd (specSource src) pos.val ⦄ := by
  unfold html_end_loop
  dsimp only
  have len : (specSource src).length = src.length := by simp [specSource]
  split
  · have hp : pos.val < (specSource src).length := by scalar_tac
    step as ⟨b, hb⟩
    split
    · step as ⟨o, ho⟩
      rw [Spec.PHP.htmlEnd_step hp, ← ho]
      cases o with
      | some => simp
      | none =>
        simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, ite_false]
        step as ⟨next, hn⟩
        rw [← show next.val = pos.val + 1 by scalar_tac]
        exact html_end_loop_spec src next
    next miss =>
      have byte : (specSource src)[pos.val] = b.val := by simp [specSource, hb]
      have ne : (specSource src)[pos.val] ≠ 60 := by
        rw [byte]
        exact fun h => miss (UScalar.eq_of_val_eq h)
      rw [Spec.PHP.htmlEnd_skip hp ne]
      step as ⟨next, hn⟩
      rw [← show next.val = pos.val + 1 by scalar_tac]
      exact html_end_loop_spec src next
  · have hp : (specSource src).length ≤ pos.val := by scalar_tac
    simp [Spec.PHP.htmlEnd, List.drop_eq_nil_of_le hp, Spec.PHP.htmlWidth]
termination_by (specSource src).length - pos.val
decreasing_by all_goals scalar_tac

@[step]
theorem html_end_spec (src : Slice U8) (pos : Usize) :
    html_end src pos ⦃ r => r.val = Spec.PHP.htmlEnd (specSource src) pos.val ⦄ :=
  html_end_loop_spec src pos

theorem html_end_span (src : Slice U8) (pos : Usize) (h : pos.val ≤ src.length) :
    html_end src pos ⦃ r => ∀ stop, Spec.PHP.HtmlSpan (specSource src) pos.val stop ↔ r.val = stop ⦄ := by
  apply WP.spec_mono (html_end_spec src pos)
  intro r hr stop
  have span := Spec.PHP.htmlEnd_span (src := specSource src) (pos := pos.val) (by simpa [specSource])
  rw [hr]
  exact ⟨span.unique, fun he => he ▸ span⟩

theorem html_end_progress (src : Slice U8) (pos : Usize) (h : pos.val < src.length)
    (miss : Spec.PHP.opening ((specSource src).drop pos.val) = none) :
    html_end src pos ⦃ r => pos.val < r.val ∧ r.val ≤ src.length ⦄ := by
  apply WP.spec_mono (html_end_spec src pos)
  intro r hr
  have hp : pos.val < (specSource src).length := by simpa [specSource]
  rw [hr]
  exact ⟨Spec.PHP.htmlEnd_progress hp miss, by simpa [specSource] using (Spec.PHP.htmlEnd_span hp.le).2.1⟩

end seedbed_php.tags
