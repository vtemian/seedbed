import Proofs.PHP.Source
import Spec.PHP.Whitespace
open Aeneas Aeneas.Std Result

namespace seedbed_php.whitespace

@[step]
theorem space_spec (b : U8) : space b ⦃ r => r = Spec.PHP.space b.val ⦄ := by
  have eq : ∀ a b : U8, a = b ↔ a.val = b.val :=
    fun _ _ => ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
  unfold space
  split <;> simp only [WP.spec_ok]
  · rfl
  · rfl
  · rfl
  · rfl
  · simp_all [Spec.PHP.space]
    exact ⟨by assumption, by assumption, by assumption, by assumption⟩

theorem whitespace_end_loop_spec (src : Slice U8) (pos : Usize) :
    whitespace_end_loop src pos ⦃ r => r.val = Spec.PHP.whitespaceEnd (specSource src) pos.val ⦄ := by
  unfold whitespace_end_loop
  dsimp only
  have len : (specSource src).length = src.length := by simp [specSource]
  split
  · have hp : pos.val < (specSource src).length := by scalar_tac
    step as ⟨b, hb⟩
    step as ⟨s, hs⟩
    have byte : (specSource src)[pos.val] = b.val := by simp [specSource, hb]
    rw [Spec.PHP.whitespaceEnd_step hp, byte, ← hs]
    cases s
    · simp
    simp only [ite_true]
    step as ⟨next, hn⟩
    rw [← show next.val = pos.val + 1 by scalar_tac]
    exact whitespace_end_loop_spec src next
  · have hp : (specSource src).length ≤ pos.val := by scalar_tac
    simp [Spec.PHP.whitespaceEnd, List.drop_eq_nil_of_le hp]
termination_by (specSource src).length - pos.val
decreasing_by scalar_tac

@[step]
theorem whitespace_end_spec (src : Slice U8) (pos : Usize) :
    whitespace_end src pos ⦃ r => r.val = Spec.PHP.whitespaceEnd (specSource src) pos.val ⦄ :=
  whitespace_end_loop_spec src pos

theorem whitespace_end_longest (src : Slice U8) (pos : Usize) :
    whitespace_end src pos ⦃ r =>
      let suffix := (specSource src).drop pos.val
      (∃ run rest, suffix = run ++ rest ∧ (∀ b ∈ run, Spec.PHP.space b) ∧
        (∀ b ∈ rest.head?, Spec.PHP.space b = false) ∧ r.val = pos.val + run.length) ∧
      ∀ run, run <+: suffix → (∀ b ∈ run, Spec.PHP.space b) → pos.val + run.length ≤ r.val ⦄ := by
  apply WP.spec_mono (whitespace_end_spec src pos)
  intro r hr
  rw [hr]
  obtain ⟨rest, eq, all, last⟩ := Spec.PHP.whitespace_split ((specSource src).drop pos.val)
  exact ⟨⟨_, rest, eq, all, last, rfl⟩, fun _ pre h => Spec.PHP.whitespaceEnd_longest pre h⟩

theorem whitespace_end_progress (src : Slice U8) (pos : Usize)
    (h : pos.val < (specSource src).length) (hit : Spec.PHP.space (specSource src)[pos.val]) :
    whitespace_end src pos ⦃ r => pos.val < r.val ∧ r.val ≤ src.length ⦄ := by
  apply WP.spec_mono (whitespace_end_spec src pos)
  intro r hr
  rw [hr]
  exact ⟨Spec.PHP.whitespaceEnd_progress h hit,
    by simpa [specSource] using Spec.PHP.whitespaceEnd_bound h.le⟩

theorem blanks_end_loop_spec (src : Slice U8) (pos : Usize) :
    blanks_end_loop src pos ⦃ r => r.val = Spec.PHP.blanksEnd (specSource src) pos.val ⦄ := by
  unfold blanks_end_loop
  dsimp only
  have len : (specSource src).length = src.length := by simp [specSource]
  split
  · have hp : pos.val < (specSource src).length := by scalar_tac
    step as ⟨b, hb⟩
    have byte : (specSource src)[pos.val] = b.val := by simp [specSource, hb]
    rw [Spec.PHP.blanksEnd_step hp, byte]
    split
    case' isTrue =>
      split
      · have no : Spec.PHP.blank b.val = false := by simp [Spec.PHP.blank]; scalar_tac
        simp [no]
    all_goals
      have yes : Spec.PHP.blank b.val = true := by simp [Spec.PHP.blank]; scalar_tac
      rw [ite_eq_left yes]
      step as ⟨next, hn⟩
      rw [← show next.val = pos.val + 1 by scalar_tac]
      exact blanks_end_loop_spec src next
  · have hp : (specSource src).length ≤ pos.val := by scalar_tac
    simp [Spec.PHP.blanksEnd, List.drop_eq_nil_of_le hp]
termination_by (specSource src).length - pos.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem blanks_end_spec (src : Slice U8) (pos : Usize) :
    blanks_end src pos ⦃ r => r.val = Spec.PHP.blanksEnd (specSource src) pos.val ⦄ :=
  blanks_end_loop_spec src pos

end seedbed_php.whitespace
