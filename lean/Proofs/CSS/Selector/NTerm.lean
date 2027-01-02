import Proofs.CSS.Selector.Namespace
import Proofs.CSS.Spelling
import Spec.CSS.Selector.NTerm
open Aeneas Aeneas.Std Result

namespace Spec.CSS.Selector

theorem digitTail_step (src : Source) (p stop : Nat) :
    digitTail src p stop =
      if p < stop then
        match runPoint src p .name with
        | none => false
        | some s => digit s.value && digitTail src s.next stop
      else decide (p = stop) := by
  unfold digitTail
  rw [decode]
  split
  · cases h : runPoint src p .name with
    | none => rfl
    | some s =>
      simp only [(runPoint_progress h).1, ↓reduceDIte]
      cases decode src s.next stop <;> simp
  · split <;> simp [*]

theorem nTerm_eq (src : Source) (p stop : Nat) :
    nTerm src p stop =
      if nameMatches src p stop [110] then some .plain
      else
        match namePrefixEnd src p stop [110, 45] with
        | none => none
        | some i =>
          if i = stop then some .dash
          else if digitTail src i stop then some .dashDigits else none := by
  unfold nTerm
  split
  · rfl
  cases namePrefixEnd src p stop [110, 45] with
  | none => rfl
  | some i =>
    have empty : decode src i stop = some [] ↔ i = stop := by
      simpa [sameName] using Bool.eq_iff_iff.mp (sameName_nil src i stop)
    by_cases h : i = stop
    · subst i
      simp [empty.mpr rfl]
    have ne := mt empty.mp h
    cases hd : decode src i stop with
    | none => simp [h, digitTail, hd]
    | some xs => cases xs <;> simp_all [digitTail]

end Spec.CSS.Selector

namespace seedbed_css.selectors.n_term

open Spec.CSS.Selector

def specNTerm : CssNTerm → NTerm
  | .Plain => .plain
  | .Dash => .dash
  | .DashDigits => .dashDigits

private theorem digit_tail_loop_spec (src : Slice U8) (p stop : Usize) :
    digit_tail_loop src p stop ⦃ r => r = digitTail (specSource src) p.val stop.val ⦄ := by
  unfold digit_tail_loop
  rw [digitTail_step]
  split
  · rw [ite_eq_left (show p.val < stop.val by scalar_tac)]
    step as ⟨o, ho⟩
    simp only [run.specRun] at ho
    rw [← ho]
    cases o with
    | none => exact (WP.spec_ok _).mpr rfl
    | some s =>
      have hit : Spec.CSS.runPoint (specSource src) p.val .name = some (specScalar s) := ho.symm
      obtain ⟨lo, hi⟩ := Spec.CSS.runPoint_progress hit
      step as ⟨b, hb⟩
      simp only [Option.map_some, specScalar, ← hb]
      cases b
      · exact (WP.spec_ok _).mpr rfl
      · exact digit_tail_loop_spec src s.next stop
  · rw [ite_eq_right (show ¬ p.val < stop.val by scalar_tac), WP.spec_ok]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩
termination_by (specSource src).length - p.val
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lo hi) lo

@[step]
private theorem digit_tail_spec (src : Slice U8) (p stop : Usize) :
    digit_tail src p stop ⦃ r => r = digitTail (specSource src) p.val stop.val ⦄ :=
  digit_tail_loop_spec src p stop

@[step]
theorem n_term_spec (src : Slice U8) (p stop : Usize) :
    n_term src p stop ⦃ r => r.map specNTerm = nTerm (specSource src) p.val stop.val ⦄ := by
  rw [nTerm_eq]
  simp only [n_term, lift, Std.bind_ok]
  step as ⟨m, hm⟩
  change m = Spec.CSS.nameMatches (specSource src) p.val stop.val [110] at hm
  rw [← hm]
  split
  · exact (WP.spec_ok _).mpr rfl
  step as ⟨o, ho⟩
  change o.map (·.val) = Spec.CSS.namePrefixEnd (specSource src) p.val stop.val [110, 45] at ho
  rw [← ho]
  cases o with
  | none => exact (WP.spec_ok _).mpr rfl
  | some i =>
    simp only [Option.map_some]
    split
    · subst i
      simp [specNTerm]
    · rw [ite_eq_right (show i.val ≠ stop.val by scalar_tac)]
      step as ⟨b, hb⟩
      rw [← hb]
      cases b <;> exact (WP.spec_ok _).mpr rfl

end seedbed_css.selectors.n_term
