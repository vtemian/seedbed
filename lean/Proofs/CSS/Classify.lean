import Proofs.CSS.Head
import Proofs.CSS.Links
import Proofs.CSS.Row
import Spec.CSS.Classify
open Aeneas Aeneas.Std Result

namespace Spec.CSS

theorem itemEnd_live {ts : List Token} {i : Nat} (h : ¬itemEnd ts i) : i < ts.length := by
  apply Nat.lt_of_not_ge
  intro he
  simp [itemEnd, List.getElem?_eq_none he] at h

theorem firstBrace_step {ts : List Token} {i : Nat}
    (live : ¬itemEnd ts i) (other : ¬kindAt ts i .openBrace) :
    firstBrace ts (componentEnds ts) i =
      firstBrace ts (componentEnds ts) (componentEnd (componentEnds ts) i) := by
  have lt := itemEnd_live live
  rw [firstBrace, ite_eq_right live, ite_eq_right other,
    dite_eq_left ⟨lt, (componentEnd_bounds ts lt).1⟩]

theorem classify_cases (src : Source) (ts : List Token) (ends : List Nat) (i : Nat) (nested : Bool) :
    let k := classify src ts ends i nested
    k = .atRule ∨ k = .qualifiedRule ∨ k = .declaration ∨ k = .invalid := by
  unfold classify
  split
  · simp
  · split
    · simp
    · split <;> simp
    · split <;> simp

end Spec.CSS

namespace seedbed_css.classify

theorem first_brace_loop_spec (ts : Slice token.Token) (table : links.CssLinks) (i : Usize) :
    first_brace_loop ts table i ⦃ r => r.map (·.val) =
      Spec.CSS.firstBrace (ts.val.map specToken) (specLinks table) i.val ⦄ := by
  unfold first_brace_loop
  rw [Spec.CSS.firstBrace]
  step as ⟨b, hb⟩
  rw [← hb]
  split
  · simp
  next live =>
    have lt := Spec.CSS.itemEnd_live (show ¬Spec.CSS.itemEnd (ts.val.map specToken) i.val by
      rwa [← hb])
    step as ⟨brace, he⟩
    simp only [specKind] at he
    rw [← he]
    split
    · simp
    · step as ⟨j, hj⟩
      rw [← hj]
      split
      · rw [dite_eq_right (by scalar_tac)]
        simp
      · rw [dite_eq_left ⟨lt, by scalar_tac⟩]
        exact first_brace_loop_spec ts table j
termination_by ts.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem first_brace_spec (ts : Slice token.Token) (table : links.CssLinks) (i : Usize) :
    first_brace ts table i ⦃ r => r.map (·.val) =
      Spec.CSS.firstBrace (ts.val.map specToken) (specLinks table) i.val ⦄ :=
  first_brace_loop_spec ts table i

@[step]
theorem ordinary_value_spec (src : Slice U8) (ts : Slice token.Token) (table : links.CssLinks)
    (start : Usize) : ordinary_value src ts table start ⦃ b =>
      b = Spec.CSS.ordinaryValue (specSource src) (ts.val.map specToken) (specLinks table) start.val ⦄ := by
  unfold ordinary_value Spec.CSS.ordinaryValue
  step as ⟨v, hv⟩
  step as ⟨o, ho⟩
  simp only [← hv, ← ho]
  cases o with
  | none => simp
  | some i =>
    simp only [Option.map_some, bne_iff_ne, ne_eq, row.usize_eq]
    split
    next other => simp [other]
    next same =>
      step as ⟨j, hj⟩
      step as ⟨tail, ht⟩
      step as ⟨stop, hs⟩
      simp only [← hj, ← ht, ← hs, beq_self_eq_true, Bool.true_and, ← not_not.mp same]
      cases stop
      · exact priority.is_important_spec src ts tail
      · simp

@[step]
theorem classify_spec (src : Slice U8) (ts : Slice token.Token) (table : links.CssLinks)
    (i : Usize) (nested : Bool) : classify src ts table i nested ⦃ r => specBranch r =
      Spec.CSS.classify (specSource src) (ts.val.map specToken) (specLinks table) i.val nested ⦄ := by
  unfold classify Spec.CSS.classify
  step as ⟨atRule, ha⟩
  simp only [specKind] at ha
  rw [← ha]
  split
  · simp [specBranch]
  · step as ⟨o, ho⟩
    rw [← ho]
    rcases o with _ | ⟨j, custom⟩
    · simp [specBranch]
    have lt := (Spec.CSS.declarationHead_colon (j := j.val) (custom := custom) ho.symm).2.1
    rw [List.length_map] at lt
    cases custom <;> cases nested <;> simp [specBranch]
    step as ⟨k, hk⟩
    step as ⟨b, hb⟩
    rw [← hk, ← hb]
    split <;> simp

end seedbed_css.classify
