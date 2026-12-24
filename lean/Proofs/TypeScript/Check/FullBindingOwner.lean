import Proofs.TypeScript.Check.FullSignatureReads
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.parameter_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open signatures

theorem parameter_eq (tag : Tag) : parameter tag = ok (tag.view == .parameter) := by
  cases tag <;> rfl

theorem element_eq (tag : Tag) : element tag = ok (tag.view == .bindingElement) := by
  cases tag <;> rfl

theorem pattern_eq (tag : Tag) : pattern tag = ok tag.view.bindingPattern := by
  cases tag <;> rfl

variable {src : Source} {x : SourceFile} {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem ancestor {i : Usize} (path : (projection src x).Path s fs) :
    s.ancestor i ⦃ r => (projection src x).Parent r
      (((Full.CheckCursor.path fs).drop i.val).head?) ⦄ := by
  rw [List.head?_drop]
  exact path.ancestor i

private theorem binding_owner_loop_spec (all : Complete src x)
    (path : (projection src x).Path s fs) (i : Usize) :
    binding_owner_loop i x s ⦃ r => ChildView src x r
      (Full.bindingOwner ((Full.CheckCursor.path fs).drop i.val)) ⦄ := by
  have room : (Full.CheckCursor.path fs).length ≤ Usize.max := by
    obtain ⟨size, _, len⟩ := parser.file.result_of_spec path.depth
    scalar_tac
  rw [binding_owner_loop]
  apply WP.spec_bind (ancestor (i := i) path)
  intro a rel
  cases left : (Full.CheckCursor.path fs).drop i.val with
  | nil =>
    rw [left] at rel
    cases rel
    exact (WP.spec_ok _).mpr .none
  | cons u us =>
    rw [left] at rel
    obtain ⟨owner, role⟩ := u
    cases rel with
    | some seen _ =>
      apply WP.spec_bind (all.header seen)
      rintro _ ⟨info, rfl, hdr⟩
      simp only [pattern_eq, hdr.tag, Std.bind_ok]
      have firstBound := congrArg List.length left
      simp only [List.length_drop, List.length_cons] at firstBound
      cases on : owner.kind.bindingPattern with
      | false =>
        cases us <;> simp [Full.bindingOwner, on, WP.spec_ok] <;> exact .none
      | true =>
        simp only [↓reduceIte]
        have room₁ : i.val + 1 ≤ Usize.max := by scalar_tac
        step as ⟨j, hj⟩
        have right : (Full.CheckCursor.path fs).drop j.val = us := by
          rw [hj, ← List.drop_drop, left, List.drop_succ_cons, List.drop_zero]
        have get := ancestor (i := j) path
        rw [right] at get
        apply WP.spec_bind get
        intro b pair
        cases us with
        | nil =>
          cases pair
          exact (WP.spec_ok _).mpr .none
        | cons v rest =>
          obtain ⟨wrapper, label⟩ := v
          cases pair with
          | some present hr =>
            have named := name_code hr
            simp only
            split
            next wrong =>
              have bad : label ≠ "name" := named.not.mp (by simpa using wrong)
              simp [Full.bindingOwner, on, bad, WP.spec_ok]
              exact .none
            next good =>
              have word : label = "name" := named.mp (by simp at good; scalar_tac)
              apply WP.spec_bind (all.header present)
              rintro _ ⟨rightInfo, rfl, rightHdr⟩
              have secondBound := congrArg List.length right
              simp only [List.length_drop, List.length_cons] at secondBound
              have room₂ : j.val + 1 ≤ Usize.max := by scalar_tac
              simp only
              step as ⟨k, hk⟩
              have remaining : (Full.CheckCursor.path fs).drop k.val = rest := by
                rw [hk, ← List.drop_drop, right, List.drop_succ_cons, List.drop_zero]
              simp only [parameter_eq, element_eq, rightHdr.tag, Std.bind_ok, Full.bindingOwner,
                on, word, beq_self_eq_true, Bool.true_and]
              cases wrapper.kind == .parameter with
              | true =>
                have get := parent_spec path k
                rw [remaining] at get
                cases rest <;> exact get
              | false =>
                cases wrapper.kind == .bindingElement with
                | false => exact (WP.spec_ok _).mpr .none
                | true =>
                  have tail := binding_owner_loop_spec all path k
                  rw [remaining] at tail
                  exact tail
termination_by (Full.CheckCursor.path fs).length - i.val
decreasing_by scalar_decr_tac

theorem binding_owner_spec (all : Complete src x) (path : (projection src x).Path s fs) :
    binding_owner x s ⦃ r => ChildView src x r
      (Full.bindingOwner (Full.CheckCursor.path fs)) ⦄ := by
  rw [binding_owner]
  simpa only [show (0#usize).val = 0 from rfl, List.drop_zero] using
    binding_owner_loop_spec all path 0#usize

end seedbed_typescript.check.parameter_check
