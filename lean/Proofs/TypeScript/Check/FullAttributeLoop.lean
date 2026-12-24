import Proofs.TypeScript.Check.FullAttributeRead
import Spec.TypeScript.Full.CheckAttributes
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.attribute

open Spec.TypeScript
open parser.full.check_stack parser.full.check_view parser.full.source_file

abbrev Problem := Option (Bool × text.Span)

def report (p : Problem) : Full.AttributeCheck.Problem :=
  p.map fun pair => (pair.1, specSpan pair.2)

variable {src : Slice U8} {file : SourceFile} {h : Handle} {n : Full.Node}

private theorem properties_steps (all : Complete (specSource src) file)
    (incoming : At (specSource src) file h n) (kind : n.kind = .jsxAttributes)
    (count : Usize) (size : count.val = (n.childrenAt "properties").length)
    (seen : alloc.vec.Vec key.Key) (i : Usize) (small : seen.val.length ≤ i.val) :
    properties_loop src file h count seen i ⦃ r =>
      report r = Full.attributeProblem (specSource src) (key.visible (specSource src) seen.val)
        ((n.childrenAt "properties").drop i.val) ⦄ := by
  rw [properties_loop]
  split
  next =>
    have inside : i.val < (n.childrenAt "properties").length := by scalar_tac
    have readChild := children_spec (k := 0#usize) (role := "properties") all incoming
      (by rw [kind]; rfl) i
    rw [List.getElem?_eq_getElem inside] at readChild
    rw [List.drop_eq_getElem_cons inside, Full.AttributeCheck.step]
    apply WP.spec_bind readChild
    intro childView found
    cases found with
    | some attr =>
      apply WP.spec_bind (read_spec all attr)
      intro entry result
      rw [← result]
      have more (xs : alloc.vec.Vec key.Key) (bound : xs.val.length ≤ i.val + 1) :
          (do let j ← i + 1#usize
              properties_loop src file h count xs j) ⦃ r =>
            report r = Full.attributeProblem (specSource src) (key.visible (specSource src) xs.val)
              ((n.childrenAt "properties").drop (i.val + 1)) ⦄ := by
        step as ⟨j, hj⟩
        rw [← hj]
        exact properties_steps all incoming kind count size xs j (by scalar_tac)
      cases entry with
      | none => exact more seen (Nat.le_succ_of_le small)
      | some e =>
        apply WP.spec_bind (key.contains_spec src seen e.spelling)
        intro duplicate eq
        simp only [Option.map_some, Full.AttributeCheck.continueWith, Entry.view, ← eq]
        cases duplicate with
        | true => exact (WP.spec_ok _).mpr rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases value : e.empty with
          | some => exact (WP.spec_ok _).mpr rfl
          | none =>
            have room : seen.val.length < Usize.max := by scalar_tac
            apply WP.spec_bind (alloc.vec.Vec.push_spec seen e.spelling room)
            intro xs pushed
            have next := more xs (by rw [pushed, List.length_append, List.length_singleton]; scalar_tac)
            rw [pushed, key.visible_snoc] at next
            exact next
  next =>
    have past : (n.childrenAt "properties").length ≤ i.val := by scalar_tac
    rw [List.drop_eq_nil_of_le past]
    exact (WP.spec_ok _).mpr rfl
termination_by count.val - i.val
decreasing_by scalar_decr_tac

theorem attribute_problem_using (src : Slice U8) (all : Complete (specSource src) file)
    (incoming : At (specSource src) file h n) :
    attribute_problem src file h ⦃ r =>
      report r = Full.AttributeCheck.result (specSource src) n ⦄ := by
  rw [attribute_problem]
  apply WP.spec_bind (all.header incoming)
  rintro _ ⟨info, rfl, valid⟩
  simp only [attributes_eq, valid.tag, Std.bind_ok, Full.AttributeCheck.result, beq_iff_eq]
  split
  next active =>
    apply WP.spec_bind (many_spec (k := 0#usize) (role := "properties") all incoming
      (by rw [active]; rfl))
    rintro _ ⟨list, _, rfl, _, _, _, count, _⟩
    exact properties_steps all incoming active list.count count (alloc.vec.Vec.new key.Key)
      0#usize (Nat.le_refl _)
  next => exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.check.attribute
