import Proofs.TypeScript.Check.Seen
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check

open Spec.TypeScript seedbed_typescript.parser

private theorem duplicates_loop {src : Slice U8} {a : tree.Arena} {p : tree.NodeId}
    {attrs : tree.Items} {vs : Initial.Items Initial.Node}
    (h : Attributes src a p attrs vs) (fuel : Nat) (i : Usize) (best : Option Usize)
    (hf : attrs.values.val.length - i.val < fuel) :
    check_duplicate_jsx_attribute_loop src a attrs best i ⦃ r =>
      ∃ offset, r = .Ok offset ∧ offset.map (·.val) =
        Initial.earlier (best.map (·.val)) (Initial.duplicateAttributes (specSource src)
          (vs.values.take i.val) (vs.values.drop i.val)) ⦄ := by
  induction fuel generalizing i best with
  | zero => exact False.elim (Nat.not_lt_zero _ hf)
  | succ fuel more =>
    have hl := h.length
    unfold check_duplicate_jsx_attribute_loop
    dsimp only
    split
    next hi =>
      have hlt : i.val < attrs.values.val.length := by scalar_tac
      have hv : i.val < vs.values.length := hl ▸ hlt
      step with duplicate_at_spec h i hlt hv as ⟨r, candidate, hr, hc⟩
      simp only [hr, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      step with earlier_spec best candidate as ⟨nextBest, hn⟩
      step as ⟨j, hj⟩
      apply WP.spec_mono (more j nextBest (by scalar_tac))
      rintro out ⟨offset, ho, he⟩
      refine ⟨offset, ho, ?_⟩
      rw [he, hn, hc, Initial.earlier_assoc, hj, List.take_succ_eq_append_getElem hv,
        List.drop_eq_getElem_cons hv, Initial.duplicateAttributes]
    next hi =>
      have hle : vs.values.length ≤ i.val := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨best, rfl, by rw [List.drop_eq_nil_of_le hle, Initial.duplicateAttributes,
        Initial.earlier_none]⟩

theorem check_duplicate_jsx_attribute_spec (src : Slice U8) {a : tree.Arena}
    {id : tree.NodeId} {v : Initial.Node} (h : Means (specSource src) a id v) :
    check_duplicate_jsx_attribute src a id ⦃ r =>
      ∃ offset, r = .Ok offset ∧ offset.map (·.val) =
        Initial.duplicateJsxAttribute (specSource src) v ⦄ := by
  obtain ⟨⟨span, kind⟩, hn, hd⟩ := h.lookup
  unfold check_duplicate_jsx_attribute
  step as ⟨o, ho⟩
  rw [ho, hn]
  unfold decodeNode at hd
  split at hd
  · obtain ⟨shape, hk, rfl⟩ := Option.map_eq_some_iff.mp hd
    cases kind <;> simp [decodeKind, Option.bind_eq_some_iff] at hk
    case JsxAttributes attrs _ =>
      obtain ⟨vs, ha, rfl⟩ := hk
      exact duplicates_loop (src := src) (a := a) (p := id) ha (attrs.values.val.length + 1)
        0#usize none (by simp)
    all_goals
      repeat obtain ⟨_, _, hk⟩ := hk
      rw [WP.spec_ok]
      exact ⟨none, rfl, rfl⟩
  · contradiction

end seedbed_typescript.check
