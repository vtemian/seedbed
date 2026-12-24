import Proofs.TypeScript.Check.Name
import Proofs.TypeScript.Check.Spelling
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check

open Spec.TypeScript seedbed_typescript.parser

variable {src : Slice U8} {a : tree.Arena} {p : tree.NodeId}
  {attrs : tree.Items} {vs : Initial.Items Initial.Node}

def Attributes (src : Slice U8) (a : tree.Arena) (p : tree.NodeId)
    (attrs : tree.Items) (vs : Initial.Items Initial.Node) : Prop :=
  decodeItems (specSource src) (decode (specSource src) (a.nodes.val.take p.val)) attrs = some vs

theorem Attributes.length (h : Attributes src a p attrs vs) :
    attrs.values.val.length = vs.values.length :=
  (decodeItems_children h).2.2.1

theorem Attributes.get (h : Attributes src a p attrs vs) {i : Nat} (hi : i < attrs.values.val.length) :
    ∃ (hv : i < vs.values.length), Means (specSource src) a attrs.values.val[i] vs.values[i] := by
  obtain ⟨_, _, _, hget⟩ := decodeItems_children h
  obtain ⟨x, hx, _, hm⟩ := hget i _ (List.getElem?_eq_getElem hi)
  obtain ⟨hv, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  exact ⟨hv, hm⟩

private theorem seen_loop_spec (h : Attributes src a p attrs vs) (key : text.Span)
    (hk : key.start.val ≤ key.stop.val ∧ key.stop.val ≤ (specSource src).length)
    (limit : Usize) (hl : limit.val ≤ attrs.values.val.length)
    (fuel : Nat) (i : Usize) (hf : limit.val - i.val < fuel) :
    seen_loop src a attrs limit key i ⦃ r =>
      r = .Ok (((vs.values.take limit.val).drop i.val).any
        (Initial.sameName (specSource src) (specSpan key))) ⦄ := by
  induction fuel generalizing i with
  | zero => exact False.elim (Nat.not_lt_zero _ hf)
  | succ fuel more =>
    unfold seen_loop
    split
    next hi =>
      have hlt : i.val < limit.val := by scalar_tac
      obtain ⟨hv, hm⟩ := h.get (hlt.trans_le hl)
      have ht : i.val < (vs.values.take limit.val).length := by simp [hv, hlt]
      rw [List.drop_eq_getElem_cons ht, List.getElem_take, List.any_cons]
      step as ⟨j, hj⟩
      rw [hj]
      step with attribute_name_spec src hm as ⟨r, k, hr, he, hb⟩
      simp only [hr, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Initial.sameName, ← he]
      cases k with
      | none =>
        simp only [Option.map_none, Bool.false_or]
        step as ⟨i', hi'⟩
        rw [← hi']
        exact more i' (by scalar_tac)
      | some prev =>
        step with same_name_spec src prev key (hb prev rfl) hk as ⟨b, hb'⟩
        simp only [Option.map_some, ← hb']
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
          step as ⟨i', hi'⟩
          rw [← hi']
          exact more i' (by scalar_tac)
        · simp
    next hi =>
      have hle : (vs.values.take limit.val).length ≤ i.val :=
        (List.length_take_le ..).trans (by scalar_tac)
      simp [List.drop_eq_nil_of_le hle]

theorem duplicate_at_spec (h : Attributes src a p attrs vs) (i : Usize)
    (hi : i.val < attrs.values.val.length) (hv : i.val < vs.values.length) :
    duplicate_at src a attrs i ⦃ r => ∃ candidate, r = .Ok candidate ∧
      candidate.map (·.val) =
        Initial.duplicateAt (specSource src) (vs.values.take i.val) vs.values[i.val] ⦄ := by
  obtain ⟨_, hm⟩ := h.get hi
  unfold duplicate_at
  step as ⟨j, hj⟩
  rw [hj]
  step with attribute_name_spec src hm as ⟨r, k, hr, he, hb⟩
  simp only [hr, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Initial.duplicateAt, ← he]
  cases k with
  | none => simp [WP.spec_ok]
  | some key =>
    step with seen_loop_spec h key (hb key rfl) i hi.le (i.val + 1) 0#usize
      (by simp) as ⟨r', hr'⟩
    simp only [hr', Std.bind_ok,
      Option.map_some, List.drop_zero]
    split <;> rw [WP.spec_ok] <;> exact ⟨_, rfl, rfl⟩

end seedbed_typescript.check
