import Proofs.CheckFutureStep
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

open parser

def FutureQ (src : List Nat) (ns : List Spec.Node) (i : Nat) : Prop :=
  ((ns.drop i).takeWhile (Spec.Check.isFutureFrom src)).any (Spec.Check.futureNamesBad src) = true

theorem scan_false (source : Slice U8) (arena : tree.Tree) (body : tree.NodeList) (index : Usize) :
    check.scan_future_imports_loop source arena body index false ⦃ r =>
      r = core.result.Result.Ok () ⦄ := by
  unfold check.scan_future_imports_loop
  simp

theorem scan_loop_eq (h32 : U32.max < Usize.max) (source : Slice U8) (arena : tree.Tree)
    (body : tree.NodeList) (ids : List tree.NodeId) (ns : List Spec.Node) (k : Nat)
    (hs : slice arena.lists.val body.start.val body.len.val = some ids)
    (hmap : ids.mapM (meaning (treeView arena) k) = some ns) :
    ∀ (n : Nat) (index : Usize), body.len.val - index.val = n → index.val ≤ body.len.val →
    check.scan_future_imports_loop source arena body index true ⦃ r =>
      CheckResult (FutureQ (specSrc source) ns index.val) r ⦄ := by
  obtain ⟨hlen, -, -⟩ := slice_some hs
  obtain ⟨hNl, hNg⟩ := mapM_some_get hmap
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro index hn hi
  unfold check.scan_future_imports_loop
  simp only [↓reduceIte]
  step with list_item_eq h32 arena body index ids hs as ⟨o, hoo⟩
  by_cases hlt : index.val < ids.length
  · have hid : ids[index.val]? = some ids[index.val] := List.getElem?_eq_getElem hlt
    have hNo : index.val < ns.length := by scalar_tac
    have hd : ns.drop index.val = ns[index.val] :: ns.drop (index.val + 1) := by
      rw [List.drop_eq_getElem_cons hNo]
    have hmo : meaning (treeView arena) k ids[index.val] = some ns[index.val] := by
      rw [hNg index.val hlt, List.getElem?_eq_getElem hNo]
    rw [hoo, hid]
    dsimp only
    step with future_import_step_eq h32 source arena ids[index.val] k ns[index.val] hmo as ⟨r, hr⟩
    have hq : FutureQ (specSrc source) ns index.val ↔
        (Spec.Check.isFutureFrom (specSrc source) ns[index.val] = true ∧
          (Spec.Check.futureNamesBad (specSrc source) ns[index.val] = true ∨
            FutureQ (specSrc source) ns (index.val + 1))) := by
      unfold FutureQ
      rw [hd, List.takeWhile_cons]
      by_cases hf : Spec.Check.isFutureFrom (specSrc source) ns[index.val] = true
      · simp [hf]
      · simp [hf]
    rcases r with b | e
    · step with core.result.Result.Insts.CoreOpsTry.branch_Ok.spec as ⟨cf, hcf⟩
      subst hcf
      step as ⟨i1, hi1⟩
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · injection h2 with h2
        subst h2
        step with scan_false as ⟨r2, hr2⟩
        subst hr2
        apply CheckResult.ok
        rw [hq]
        simp [h1]
      · injection h3 with h3
        subst h3
        have hi' : i1.val ≤ body.len.val := by scalar_tac
        step with ih _ (by scalar_tac) i1 rfl hi' as ⟨r2, hr2⟩
        rw [hi1] at hr2
        refine CheckResult.congr ?_ hr2
        rw [hq]
        simp [h1, h2]
      · obtain ⟨o', h⟩ := h3
        cases h
    · step with core.result.Result.Insts.CoreOpsTry.branch_Err.spec as ⟨cf, hcf⟩
      subst hcf
      step with from_residual_err as ⟨r3, hr3⟩
      subst hr3
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · cases h2
      · cases h3
      · apply CheckResult.err
        · rw [hq]
          simp [h1, h2]
        · obtain ⟨o', ho'⟩ := h3
          injection ho' with ho'
          exact ⟨o', ho'⟩
  · have hge : ids.length ≤ index.val := Nat.not_lt.mp hlt
    rw [hoo, List.getElem?_eq_none hge]
    dsimp only
    step with scan_false as ⟨r2, hr2⟩
    subst hr2
    apply CheckResult.ok
    unfold FutureQ
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    simp

end seedbed_python.checkpass
