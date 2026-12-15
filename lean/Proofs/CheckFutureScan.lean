import Proofs.CheckFutureAlias
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

open parser

theorem aliases_loop_eq (h32 : U32.max < Usize.max) (source : Slice U8) (arena : tree.Tree)
    (names : tree.NodeList) (ids : List tree.NodeId) (As : List Spec.Node) (k : Nat)
    (hs : slice arena.lists.val names.start.val names.len.val = some ids)
    (hmap : ids.mapM (meaning (treeView arena) k) = some As) :
    ∀ (n : Nat) (off : Usize), names.len.val - off.val = n → off.val ≤ names.len.val →
    check.check_aliases_loop source arena names off ⦃ r =>
      CheckResult ((As.drop off.val).any (Spec.Check.aliasBad (specSrc source)) = true) r ⦄ := by
  obtain ⟨hlen, -, -⟩ := slice_some hs
  obtain ⟨hAl, hAg⟩ := mapM_some_get hmap
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro off hn ho
  unfold check.check_aliases_loop
  step with widen_spec h32 as ⟨i, hi⟩
  split
  next hlt =>
    have hlt' : off.val < ids.length := by scalar_tac
    step with list_item_eq h32 arena names off ids hs as ⟨o, hoo⟩
    have hAoff : off.val < As.length := by scalar_tac
    have hid : ids[off.val]? = some ids[off.val] := List.getElem?_eq_getElem hlt'
    have hd : As.drop off.val = As[off.val] :: As.drop (off.val + 1) := by
      rw [List.drop_eq_getElem_cons hAoff]
    have hmo : meaning (treeView arena) k ids[off.val] = some As[off.val] := by
      rw [hAg off.val hlt', List.getElem?_eq_getElem hAoff]
    rw [hoo, hid]
    dsimp only
    step with check_alias_eq h32 source arena ids[off.val] k As[off.val] hmo as ⟨r, hr⟩
    rcases r with u | e
    · step with core.result.Result.Insts.CoreOpsTry.branch_Ok.spec as ⟨cf, hcf⟩
      subst hcf
      step as ⟨off1, hoff1⟩
      step with ih _ (by scalar_tac) off1 rfl (by scalar_tac) as ⟨r2, hr2⟩
      rw [hd, List.any_cons]
      have hf : Spec.Check.aliasBad (specSrc source) As[off.val] = false := by
        by_contra hc
        exact (hr.1.mp rfl) (by simpa using hc)
      simp only [hf, Bool.false_or]
      rw [hoff1] at hr2
      exact hr2
    · step with core.result.Result.Insts.CoreOpsTry.branch_Err.spec as ⟨cf, hcf⟩
      subst hcf
      step with from_residual_err as ⟨r3, hr3⟩
      subst hr3
      have hf : Spec.Check.aliasBad (specSrc source) As[off.val] = true := by
        by_contra hc
        have : core.result.Result.Err e = core.result.Result.Ok () :=
          hr.1.mpr (by simpa using hc)
        cases this
      apply CheckResult.err
      · rw [hd, List.any_cons, hf]
        rfl
      · exact hr.2 e rfl
  next hge =>
    have : As.length ≤ off.val := by scalar_tac
    simp only [WP.spec_ok, List.drop_eq_nil_of_le this, List.any_nil]
    exact CheckResult.ok (fun h => Bool.false_ne_true h)

end seedbed_python.checkpass
