import Proofs.CheckComplexValue
import Proofs.CheckFutureScan
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

open parser

theorem check_complex_value_eq (h32 : U32.max < Usize.max) (source : Slice U8) (arena : tree.Tree)
    (id : tree.NodeId) (n : Spec.Node) (k : Nat)
    (hm : meaning (treeView arena) k id = some n) :
    check.check_complex_value source arena id ⦃ r =>
      CheckResult (Spec.Check.sumBad (specSrc source) n = true) r ⦄ := by
  cases k with
  | zero => simp [meaning] at hm
  | succ k0 =>
  unfold check.check_complex_value
  step with expr_view_ev h32 arena id as ⟨ev, st, hev⟩
  subst hev
  by_cases hb : ∃ l op r sp, n = .binOp l op r sp
  · obtain ⟨ln, op, rn, sp, rfl⟩ := hb
    obtain ⟨nd, l, r, hn, hk, hl, hr, hsp⟩ := bwd_binop hm
    have hn' : arena.nodes.val[id.val]? = some nd := hn
    by_cases hop : Spec.Check.isAddOrSub op = true
    · rw [(evOf_of_node st hn').2.2.1 l r op hk hop]
      dsimp only
      step with is_real_part_eq h32 source arena l ln k0 hl as ⟨b, hbr⟩
      split
      next hbt =>
        subst hbt
        step with is_number_with_eq h32 source arena r true rn k0 hr as ⟨b1, hb1⟩
        split
        next hb1t =>
          subst hb1t
          simp only [WP.spec_ok]
          apply CheckResult.ok
          simp [Spec.Check.sumBad, hop, ← hbr, ← hb1]
        next hb1f =>
          have : b1 = false := by simpa using hb1f
          subst this
          step with refuse_eq as ⟨e, he⟩
          apply CheckResult.err
          · simp [Spec.Check.sumBad, hop, ← hbr, ← hb1]
          · exact ⟨_, he⟩
      next hbf =>
        have : b = false := by simpa using hbf
        subst this
        step with refuse_eq as ⟨e, he⟩
        apply CheckResult.err
        · simp [Spec.Check.sumBad, hop, ← hbr]
        · exact ⟨_, he⟩
    · have hev : evOf arena.nodes.val id st = .Other := by
        rcases nd with ⟨kind, range⟩
        simp only at hk
        subst hk
        cases op <;> simp_all [evOf, Spec.Check.isAddOrSub]
      rw [hev]
      simp only [WP.spec_ok]
      apply CheckResult.ok
      simp [Spec.Check.sumBad, hop]
  · have hf : Spec.Check.sumBad (specSrc source) n = false := by
      cases n <;> simp_all [Spec.Check.sumBad]
    rw [hf]
    cases hev' : evOf arena.nodes.val id st with
    | Sum l r s =>
      exfalso
      obtain ⟨nd, op, hn, hk, -⟩ := evOf_sum hev'
      obtain ⟨ln, rn, -, -, hn2⟩ := fwd_binop (v := treeView arena) hn hk hm
      exact hb ⟨_, _, _, _, hn2⟩
    | _ =>
      simp only [WP.spec_ok]
      apply CheckResult.ok
      simp

theorem check_complex_keys_loop_eq (h32 : U32.max < Usize.max) (source : Slice U8)
    (arena : tree.Tree) (keys : tree.NodeList) (ids : List tree.NodeId) (As : List Spec.Node)
    (k : Nat) (hs : slice arena.lists.val keys.start.val keys.len.val = some ids)
    (hmap : ids.mapM (meaning (treeView arena) k) = some As) :
    ∀ (n : Nat) (off : Usize), keys.len.val - off.val = n → off.val ≤ keys.len.val →
    check.check_complex_keys_loop source arena keys off ⦃ r =>
      CheckResult ((As.drop off.val).any (Spec.Check.sumBad (specSrc source)) = true) r ⦄ := by
  obtain ⟨hlen, -, -⟩ := slice_some hs
  obtain ⟨hAl, hAg⟩ := mapM_some_get hmap
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro off hn ho
  unfold check.check_complex_keys_loop
  step with widen_spec h32 as ⟨i, hi⟩
  split
  next hlt =>
    have hlt' : off.val < ids.length := by scalar_tac
    step with list_item_eq h32 arena keys off ids hs as ⟨o, hoo⟩
    have hAoff : off.val < As.length := by scalar_tac
    have hid : ids[off.val]? = some ids[off.val] := List.getElem?_eq_getElem hlt'
    have hd : As.drop off.val = As[off.val] :: As.drop (off.val + 1) := by
      rw [List.drop_eq_getElem_cons hAoff]
    have hmo : meaning (treeView arena) k ids[off.val] = some As[off.val] := by
      rw [hAg off.val hlt', List.getElem?_eq_getElem hAoff]
    rw [hoo, hid]
    dsimp only
    step with check_complex_value_eq h32 source arena ids[off.val] As[off.val] k hmo as ⟨r, hr⟩
    rcases r with u | e
    · step with core.result.Result.Insts.CoreOpsTry.branch_Ok.spec as ⟨cf, hcf⟩
      subst hcf
      step as ⟨off1, hoff1⟩
      step with ih _ (by scalar_tac) off1 rfl (by scalar_tac) as ⟨r2, hr2⟩
      rw [hd, List.any_cons]
      have hf : Spec.Check.sumBad (specSrc source) As[off.val] = false := by
        by_contra hc
        exact (hr.1.mp rfl) (by simpa using hc)
      simp only [hf, Bool.false_or]
      rw [hoff1] at hr2
      exact hr2
    · step with core.result.Result.Insts.CoreOpsTry.branch_Err.spec as ⟨cf, hcf⟩
      subst hcf
      step with from_residual_err as ⟨r3, hr3⟩
      subst hr3
      have hf : Spec.Check.sumBad (specSrc source) As[off.val] = true := by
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
