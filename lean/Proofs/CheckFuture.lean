import Proofs.CheckFutureMain
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

open parser

theorem module_body_eq (h32 : U32.max < Usize.max) (arena : tree.Tree) (nd : tree.Node)
    (body : tree.NodeList) (ti : tree.NodeList)
    (hn : arena.nodes.val[arena.root.val]? = some nd)
    (hk : nd.kind = .Mod (.Module body ti)) :
    check.module_body arena ⦃ r => r = some body ⦄ := by
  unfold check.module_body
  step with kind_at_eq h32 as ⟨o, ho⟩
  rw [hn] at ho
  simp only [Option.map_some, hk] at ho
  subst ho
  simp

theorem future_prefix_start_eq (h32 : U32.max < Usize.max) (arena : tree.Tree)
    (body : tree.NodeList) (ids : List tree.NodeId) (ns : List Spec.Node) (k : Nat)
    (hs : slice arena.lists.val body.start.val body.len.val = some ids)
    (hmap : ids.mapM (meaning (treeView arena) k) = some ns) :
    check.future_prefix_start arena body ⦃ r =>
      r.val = Spec.Check.futurePrefixStart (ns) ∧ r.val ≤ body.len.val ⦄ := by
  obtain ⟨hlen, -, -⟩ := slice_some hs
  obtain ⟨hNl, hNg⟩ := mapM_some_get hmap
  unfold check.future_prefix_start
  step with list_item_eq h32 arena body 0#usize ids hs as ⟨o, hoo⟩
  by_cases h0 : 0 < ids.length
  · have hid : ids[0]? = some ids[0] := List.getElem?_eq_getElem h0
    have hN0 : 0 < ns.length := by scalar_tac
    have hmo : meaning (treeView arena) k ids[0] = some ns[0] := by
      rw [hNg 0 h0, List.getElem?_eq_getElem hN0]
    obtain ⟨k1, rfl⟩ := meaning_pos hmo
    replace hoo : o = ids[0]? := hoo
    rw [hoo, hid]
    dsimp only
    step with is_docstring_eq h32 arena ids[0] k1 ns[0] hmo as ⟨b, hb⟩
    have hfp : Spec.Check.futurePrefixStart ns =
        if Spec.Check.isDocstring ns[0] = true then 1 else 0 := by
      cases ns with
      | nil => simp at hN0
      | cons a rest => simp [Spec.Check.futurePrefixStart]
    split
    next hbt =>
      simp only [WP.spec_ok]
      rw [hfp, ← hb]
      simp only [hbt, ↓reduceIte]
      exact ⟨rfl, by scalar_tac⟩
    next hbf =>
      simp only [WP.spec_ok]
      rw [hfp, ← hb]
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨rfl, by scalar_tac⟩
  · have hz : ids.length = 0 := by scalar_tac
    have hnz : ns = [] := List.eq_nil_of_length_eq_zero (by scalar_tac)
    replace hoo : o = ids[0]? := hoo
    rw [hoo, List.getElem?_eq_none (by scalar_tac)]
    dsimp only
    simp [hnz, Spec.Check.futurePrefixStart]

theorem check_future_imports_correct (h32 : U32.max < Usize.max) (source : Slice U8)
    (arena : tree.Tree) (ns : List Spec.Node)
    (hm : Means (treeView arena) arena.root (.module ns)) :
    check.check_future_imports source arena ⦃ r =>
      CheckResult (Spec.futureFeature (specSrc source) (.module ns)) r ⦄ := by
  obtain ⟨k, hk⟩ := hm
  obtain ⟨k0, rfl⟩ := meaning_pos hk
  obtain ⟨nd, body, ti, hn, hkind, ids, hs, hmap⟩ := meaning_module hk
  unfold check.check_future_imports
  step with module_body_eq h32 arena nd body ti hn hkind as ⟨o, ho⟩
  subst ho
  dsimp only
  step with future_prefix_start_eq h32 arena body ids ns k0 hs hmap as ⟨i, hi, hile⟩
  unfold check.scan_future_imports
  step with scan_loop_eq h32 source arena body ids ns k0 hs hmap _ i rfl hile as ⟨r, hr⟩
  refine CheckResult.congr ?_ hr
  unfold Spec.futureFeature Spec.Check.futureBad FutureQ
  rw [hi]

end seedbed_python.checkpass
