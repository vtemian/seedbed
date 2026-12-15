import Proofs.CheckFutureScan
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

open parser

theorem from_residual_err_bool (e : error.ParseError) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Bool
      (core.convert.FromSame error.ParseError) (.Err e) ⦃ r => r = .Err e ⦄ := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

def StepOk (src : List Nat) (n : Spec.Node) (r : core.result.Result Bool error.ParseError) : Prop :=
  (Spec.Check.isFutureFrom src n = false ∧ r = .Ok false) ∨
  (Spec.Check.isFutureFrom src n = true ∧ Spec.Check.futureNamesBad src n = false ∧
    r = .Ok true) ∨
  (Spec.Check.isFutureFrom src n = true ∧ Spec.Check.futureNamesBad src n = true ∧
    ∃ o, r = .Err (.InvalidSyntax o))

theorem future_import_step_eq (h32 : U32.max < Usize.max) (source : Slice U8) (arena : tree.Tree)
    (id : tree.NodeId) (k : Nat) (n : Spec.Node)
    (hm : meaning (treeView arena) k id = some n) :
    check.future_import_step source arena id ⦃ r => StepOk (specSrc source) n r ⦄ := by
  obtain ⟨k', rfl⟩ := meaning_pos hm
  unfold check.future_import_step
  step with stmt_view_eq h32 as ⟨sv, hsv⟩
  cases hs : stmtViewOf arena.nodes.val id with
  | Expression value =>
    rw [hs] at hsv
    subst hsv
    obtain ⟨nd, hn, hk⟩ := stmtViewOf_expr_inv hs
    obtain ⟨e, sp, rfl, -⟩ := forward_expr (v := treeView arena) hn hk hm
    simp only [WP.spec_ok]
    exact Or.inl ⟨rfl, rfl⟩
  | Other =>
    rw [hs] at hsv
    subst hsv
    simp only [WP.spec_ok]
    refine Or.inl ⟨?_, rfl⟩
    apply isFutureFrom_false
    intro m' ns l sp h
    subst h
    obtain ⟨nd, m, names, lvl, lv, hn, hk, -⟩ := meaning_from hm
    rw [stmtViewOf_from (ns := arena.nodes.val) hn hk] at hs
    cases hs
  | FromImport m names lvl =>
    rw [hs] at hsv
    subst hsv
    obtain ⟨nd, hn, hk⟩ := stmtViewOf_from_inv hs
    obtain ⟨lv, ns, sp, rfl, rfl, ids, hsl, hmap⟩ := forward_from (v := treeView arena) hn hk hm
    step with is_future_module_eq source m lv ns sp as ⟨b, hb⟩
    split
    next hbt =>
      unfold check.check_aliases
      step with aliases_loop_eq h32 source arena names ids ns k' hsl hmap _ 0#usize rfl
        (by scalar_tac) as ⟨r, hr⟩
      rw [List.drop_zero] at hr
      have hfut : Spec.Check.isFutureFrom (specSrc source)
          (.importFrom (m.map specSpan) ns lv.val sp) = true := by rw [← hb]; exact hbt
      rcases r with u | e
      · step with core.result.Result.Insts.CoreOpsTry.branch_Ok.spec as ⟨cf, hcf⟩
        subst hcf
        simp only [WP.spec_ok]
        refine Or.inr (Or.inl ⟨hfut, ?_, rfl⟩)
        have := hr.1.mp rfl
        simpa [Spec.Check.futureNamesBad] using this
      · step with core.result.Result.Insts.CoreOpsTry.branch_Err.spec as ⟨cf, hcf⟩
        subst hcf
        step with from_residual_err_bool as ⟨r3, hr3⟩
        subst hr3
        have hbad : ns.any (Spec.Check.aliasBad (specSrc source)) = true := by
          by_contra hc
          have : core.result.Result.Err e = core.result.Result.Ok () :=
            hr.1.mpr (by simpa using hc)
          cases this
        refine Or.inr (Or.inr ⟨hfut, by simpa [Spec.Check.futureNamesBad] using hbad, ?_⟩)
        obtain ⟨o, rfl⟩ := hr.2 e rfl
        exact ⟨o, rfl⟩
    next hbf =>
      simp only [WP.spec_ok]
      refine Or.inl ⟨?_, rfl⟩
      rw [← hb]
      simpa using hbf

end seedbed_python.checkpass
