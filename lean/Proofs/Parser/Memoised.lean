import Proofs.Parser.Chain
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def viaDescend (g : RuleFn) : RuleFn := fun src s pos b => do
  let r ← descend s pos b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val => g src s pos val
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r1, s)

def memoBody (M : Memoized) : RuleFn := fun src s pos x => memoized src s pos x M

theorem viaDescend_zero (g : RuleFn) (src : Slice U8) (s : Parser) (pos x : Usize) (hx : x.val = 0) :
    viaDescend g src s pos x ⦃ r s' => s' = s ∧ ∃ o, r = .Err (.TooDeep o) ⦄ := by
  unfold viaDescend
  step with descend_full as ⟨r0, hr0⟩
  step as ⟨cf, hcf⟩
  rcases hr0 with ⟨y, rfl, hy⟩ | ⟨hb0, o, rfl⟩
  · scalar_tac
  · cases cf with
    | Continue y => simp [unbranch] at hcf
    | Break e =>
      cases e with
      | Ok y => exact nomatch y
      | Err e =>
        simp [unbranch] at hcf
        subst hcf
        step*
        simp_all [resErr]

theorem viaDescend_pos {P : core.result.Result (Option (Hit tree.NodeId)) error.ParseError → Parser → Prop}
    (g : RuleFn) (src : Slice U8) (s : Parser) (pos x : Usize) (hx : 0 < x.val)
    (hg : ∀ y, y.val + 1 = x.val → g src s pos y ⦃ r s' => P r s' ⦄) :
    viaDescend g src s pos x ⦃ r s' => P r s' ⦄ := by
  unfold viaDescend
  step with descend_full as ⟨r0, hr0⟩
  step as ⟨cf, hcf⟩
  rcases hr0 with ⟨y, rfl, hy⟩ | ⟨hb0, o, rfl⟩
  · cases cf with
    | Break e => cases e with
      | Ok y => exact nomatch y
      | Err e => simp [unbranch] at hcf
    | Continue y =>
      simp only [unbranch, core.result.Result.Ok.injEq] at hcf
      subst hcf
      exact hg _ hy
  · scalar_tac

theorem desc_rule_step (toks : alloc.vec.Vec token.Token) (src : Slice U8) (R : Spec.Rule)
    (g : RuleFn) (b : Usize) (hg : ∀ c, c.val + 1 = b.val → RawSpec toks src R g c) :
    RuleSpec toks src R (viaDescend g) b := by
  intro seeds s pos he hfit hgd hp hml hm hms
  by_cases hb : b.val = 0
  · refine WP.spec_mono (viaDescend_zero g src s pos b hb) ?_
    rintro ⟨r, s1⟩ ⟨rfl, o, rfl⟩
    refine ⟨hgd, Grow.refl _, trivial, trivial, trivial, ?_, trivial⟩
    simp only [Agrees, hb, Nat.zero_div]
    exact parseRule_zero _ _ _ _
  · refine viaDescend_pos g src s pos b (by scalar_tac) (fun y hy => ?_)
    have hf : (y.val + 1) / 2 = b.val / 2 := by rw [hy]
    have h := hg y hy seeds s pos he hfit hgd hp hml hm hms
    rw [hf] at h
    exact h

theorem memoized_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8) (M : Memoized)
    (raw : RuleFn) (hraw : ∀ src s pos x, memo_dispatch src s pos x M = raw src s pos x)
    (x : Usize) (hR : RawSpec toks src (specRule M) raw x) :
    RawSpec toks src (specRule M) (memoBody M) x := by
  intro seeds s pos he hfit hg hp hml hm hms
  have hseed : seeds M pos.val = none := SeedsFit.none_at hfit (fun h => Nat.lt_irrefl _ h)
  unfold memoBody memoized
  step with memo_get_exact as ⟨m, hm1, hm2⟩
  split
  · rw [hraw]
    step with hR seeds s pos he hfit hg hp hml hm hms as ⟨r1, s1, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
    step as ⟨cf1, hcf1⟩
    cases cf1 with
    | Continue val =>
      simp only [unbranch] at hcf1
      subst hcf1
      simp only []
      step with remember_exact s1 pos M val g1.2.2
        (storable_of_hit (toks := toks) (s := s1) (pos := pos) (found := val) hm.1.1 g3)
        as ⟨r2, s2, k1, k2, k3, kpats, kv, k4, k5⟩
      obtain ⟨u1, u2, u3, u4⟩ := memo_update toks src seeds s1 s2 pos M val _ g1 g5 g7
        g3 g4 hseed g6 k2 k3 kpats kv k4 k5
      subst k1
      refine ⟨u1, g2.trans u2, ?_, g4, u3, ?_, u4⟩
      · exact g3.mono u2
      · rw [show viewOf s2 = viewOf s1 by simp only [viewOf, k3]]; exact g6
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e =>
        simp only [unbranch] at hcf1
        subst hcf1
        step*
        subst_vars
        exact ⟨g1, g2, trivial, trivial, g5, by simpa [resErr] using g6, g7⟩
  · have hl : pos.val < s.memo.val.length := by
      by_contra hc
      have := hm2 (by scalar_tac)
      cases this
    have he := hm.2 pos.val hl M
    rw [hseed, ← hm1 hl] at he
    step*
    subst_vars
    exact ⟨hg, Grow.refl s, trivial, trivial, hm, he, hms⟩
  · rename_i node e
    have hl : pos.val < s.memo.val.length := by
      by_contra hc
      have := hm2 (by scalar_tac)
      cases this
    have he := hm.2 pos.val hl M
    rw [hseed, ← hm1 hl] at he
    have hfit := hg.2.1 pos.val hl M
    rw [← hm1 hl] at hfit
    have hsol := hms pos.val hl M node e (by rw [← hm1 hl])
    step*
    subst_vars
    exact ⟨hg, Grow.refl s, hitOk_memoRes hfit, hsol, hm, he, hms⟩

theorem memo_rule_step (toks : alloc.vec.Vec token.Token) (src : Slice U8) (M : Memoized)
    (raw : RuleFn) (hraw : ∀ src s pos x, memo_dispatch src s pos x M = raw src s pos x)
    (b : Usize) (hR : ∀ c, c.val + 1 = b.val → RawSpec toks src (specRule M) raw c) :
    RuleSpec toks src (specRule M) (viaDescend (memoBody M)) b :=
  desc_rule_step toks src (specRule M) (memoBody M) b
    (fun c hc => memoized_spec toks src M raw hraw c (hR c hc))

end seedbed_python.parser
