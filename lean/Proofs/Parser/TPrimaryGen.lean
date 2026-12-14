import Proofs.Parser.TPrimarySub
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def genTailP : Hit tree.NodeId → RuleFn := fun func src s1 pos x => do
  let (r1, state2) ← expression.parse_genexp src s1 func.«end» x
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none =>
      let r2 ← parser.no_match tree.NodeId
      ok (r2, state2)
    | some generator =>
      let (r2, state3) ← target.followed_by_lookahead src state2 generator.«end» x
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        if val2
        then
          let v ← action.singleton_seq generator.value
          addTwo (alloc.vec.Vec.deref v) (alloc.vec.Vec.deref (alloc.vec.Vec.new tree.NodeId))
            (fun val3 val4 state5 => action.finish state5 (tree.NodeKind.Expr (tree.Expr.Call
              func.value val3 val4)) pos generator.«end») state3
        else
          let r3 ← parser.no_match tree.NodeId
          ok (r3, state3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
        ok (r3, state3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r2, state2)

theorem tp_generator_eq : target.t_primary_generator = seedThen .TPrimary genTailP := by
  funext src s pos x
  unfold target.t_primary_generator seedThen genTailP addTwo
  rw [parse_tprimary_eq]
  rfl

theorem gen_tailP_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (he : EndsEof toks) (hr : Room toks)
    (hG : RuleSpec st toks src .genexp expression.parse_genexp x)
    (hL : LookaheadSpec st toks src x) :
    TailSpec st toks src seeds pos x [.ref .genexp, .ahead (.ref .t_lookahead)] genTailP f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .t_primary pos.val nodes (.alt 2 t) hit) := by
  intro hfq s left lv hg hml hm hms hmv hpq hqle hqlt hn0 hsol
  have hFfun : (fun n => SQ st (specSrc src) (specToks toks) n [.ref .genexp, .ahead (.ref .t_lookahead)]
      [.val (.node lv)] left.«end».val) = fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n []
        left.«end».val .genexp).bind (kont st (specSrc src) (specToks toks) n [.ahead (.ref .t_lookahead)]
        [.val (.node lv)]) := funext (fun n => SQ_ref st _ _ n .genexp _ _ _)
  rw [hFfun]
  unfold genTailP
  step with hG seeds s left.«end» he (hfq .genexp left.«end».val hpq) hg hqlt hml hm hms as
    ⟨r1, s2, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      exact ⟨g1, g2, trivial, trivial, trivial, ln_err st toks src _ _ _ _ hf _ _ _ _ g6⟩
  | Continue val1 =>
    simp only [unbranch] at hcf
    subst hcf
    cases val1 with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lc_none st toks src _ _ _ _ g6⟩
    | some gen =>
      simp only []
      obtain ⟨gv, hsa, hgm⟩ := g6
      obtain ⟨g31, g32, g33⟩ := g3
      obtain ⟨hs0, hs1, hs2⟩ := g4
      have hgl : gen.«end».val < toks.val.length := lt_of_solid he ⟨hs0, hs1, hs2⟩ g32
      have hK : (fun n => kont st (specSrc src) (specToks toks) n [.ahead (.ref .t_lookahead)]
          [.val (.node lv)] (resOf (.matched (.node gv) gen.«end».val))) = fun n =>
          (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] gen.«end».val .t_lookahead).bind
            (aheadK (.seq [.val (.node lv), .val (.node gv), .empty]) gen.«end».val) := by
        funext n
        simp only [kont, resOf, SQ_ahead, List.cons_append, List.nil_append]
      step with followed_spec st toks src x hL seeds s2 gen.«end» he (hfq _ _ (by scalar_tac)) g1 hgl
        (by rw [g2.1]; exact hml) g5 g7 as ⟨r2, s3, j1, j2, j5, j6, j7⟩
      step as ⟨cf2, hcf2⟩
      cases cf2 with
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err err =>
          simp only [unbranch] at hcf2
          subst hcf2
          step*
          obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
          refine ⟨j1, g2.trans j2, trivial, trivial, trivial, ?_⟩
          refine agree_bind (mono_run st _ _ left.«end».val .genexp) (ev_run hsa) ?_
          rw [hK]
          exact ak_err st toks src _ _ _ hf _ _ _ _ j6
      | Continue val2 =>
        simp only [unbranch] at hcf2
        subst hcf2
        cases val2 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
          refine ⟨j1, g2.trans j2, trivial, trivial, ⟨j5, j7⟩, ?_⟩
          refine eventually_bind (ev_run hsa) ?_
          rw [hK]
          exact ak_none st toks src _ _ _ j6
        | true =>
          simp only [↓reduceIte]
          obtain ⟨w', q2, hsb⟩ := j6
          step with singleton_seq_content gen.value as ⟨v, hv⟩
          have hargs : (alloc.vec.Vec.deref v).val = [gen.value] := by simpa [alloc.vec.Vec.deref] using hv
          have hkws : (alloc.vec.Vec.deref (alloc.vec.Vec.new tree.NodeId)).val = [] := by
            simp [alloc.vec.Vec.deref, alloc.vec.Vec.new]
          refine addTwo_spec toks s3 _ _ _ (fun r s' => AltPost st toks src seeds pos
            (fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] left.«end».val .genexp).bind
              (kont st (specSrc src) (specToks toks) n [.ahead (.ref .t_lookahead)] [.val (.node lv)])) f
            (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .t_primary pos.val nodes (.alt 2 t) hit)
            s r s')
            j1 hr ?_ ?_
          · intro val2 val3 s4 k1 k2 k3 k4 k5 k6 k7 k8
            have hlt3 : pos.val < gen.«end».val := by scalar_tac
            step with finish_range toks s4 (.Expr (.Call left.value val2 val3)) pos gen.«end» k1 hr hlt3 g32 as
              ⟨r5, s5, f1, f2, f3, f4⟩
            rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
            · exact ⟨f1, g2.trans (j2.trans (k2.trans f2)), trivial, trivial, trivial, hlen⟩
            · have hsub2 : (viewOf s2).Sub (viewOf s3) := j2.2
              have hsub : (viewOf s3).Sub (viewOf s4) := k2.2
              have hsl := slice_two (viewOf s3).lists (alloc.vec.Vec.deref v).val
                (alloc.vec.Vec.deref (alloc.vec.Vec.new tree.NodeId)).val
              have ha : slice (viewOf s4).lists val2.start.val val2.len.val = some [gen.value] := by
                rw [k5, k6, k4, ← hargs]
                exact hsl.1
              have hk : slice (viewOf s4).lists val3.start.val val3.len.val = some [] := by
                rw [k7, k8, k4, hkws]
                have := hsl.2
                rw [hkws] at this
                exact this
              have hcm := call_means (viewOf s4) id left.value val2 val3 ⟨(toks.val[pos.val]).range.start,
                (toks.val[gen.«end».val - 1]).range.«end»⟩ lv [gv] [] [gen.value] []
                hid (hmv.grow (g2.2.trans (hsub2.trans hsub))) ha hk
                (MeansAll.single (hgm.grow (hsub2.trans hsub))) (MeansAll.nil _)
              refine ⟨f1, g2.trans (j2.trans (k2.trans f2)), ⟨by scalar_tac, g32, by rw [viewOf_nodes hn]; simp [hid]⟩,
                ⟨hs0, hs1, hs2⟩, ⟨by rw [f3, k3]; exact MemoCorrect.grow j5 (hsub.trans f2.2),
                  by rw [f3, k3]; exact j7⟩,
                .seq [.val (.node lv), .val (.node gv), .empty], ?_,
                ⟨.call lv [gv] [] (Spec.extra (specToks toks) pos.val gen.«end».val),
                  tp_gen_action st _ _ _ _ _ _, ?_⟩⟩
              · refine eventually_bind (ev_run hsa) ?_
                rw [hK]
                exact ak_some st toks src _ _ _ _ _ hsb
              · rw [extra_range toks pos.val gen.«end».val hpl hel hs0 hs2, hn]
                exact hcm
          · intro s' h1' h2' h3'
            exact ⟨h1', g2.trans (j2.trans h2'), trivial, trivial, trivial, h3'⟩

end seedbed_python.parser
