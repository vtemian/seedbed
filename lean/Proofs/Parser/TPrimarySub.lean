import Proofs.Parser.TPrimaryAttr
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def subTailP : Hit tree.NodeId → RuleFn := fun value src state1 pos budget => do
  let b ← parser.«at» state1 value.«end» token.TokenKind.Lsqb
  if b
  then
    let i ← value.«end» + 1#usize
    let (r1, state2) ← expression.parse_slices src state1 i budget
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      match val1 with
      | none =>
        let r2 ← no_match tree.NodeId
        ok (r2, state2)
      | some slice =>
        let b1 ← parser.«at» state2 slice.«end» token.TokenKind.Rsqb
        if b1
        then
          let i1 ← slice.«end» + 1#usize
          let (r2, state3) ← target.followed_by_lookahead src state2 i1 budget
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            if val2
            then
              action.finish state3 (tree.NodeKind.Expr (tree.Expr.Subscript value.value slice.value
                tree.ExprContext.Load)) pos i1
            else
              let r3 ← no_match tree.NodeId
              ok (r3, state3)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
            ok (r3, state3)
        else
          let r2 ← no_match tree.NodeId
          ok (r2, state2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r2, state2)
  else
    let r1 ← no_match tree.NodeId
    ok (r1, state1)

theorem tp_subscript_eq : target.t_primary_subscript = seedThen .TPrimary subTailP := by
  funext src s pos x
  unfold target.t_primary_subscript seedThen subTailP
  rw [parse_tprimary_eq]
  rfl

theorem sub_tailP_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (he : EndsEof toks) (hr : Room toks) (hf : f ≤ x.val / 2)
    (hS : RuleSpec st toks src .slices expression.parse_slices x)
    (hL : LookaheadSpec st toks src x) :
    TailSpec st toks src seeds pos x
      [.tok .Lsqb, .ref .slices, .tok .Rsqb, .ahead (.ref .t_lookahead)] subTailP f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .t_primary pos.val nodes (.alt 1 t) hit) := by
  intro hlater s left lv hg hml hm hms hmv hpq hqle hqlt hn0 hsol
  have ht := hg.1
  unfold subTailP
  step with at_kind_spec s left.«end» .Lsqb
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s left.«end».val .Lsqb ht hlt hk
    have hnext := next_lt_at he ht hlt hk (by simp)
    step as ⟨i, hi⟩
    have hiq : i.val = left.«end».val + 1 := by scalar_tac
    have hF1 : ∀ n, SQ st (specSrc src) (specToks toks) n
        [.tok .Lsqb, .ref .slices, .tok .Rsqb, .ahead (.ref .t_lookahead)] [.val (.node lv)] left.«end».val =
        (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (left.«end».val + 1) .slices).bind
          (kont st (specSrc src) (specToks toks) n [.tok .Rsqb, .ahead (.ref .t_lookahead)]
            [.val (.node lv), .tok left.«end».val]) := by
      intro n
      simp only [SQ_tok, hk', ↓reduceIte, SQ_ref]
      rfl
    rw [show (fun n => SQ st (specSrc src) (specToks toks) n
        [.tok .Lsqb, .ref .slices, .tok .Rsqb, .ahead (.ref .t_lookahead)] [.val (.node lv)] left.«end».val) =
        fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (left.«end».val + 1) .slices).bind
          (kont st (specSrc src) (specToks toks) n [.tok .Rsqb, .ahead (.ref .t_lookahead)]
            [.val (.node lv), .tok left.«end».val]) from funext hF1]
    step with hS seeds s i he (hlater _ _ (by scalar_tac)) hg (by rw [hiq]; exact hnext) hml hm hms
      as ⟨r1, s1, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
    rw [hiq] at g6
    step as ⟨cf1, hcf1⟩
    cases cf1 with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err err =>
        simp only [unbranch] at hcf1
        subst hcf1
        step*
        obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
        exact ⟨g1, g2, trivial, trivial, trivial, ln_err st toks src _ _ _ _ hf _ _ _ _ g6⟩
    | Continue val1 =>
      simp only [unbranch] at hcf1
      subst hcf1
      cases val1 with
      | none =>
        simp only []
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lc_none st toks src _ _ _ _ g6⟩
      | some slice =>
        simp only []
        obtain ⟨sv, hsa, hsm⟩ := g6
        obtain ⟨h31, h32, h33⟩ := g3
        step with at_kind_spec s1 slice.«end» .Rsqb
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
        split
        · rename_i hbb1
          obtain ⟨hlt1, hk1⟩ := hb1.mp hbb1
          have hk1' := kindAt_of_at toks s1 slice.«end».val .Rsqb g1.1 hlt1 hk1
          have hlt1' : slice.«end».val < toks.val.length := by rw [← g1.1]; exact hlt1
          have hkt : (toks.val[slice.«end».val]'hlt1').kind = .Rsqb := by
            have := g1.1
            subst this
            exact hk1
          have hnext1 := next_lt_at he g1.1 hlt1 hk1 (by simp)
          step as ⟨i1, hi1⟩
          have hi1q : i1.val = slice.«end».val + 1 := by scalar_tac
          have hK : (fun n => kont st (specSrc src) (specToks toks) n
              [.tok .Rsqb, .ahead (.ref .t_lookahead)] [.val (.node lv), .tok left.«end».val]
              (resOf (.matched (.node sv) slice.«end».val))) = fun n =>
              (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] i1.val .t_lookahead).bind
                (aheadK (.seq [.val (.node lv), .tok left.«end».val, .val (.node sv), .tok slice.«end».val,
                  .empty]) i1.val) := by
            funext n
            simp only [kont, resOf, SQ_tok, hk1', ↓reduceIte, SQ_ahead, hi1q, List.cons_append,
              List.nil_append]
          step with followed_spec st toks src x hL seeds s1 i1 he (hlater _ _ (by scalar_tac)) g1
            (by rw [hi1q]; exact hnext1) (by rw [g2.1]; exact hml) g5 g7 as ⟨r2, s2, j1, j2, j5, j6, j7⟩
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
              refine agree_bind (mono_run st _ _ (left.«end».val + 1) .slices) (ev_run hsa) ?_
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
              have hlt' : pos.val < i1.val := by scalar_tac
              have hle : i1.val ≤ toks.val.length := by scalar_tac
              step with finish_range toks s2 (.Expr (.Subscript left.value slice.value .Load)) pos i1 j1 hr
                hlt' hle as ⟨r3, s3, f1, f2, f3, f4⟩
              rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
              · exact ⟨f1, (g2.trans j2).trans f2, trivial, trivial, trivial, hlen⟩
              · have hi1' : i1.val - 1 = slice.«end».val := by scalar_tac
                have hs2 : Spec.isLayoutKind (toks.val[i1.val - 1]).kind = false := by
                  simp only [hi1']
                  rw [hkt]
                  rfl
                have hgrow : (viewOf s1).Sub (viewOf s2) := j2.2
                refine ⟨f1, (g2.trans j2).trans f2, ⟨by scalar_tac, hle, by rw [viewOf_nodes hn]; simp [hid]⟩,
                  ⟨by scalar_tac, hel, hs2⟩,
                  ⟨by rw [f3]; exact MemoCorrect.grow j5 f2.2, by rw [f3]; exact j7⟩,
                  .seq [.val (.node lv), .tok left.«end».val, .val (.node sv), .tok slice.«end».val, .empty],
                  ?_, ⟨.subscript lv sv .Load (Spec.extra (specToks toks) pos.val i1.val),
                    tp_sub_action st _ _ _ _ _ _ _ _, ?_⟩⟩
                · refine eventually_bind (ev_run hsa) ?_
                  rw [hK]
                  exact ak_some st toks src _ _ _ _ _ hsb
                · rw [extra_range toks pos.val i1.val hpl hel (by scalar_tac) hs2, hn]
                  exact subscript_ctx_means .Load (viewOf s2) _ _ _ _ _ _ hid
                    (hmv.grow (g2.trans j2).2) (hsm.grow hgrow)
        · rename_i hbb1
          have hk1' := kindAt_of_not_at toks s1 slice.«end».val .Rsqb g1.1 (fun h => hbb1 (hb1.mpr h))
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
          exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, ln_yes st toks src _ _ _ sv _ _ _ hsa (fun n => by
            simp [SQ_tok, hk1'])⟩
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    have hn1 : Spec.kindAt (specToks toks) left.«end».val ≠ some .Lsqb :=
      kindAt_of_not_at toks s _ _ ht (fun h => hb (hbb.mpr h))
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp only [SQ_tok, hn1, ↓reduceIte])⟩

end seedbed_python.parser
