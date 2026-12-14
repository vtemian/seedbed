import Proofs.Parser.TPrimaryGen
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def callRestP (func : Hit tree.NodeId) (pos : Usize) (args kws : alloc.vec.Vec tree.NodeId)
    (after : Usize) (src : Slice U8) (x : Usize) (state2 : Parser) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let b1 ← parser.«at» state2 after token.TokenKind.Rpar
  if b1
  then
    let i1 ← after + 1#usize
    let (r2, state3) ← target.followed_by_lookahead src state2 i1 x
    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf2 with
    | core.ops.control_flow.ControlFlow.Continue val2 =>
      if val2
      then
        addTwo (alloc.vec.Vec.deref args) (alloc.vec.Vec.deref kws)
          (fun val3 val4 state5 => do
            parser.action.finish state5 (tree.NodeKind.Expr (tree.Expr.Call func.value val3 val4)) pos i1)
          state3
      else
        let r3 ← parser.no_match tree.NodeId
        ok (r3, state3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r3, state3)
  else
    let r2 ← parser.no_match tree.NodeId
    ok (r2, state2)

def callTailP : Hit tree.NodeId → RuleFn := fun func src s1 pos x => do
  let b ← parser.«at» s1 func.«end» token.TokenKind.Lpar
  if b
  then
    let i ← func.«end» + 1#usize
    let (r1, state2) ← expression.parse_arguments src s1 i x
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (args, keywords, after) ←
        match val1 with
        | none => ok (alloc.vec.Vec.new tree.NodeId, alloc.vec.Vec.new tree.NodeId, i)
        | some hit =>
          let (v, v1) := hit.value
          ok (v, v1, hit.«end»)
      callRestP func pos args keywords after src x state2
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r2, state2)
  else
    let r1 ← parser.no_match tree.NodeId
    ok (r1, s1)

theorem tp_call_eq : target.t_primary_call = seedThen .TPrimary callTailP := by
  funext src s pos x
  unfold target.t_primary_call seedThen callTailP callRestP addTwo
  rw [parse_tprimary_eq]
  rfl

theorem callRestP_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (he : EndsEof toks) (hr : Room toks)
    (hL : LookaheadSpec st toks src x) (hlater : ∀ N q, pos.val < q → SeedsFit N seeds q)
    (s s2 : Parser) (left : Hit tree.NodeId) (lv : Spec.Node)
    (mid : Option (Spec.PTree Spec.Value)) (after : Usize) (args kws : alloc.vec.Vec tree.NodeId)
    (ids kids : List tree.NodeId) (avs kvs : List Spec.Node)
    (hg1 : Good toks s2) (hgrow : Grow s s2) (hml : s2.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s2) s2.memo.val)
    (hms : MemoSolid toks s2.memo.val)
    (hmv : Means (viewOf s2) left.value lv)
    (hargs : (alloc.vec.Vec.deref args).val = ids) (hkws : (alloc.vec.Vec.deref kws).val = kids)
    (hma : MeansAll (viewOf s2) ids avs) (hmk : MeansAll (viewOf s2) kids kvs)
    (hpos : pos.val < after.val)
    (hAct : ∀ q, (Spec.grammar st).action (specSrc src) (specToks toks) .t_primary pos.val q
      (.alt 3 (.seq [.val (.node lv), .tok left.«end».val, .opt mid, .tok after.val, .empty])) =
        .node (.call lv avs kvs (Spec.extra (specToks toks) pos.val q))) :
    callRestP left pos args kws after src x s2 ⦃ r s' => AltPost st toks src seeds pos
      (fun n => SQ st (specSrc src) (specToks toks) n [.tok .Rpar, .ahead (.ref .t_lookahead)]
        [.val (.node lv), .tok left.«end».val, .opt mid] after.val) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .t_primary pos.val nodes (.alt 3 t) hit)
      s r s' ⦄ := by
  unfold callRestP
  have ht2 := hg1.1
  step with at_kind_spec s2 after .Rpar
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb2, hbb2⟩
  split
  · rename_i hb2
    obtain ⟨hlt2, hk2⟩ := hbb2.mp hb2
    have hk2' := kindAt_of_at toks s2 after.val .Rpar ht2 hlt2 hk2
    have hlt2' : after.val < toks.val.length := by rw [← ht2]; exact hlt2
    have hkn : (toks.val[after.val]'hlt2').kind = .Rpar := by
      simp only [← ht2]; exact hk2
    have hnext := next_lt_at he ht2 hlt2 hk2 (by simp)
    step as ⟨i1, hi1⟩
    have hi1q : i1.val = after.val + 1 := by scalar_tac
    have hF : (fun n => SQ st (specSrc src) (specToks toks) n [.tok .Rpar, .ahead (.ref .t_lookahead)]
        [.val (.node lv), .tok left.«end».val, .opt mid] after.val) = fun n =>
        (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] i1.val .t_lookahead).bind
          (aheadK (.seq [.val (.node lv), .tok left.«end».val, .opt mid, .tok after.val, .empty]) i1.val) := by
      funext n
      simp only [SQ_tok, hk2', ↓reduceIte, SQ_ahead, hi1q, List.cons_append, List.nil_append]
    rw [hF]
    step with followed_spec st toks src x hL seeds s2 i1 he (hlater _ _ (by scalar_tac)) hg1
      (by rw [hi1q]; exact hnext) hml hm hms as ⟨r2, s3, j1, j2, j5, j6, j7⟩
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
        exact ⟨j1, hgrow.trans j2, trivial, trivial, trivial, ak_err st toks src _ _ _ hf _ _ _ _ j6⟩
    | Continue val2 =>
      simp only [unbranch] at hcf2
      subst hcf2
      cases val2 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨j1, hgrow.trans j2, trivial, trivial, ⟨j5, j7⟩, ak_none st toks src _ _ _ j6⟩
      | true =>
        simp only [↓reduceIte]
        obtain ⟨w', q2, hsb⟩ := j6
        refine addTwo_spec toks s3 _ _ _ (fun r s' => AltPost st toks src seeds pos
          (fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] i1.val .t_lookahead).bind
            (aheadK (.seq [.val (.node lv), .tok left.«end».val, .opt mid, .tok after.val, .empty]) i1.val)) f
          (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .t_primary pos.val nodes (.alt 3 t) hit)
          s r s')
          j1 hr ?_ ?_
        · intro val2 val3 s4 k1 k2 k3 k4 k5 k6 k7 k8
          have hlt3 : pos.val < i1.val := by scalar_tac
          have hle : i1.val ≤ toks.val.length := by scalar_tac
          step with finish_range toks s4 (.Expr (.Call left.value val2 val3)) pos i1 k1 hr hlt3 hle as
            ⟨r5, s5, f1, f2, f3, f4⟩
          rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
          · exact ⟨f1, hgrow.trans (j2.trans (k2.trans f2)), trivial, trivial, trivial, hlen⟩
          · have hi1' : i1.val - 1 = after.val := by scalar_tac
            have hs2 : Spec.isLayoutKind (toks.val[i1.val - 1]).kind = false := by
              simp only [hi1']
              rw [hkn]
              rfl
            have hsub23 : (viewOf s2).Sub (viewOf s3) := j2.2
            have hsub : (viewOf s3).Sub (viewOf s4) := k2.2
            have hsub24 : (viewOf s2).Sub (viewOf s4) := hsub23.trans hsub
            have hsl := slice_two (viewOf s3).lists ids kids
            have ha : slice (viewOf s4).lists val2.start.val val2.len.val = some ids := by
              rw [k5, k6, k4, hargs, hkws]
              exact hsl.1
            have hk : slice (viewOf s4).lists val3.start.val val3.len.val = some kids := by
              rw [k7, k8, k4, hargs, hkws]
              exact hsl.2
            have hcm := call_means (viewOf s4) id left.value val2 val3 ⟨(toks.val[pos.val]).range.start,
              (toks.val[i1.val - 1]).range.«end»⟩ lv avs kvs ids kids hid (hmv.grow hsub24) ha hk
              (hma.grow hsub24) (hmk.grow hsub24)
            refine ⟨f1, hgrow.trans (j2.trans (k2.trans f2)), ⟨by scalar_tac, hle, by rw [viewOf_nodes hn]; simp [hid]⟩,
              ⟨by scalar_tac, hel, hs2⟩,
              ⟨by rw [f3, k3]; exact MemoCorrect.grow j5 (hsub.trans f2.2), by rw [f3, k3]; exact j7⟩,
              .seq [.val (.node lv), .tok left.«end».val, .opt mid, .tok after.val, .empty],
              ak_some st toks src _ _ _ _ _ hsb,
              ⟨.call lv avs kvs (Spec.extra (specToks toks) pos.val i1.val), hAct _, ?_⟩⟩
            rw [extra_range toks pos.val i1.val hpl hel (by scalar_tac) hs2, hn]
            exact hcm
        · intro s' h1' h2' h3'
          exact ⟨h1', hgrow.trans (j2.trans h2'), trivial, trivial, trivial, h3'⟩
  · rename_i hb2
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    refine ⟨hg1, hgrow, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => ?_)⟩
    have hn := kindAt_of_not_at toks s2 _ _ ht2 (fun h => hb2 (hbb2.mpr h))
    simp only [SQ_tok, hn, ↓reduceIte]

end seedbed_python.parser
