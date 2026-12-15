import Proofs.Parser.DefinitionFunctionBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def fnBlock (source : Slice U8) (state2 : Parser) (body_start x : Usize)
    (head : definition.FunctionHead) (returns : Option tree.NodeId) (decorators : Slice tree.NodeId) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let (r2, state3) ← compound.parse_block source state2 body_start x
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | core.ops.control_flow.ControlFlow.Continue val2 =>
    match val2 with
    | none =>
      let r3 ← no_match tree.NodeId
      ok (r3, state3)
    | some body =>
      definition.finish_function state3
        { is_async := head.is_async, «name» := head.name, params := head.params, returns,
          type_params := head.type_params, body := body.value } decorators (head.start, body.«end»)
        head.empty_at
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r3, state3)

theorem fn_block_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .function_def_raw seeds pos.val) (he : EndsEof toks)
    (hB : ListSpec st toks src .block compound.parse_block x)
    (s s2 : Parser) (head : definition.FunctionHead) (returns : Option tree.NodeId)
    (decs : Slice tree.NodeId) (bs i : Usize) (isA : Bool) (k : Nat) (av : Spec.Node)
    (rv : Option Spec.Node) (tv dv : List Spec.Node) (acc : List (Spec.PTree Spec.Value))
    (hbs : bs.val < toks.val.length) (hpos : pos.val < bs.val) (hstart : head.start.val = pos.val)
    (hA : head.is_async = isA) (hti : i.val < toks.val.length)
    (htr : head.name = (toks.val[i.val]'hti).range) (hel : head.empty_at.val < toks.val.length)
    (hg2 : Good toks s2) (hgr : Grow s s2) (hml : s2.memo.val.length = toks.val.length)
    (hmem : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s2) s2.memo.val)
    (hms : MemoSolid toks s2.memo.val)
    (hav1 : ∀ a, head.params = some a → Means (viewOf s2) a av)
    (hav2 : head.params = none → av = .arguments [] [] none [] [] none []
      (Spec.extra (specToks toks) head.empty_at.val head.empty_at.val))
    (hret : OptMeans (viewOf s2) returns rv)
    (hmt : MeansAll (viewOf s2) head.type_params.val tv) (hmd : MeansAll (viewOf s2) decs.val dv)
    (hact : ∀ q bs', (Spec.grammar st).action (specSrc src) (specToks toks) .function_def_raw pos.val q
      (.alt k (.seq (acc ++ [.val (.nodes bs')]))) =
        .node (fnNode isA (Spec.tokSpan (specToks toks) i.val) av [] bs' rv tv
          (Spec.extra (specToks toks) pos.val q))) :
    fnBlock src s2 bs x head returns decs ⦃ r s' =>
      AltPostS st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n [.ref .block] acc bs.val) f
        (FunQ st (specSrc src) (specToks toks) pos.val k dv) s r s' ⦄ := by
  unfold fnBlock
  step with hB seeds s2 bs he (SeedsFit.later hfit hpos) hg2 hbs hml hmem hms as ⟨r2, s3, h2⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h2
  step as ⟨cf2, hcf2⟩
  cases cf2 with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf2
      subst hcf2
      step*
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      exact ⟨c1, hgr.trans c2, trivial, trivial, trivial, lcl_err st toks src _ _ _ _ hf _ _ _ _ c6⟩
  | Continue val2 =>
    simp only [unbranch] at hcf2
    subst hcf2
    cases val2 with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨c1, hgr.trans c2, trivial, trivial, ⟨c5, c7⟩, ev_ref_fail st _ _ .block _ _ _ (ev_run c6)⟩
    | some body =>
      simp only []
      obtain ⟨vs, hsa, hmbody⟩ := c6
      obtain ⟨c31, c32, c33, c34⟩ := c3
      step with finish_function_spec toks hr s3
        { is_async := head.is_async, «name» := head.name, params := head.params, returns,
          type_params := head.type_params, body := body.value } decs head.start body.«end» head.empty_at
        av rv vs dv tv c1 c32 hel (fun a h => (hav1 a h).grow c2.2) hav2 (hret.grow c2.2)
        (by simpa [alloc.vec.Vec.deref] using hmbody) (hmd.grow c2.2) (hmt.grow c2.2)
        as ⟨r3, s4, f1, f2, f3, f4⟩
      rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hmean⟩
      · exact ⟨f1, hgr.trans (c2.trans f2), trivial, trivial, trivial, hbig⟩
      · refine ⟨f1, hgr.trans (c2.trans f2), ⟨by scalar_tac, c32, hid⟩, c4,
          ⟨by rw [f3]; exact MemoCorrect.grow c5 f2.2, by rw [f3]; exact c7⟩,
          .seq (acc ++ [.val (.nodes vs)]),
          ev_ref_ok st _ _ .block _ _ _ _ _ (ev_run hsa) (eventually_const (fun n => by simp [SQ_nil])),
          _, hact _ _, ?_⟩
        rw [decF_fnNode]
        have hsp : head.start.val = pos.val := hstart
        simp only [hsp, hA] at hmean
        rw [tokSpan_spec toks i.val hti]
        have hnm : specSpan head.name = specSpan (toks.val[i.val]'hti).range := by rw [htr]
        rw [hnm] at hmean
        cases isA <;> simpa [fnNode] using hmean

end seedbed_python.parser
