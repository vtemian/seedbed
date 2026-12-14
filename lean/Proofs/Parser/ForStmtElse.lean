import Proofs.Parser.ForStmtHeaderSpec
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def forElseM (fl : compound.Flavor) (source : Slice U8) (state2 : Parser) (budget : Usize)
    (tgt iter : tree.NodeId) (body : alloc.vec.Vec tree.NodeId) (pos bend : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let (r3, state3) ← compound.parse_else_block source state2 bend budget
  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
  match cf3 with
  | core.ops.control_flow.ControlFlow.Continue val3 =>
    match val3 with
    | none =>
      let s := alloc.vec.Vec.deref (alloc.vec.Vec.new tree.NodeId)
      compound.finish_for state3 pos { target := tgt, iter := iter, body := body, flavor := fl } s bend
    | some hit =>
      let s := alloc.vec.Vec.deref hit.value
      compound.finish_for state3 pos { target := tgt, iter := iter, body := body, flavor := fl } s hit.«end»
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r4 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r4, state3)

theorem for_else_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (hr : Room toks) (he : EndsEof toks) (fl : compound.Flavor) (i : Nat)
    (A : List (Spec.PTree Spec.Value)) (tv iv : Spec.Node) (bs : List Spec.Node)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .for_stmt seeds pos.val)
    (hE : ListSpec st toks src .else_block compound.parse_else_block x)
    (hact : ∀ (p e : Nat) (os : List Spec.Node),
      (Spec.grammar st).action (specSrc src) (specToks toks) .for_stmt p e
        (.alt i (.seq (A ++ [.val (.nodes bs), .opt none]))) =
        .node (forNode fl tv iv bs [] (Spec.extra (specToks toks) p e)) ∧
      (Spec.grammar st).action (specSrc src) (specToks toks) .for_stmt p e
        (.alt i (.seq (A ++ [.val (.nodes bs), .opt (some (.val (.nodes os)))]))) =
        .node (forNode fl tv iv bs os (Spec.extra (specToks toks) p e)))
    (tgt iter : tree.NodeId) (body : alloc.vec.Vec tree.NodeId) (bend : Usize)
    (hpb : pos.val < bend.val) (hbl : bend.val ≤ toks.val.length) (hne : NotEof toks bend.val)
    (s2 : Parser) (hg : Good toks s2) (hml : s2.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s2) s2.memo.val)
    (hms : MemoSolid toks s2.memo.val)
    (hmt : Means (viewOf s2) tgt tv) (hmi : Means (viewOf s2) iter iv)
    (hmb : MeansAll (viewOf s2) body.val bs) :
    forElseM fl src s2 x tgt iter body pos bend ⦃ r s' =>
      AltPostS st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n [.opt (.ref .else_block)]
          (A ++ [.val (.nodes bs)]) bend.val) f
        (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .for_stmt pos.val nodes (.alt i t) hit)
        s2 r s' ⦄ := by
  unfold forElseM
  have hlt := notEof_lt he hne
  step with hE seeds s2 bend he (SeedsFit.later hfit hpb) hg hlt hml hm hms as ⟨r2, s3, h2⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h2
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
      refine ⟨b1, b2, trivial, trivial, trivial, ?_⟩
      cases e with
      | InvalidSyntax o => exact ev_optref_error st _ _ .else_block _ _ _ (ev_run b6)
      | TooDeep o =>
        exact optref_none_at st _ _ .else_block _ _ _ _
          (run_none_of_parseRule (parseRule_none_le st _ _ hf b6))
      | TooLarge => exact b6
  | Continue val2 =>
    simp only [unbranch] at hcf2
    subst hcf2
    cases val2 with
    | none =>
      simp only []
      step with finish_for_spec toks hr s3 ⟨tgt, iter, body, fl⟩
        (alloc.vec.Vec.deref (alloc.vec.Vec.new tree.NodeId)) pos bend tv iv bs [] b1 hbl
        (hmt.grow b2.2) (hmi.grow b2.2) (hmb.grow b2.2) (MeansAll.nil _) as ⟨r3, s4, f1, f2, f3, f4⟩
      rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hmean⟩
      · exact ⟨f1, b2.trans f2, trivial, trivial, trivial, hbig⟩
      · refine ⟨f1, b2.trans f2, ⟨by scalar_tac, hbl, hid⟩, hne,
          ⟨by rw [f3]; exact b5.grow f2.2, by rw [f3]; exact b7⟩,
          .seq (A ++ [.val (.nodes bs), .opt none]), ?_, _, (hact pos.val bend.val []).1, hmean⟩
        exact ev_optref_fail st _ _ .else_block _ _ _ (ev_run b6) (eventually_const (fun n => by rw [SQ_nil]; simp))
    | some hit =>
      simp only []
      obtain ⟨os, hsE, hmE⟩ := b6
      obtain ⟨c1, c2, c3, c4⟩ := b3
      step with finish_for_spec toks hr s3 ⟨tgt, iter, body, fl⟩ (alloc.vec.Vec.deref hit.value) pos hit.«end»
        tv iv bs os b1 c2 (hmt.grow b2.2) (hmi.grow b2.2) (hmb.grow b2.2)
        (by simpa [alloc.vec.Vec.deref] using hmE) as ⟨r3, s4, f1, f2, f3, f4⟩
      rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hmean⟩
      · exact ⟨f1, b2.trans f2, trivial, trivial, trivial, hbig⟩
      · refine ⟨f1, b2.trans f2, ⟨by scalar_tac, c2, hid⟩, b4,
          ⟨by rw [f3]; exact b5.grow f2.2, by rw [f3]; exact b7⟩,
          .seq (A ++ [.val (.nodes bs), .opt (some (.val (.nodes os)))]), ?_,
          _, (hact pos.val hit.«end».val os).2, hmean⟩
        exact lift_optref_hit_ev st _ _ .else_block _ _ _ _ _ (ev_run hsE) (eventually_const (fun n => by rw [SQ_nil]; simp))

end seedbed_python.parser
