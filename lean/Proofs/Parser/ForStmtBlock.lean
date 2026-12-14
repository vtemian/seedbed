import Proofs.Parser.ForStmtElse
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def forBlockM (fl : compound.Flavor) (source : Slice U8) (state1 : Parser) (budget : Usize) (pos : Usize)
    (header : Hit (tree.NodeId × tree.NodeId)) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let (r2, state2) ← compound.parse_block source state1 header.«end» budget
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | core.ops.control_flow.ControlFlow.Continue val2 =>
    match val2 with
    | none => let r3 ← no_match tree.NodeId
              ok (r3, state2)
    | some body =>
      let (ni, ni1) := header.value
      forElseM fl source state2 budget ni ni1 body.value pos body.«end»
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r3, state2)

theorem for_block_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (hr : Room toks) (he : EndsEof toks) (fl : compound.Flavor) (i : Nat)
    (A : List (Spec.PTree Spec.Value)) (tv iv : Spec.Node)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .for_stmt seeds pos.val)
    (hB : ListSpec st toks src .block compound.parse_block x)
    (hE : ListSpec st toks src .else_block compound.parse_else_block x)
    (hact : ∀ (bs : List Spec.Node) (p e : Nat) (os : List Spec.Node),
      (Spec.grammar st).action (specSrc src) (specToks toks) .for_stmt p e
        (.alt i (.seq (A ++ [.val (.nodes bs), .opt none]))) =
        .node (forNode fl tv iv bs [] (Spec.extra (specToks toks) p e)) ∧
      (Spec.grammar st).action (specSrc src) (specToks toks) .for_stmt p e
        (.alt i (.seq (A ++ [.val (.nodes bs), .opt (some (.val (.nodes os)))]))) =
        .node (forNode fl tv iv bs os (Spec.extra (specToks toks) p e)))
    (tgt iter : tree.NodeId) (hend : Usize) (hpe : pos.val < hend.val) (hlt : hend.val < toks.val.length)
    (s1 : Parser) (hg : Good toks s1) (hml : s1.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val)
    (hms : MemoSolid toks s1.memo.val)
    (hmt : Means (viewOf s1) tgt tv) (hmi : Means (viewOf s1) iter iv) :
    forBlockM fl src s1 x pos ⟨(tgt, iter), hend⟩ ⦃ r s' =>
      AltPostS st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n forTail3 A hend.val) f
        (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .for_stmt pos.val nodes (.alt i t) hit)
        s1 r s' ⦄ := by
  unfold forBlockM
  step with hB seeds s1 hend he (SeedsFit.later hfit hpe) hg hlt hml hm hms as ⟨r2, s2, h2⟩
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
      | InvalidSyntax o => exact ev_ref_error st _ _ .block _ _ _ (ev_run b6)
      | TooDeep o =>
        exact ev_ref_none st _ _ .block _ _ _ _ (run_none_of_parseRule (parseRule_none_le st _ _ hf b6))
      | TooLarge => exact b6
  | Continue val2 =>
    simp only [unbranch] at hcf2
    subst hcf2
    cases val2 with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨b1, b2, trivial, trivial, ⟨b5, b7⟩, ev_ref_fail st _ _ .block _ _ _ (ev_run b6)⟩
    | some body =>
      simp only []
      obtain ⟨bs, hsb, hmb⟩ := b6
      obtain ⟨c1, c2, c3, c4⟩ := b3
      step with for_else_spec st toks src seeds hr he fl i A tv iv bs pos x f hf hfit hE (hact bs) tgt iter
        body.value body.«end» (by scalar_tac) c2 b4 s2 b1 (by rw [b2.1]; exact hml) b5 b7
        (hmt.grow b2.2) (hmi.grow b2.2) hmb as ⟨r3, s3, h3⟩
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h3
      exact ⟨a1, b2.trans a2, a3, a4, a5, lift_ref st _ _ .block _ _ _ _ _ f (ev_run hsb) a6⟩

end seedbed_python.parser
