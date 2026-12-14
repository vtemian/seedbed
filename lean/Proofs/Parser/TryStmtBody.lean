import Proofs.Parser.TryStmtHandlers
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def tryAfterBodyM (source : Slice U8) (state1 : Parser) (val pos : Usize)
    (body : Hit (alloc.vec.Vec tree.NodeId)) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let (r3, state2) ← compound.parse_finally_block source state1 body.«end» val
  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
  match cf3 with
  | core.ops.control_flow.ControlFlow.Continue val3 =>
    match val3 with
    | none => tryHandlersM source state2 val pos body
    | some finalbody =>
      compound.finish_try state2 pos
        { body := body.value, handlers := (alloc.vec.Vec.new tree.NodeId), star := false }
        { orelse := (alloc.vec.Vec.new tree.NodeId), finalbody := finalbody.value,
          «end» := finalbody.«end» }
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r4 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r4, state2)

theorem try_after_body_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (he : EndsEof toks) (x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (pos : Usize) (hfit0 : SeedsFit .try_stmt seeds pos.val) (bs : List Spec.Node)
    (body : Hit (alloc.vec.Vec tree.NodeId))
    (hk0 : Spec.kindAt (specToks toks) pos.val = some .KwTry)
    (hk1 : Spec.kindAt (specToks toks) (pos.val + 1) = some .Colon)
    (hsb : SpecAns st (specSrc src) (specToks toks) .block (pos.val + 1 + 1)
      (.matched (.nodes bs) body.«end».val))
    (hpe : pos.val < body.«end».val) (hlt : body.«end».val < toks.val.length)
    (hE : ListSpec st toks src .else_block compound.parse_else_block x)
    (hF : ListSpec st toks src .finally_block compound.parse_finally_block x)
    (hH : StmtSpec st toks src .except_block compound.parse_except_block x)
    (hX : StmtSpec st toks src .except_star_block compound.parse_except_star_block x)
    (s : Parser) (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) (hmb : MeansAll (viewOf s) body.value.val bs) :
    tryAfterBodyM src s x pos body ⦃ r s' =>
      AltPostS st toks src seeds pos (tryF1 st src toks pos.val) f
        (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .try_stmt pos.val nodes t hit)
        s r s' ⦄ := by
  unfold tryAfterBodyM
  step with hF seeds s body.«end» he (SeedsFit.later hfit0 hpe) hg hlt hml hm hms as ⟨r3, s2, h3⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h3
  step as ⟨cf3, hcf3⟩
  cases cf3 with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf3
      subst hcf3
      step*
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      refine ⟨b1, b2, trivial, trivial, trivial, ?_⟩
      cases e with
      | InvalidSyntax o =>
        exact agree_first (r := .Err (.InvalidSyntax o))
          (try_head_ev st src toks _ pos.val body.«end».val bs hk0 hk1 hsb
            (ev_ref_error st _ _ .finally_block _ _ _ (ev_run b6))) (by simp)
      | TooDeep o =>
        exact agree_first (r := .Err (.TooDeep o))
          (try_head_none st src toks _ pos.val body.«end».val f bs hk0 hk1 hsb
            (ev_ref_none st _ _ .finally_block _ _ _ _
              (run_none_of_parseRule (parseRule_none_le st _ _ hf b6)))) (by simp)
      | TooLarge => exact agree_first (r := .Err .TooLarge) b6 (by simp)
  | Continue val3 =>
    simp only [unbranch] at hcf3
    subst hcf3
    simp only []
    cases val3 with
    | none =>
      simp only []
      have hfail0 : Eventually (fun n => cx st (specSrc src) (specToks toks) pos.val n tryAlt0) .fail :=
        try_head_ev st src toks _ pos.val body.«end».val bs hk0 hk1 hsb
          (ev_ref_fail st _ _ .finally_block _ _ _ (ev_run b6))
      step with try_handlers_spec st toks src seeds hr he x f hf pos hfit0 bs body hk0 hk1 hsb hpe hlt hE hF
        hH hX s2 b1 (by rw [b2.1]; exact hml) b5 b7 (hmb.grow b2.2) as ⟨r4, s4, a⟩
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a
      exact ⟨a1, b2.trans a2, a3, a4, a5, agree_next (cx_mono st _ _ pos.val _) hfail0 a6⟩
    | some fb =>
      simp only []
      obtain ⟨fs, hsf, hmf⟩ := b6
      obtain ⟨c1, c2, c3, c4⟩ := b3
      step with finish_try_spec toks hr s2 ⟨body.value, alloc.vec.Vec.new tree.NodeId, false⟩
        ⟨alloc.vec.Vec.new tree.NodeId, fb.value, fb.«end»⟩ pos bs [] [] fs b1 c2
        (hmb.grow b2.2) (MeansAll.nil _) (MeansAll.nil _) hmf as ⟨r5, s3, f1, f2, f3, f4⟩
      rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hmean⟩
      · exact ⟨f1, b2.trans f2, trivial, trivial, trivial, agree_first hbig (by simp)⟩
      · refine ⟨f1, b2.trans f2, ⟨by scalar_tac, c2, hid⟩, b4,
          ⟨by rw [f3]; exact b5.grow f2.2, by rw [f3]; exact b7⟩,
          agree_first ⟨.seq [.tok pos.val, .tok (pos.val + 1), .val (.nodes bs), .val (.nodes fs)],
            try_alt0_ev st src toks pos.val body.«end».val fb.«end».val bs fs hk0 hk1 hsb hsf rfl,
            _, try_actions0 st _ _ pos.val (pos.val + 1) bs fs pos.val fb.«end».val, hmean⟩ (by simp)⟩

end seedbed_python.parser
