import Proofs.Parser.TryStmtStar
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def tryHandlersM (source : Slice U8) (state2 : Parser) (val pos : Usize)
    (body : Hit (alloc.vec.Vec tree.NodeId)) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let (r4, state3) ←
    compound.repeat_except_block source state2 val
      { items := (alloc.vec.Vec.new tree.NodeId), «end» := body.«end» }
  let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
  match cf4 with
  | core.ops.control_flow.ControlFlow.Continue val4 =>
    if val4.«end» > body.«end»
    then tryTailFinishM false source state3 val pos body.value val4.items val4.«end»
    else tryStarM source state3 val pos body
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r5 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r5, state3)

theorem try_handlers_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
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
    tryHandlersM src s x pos body ⦃ r s' =>
      AltPostS st toks src seeds pos (tryF2 st src toks pos.val) f
        (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .try_stmt pos.val nodes t hit)
        s r s' ⦄ := by
  unfold tryHandlersM compound.repeat_except_block
  step with repeat_except_block_loop_step st toks src seeds hr he x f body.«end» hf
    (fun e he' => SeedsFit.later hfit0 (by scalar_tac)) hH (toks.val.length - body.«end».val + 1) s
    ⟨alloc.vec.Vec.new tree.NodeId, body.«end»⟩ [] (by simp only []; scalar_tac) (Nat.le_refl _) hlt
    (by unfold SeqL; simp [alloc.vec.Vec.new]; scalar_tac) hg hml hm hms as ⟨r4, s3, g1, g2, g3⟩
  step as ⟨cf4, hcf4⟩
  cases cf4 with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf4
      subst hcf4
      step*
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      cases e with
      | InvalidSyntax o =>
        exact agree_first (r := .Err (.InvalidSyntax o))
          (try_altN_err st src toks false pos.val _ bs hk0 hk1 hsb g3) (by simp)
      | TooDeep o =>
        exact agree_first (r := .Err (.TooDeep o))
          (try_altN_deep st src toks false pos.val _ f bs hk0 hk1 hsb g3) (by simp)
      | TooLarge => exact agree_first (r := .Err .TooLarge) g3 (by simp)
  | Continue q =>
    simp only [unbranch] at hcf4
    subst hcf4
    simp only []
    obtain ⟨c1, c2, c3, c4, c5, ids, acc', c6, c7, c8, c9, c10⟩ := g3
    simp only [] at c1 c2 c3 c6 c8 c9 c10
    have hnew : (alloc.vec.Vec.new tree.NodeId).val = [] := rfl
    rw [hnew, List.nil_append] at c6
    simp only [List.nil_append] at c10
    split
    · rename_i hgt
      obtain ⟨a', rest, hacc⟩ : ∃ a' rest, acc' = a' :: rest := by
        cases acc' with
        | nil => exact absurd (c8 rfl) (by scalar_tac)
        | cons a rest => exact ⟨a, rest, rfl⟩
      subst hacc
      have hmeans := c7.meansAll
      rw [← c6] at hmeans
      have hne : NotEof toks q.«end».val := by
        rcases c3 with h | h
        · exact absurd h (by scalar_tac)
        · exact h
      have hltq := notEof_lt he hne
      have hI : IterAns (StepN st src toks (tryRule false)) toks.val.length [] body.«end».val
          (.ok (.list (a' :: rest)) q.«end».val) := by simpa [tryRule] using c10
      step with try_tail_finish_spec st toks src seeds hr he false x f hf pos q.«end» (by scalar_tac) hfit0
        hltq hne hE hF pos.val (pos.val + 1) bs body.value q.items (a' :: rest) s3 g1
        (by rw [g2.1]; exact hml) c4 c5 (hmb.grow g2.2) hmeans as ⟨r6, s5, a, hne6⟩
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a
      refine ⟨a1, g2.trans a2, a3, a4, a5, ?_⟩
      exact agree_first (agree_embed
        (fun xx hx => try_altN_ok st src toks false pos.val body.«end».val q.«end».val bs a' rest hk0 hk1 hsb hI hx)
        (fun ff hn => try_altN_none_after st src toks false pos.val body.«end».val q.«end».val ff bs a' rest
          hk0 hk1 hsb hI hn) a6) hne6
    · rename_i hle
      have hacc : acc' = [] := by
        by_contra hne
        have := c9 hne
        scalar_tac
      subst hacc
      have hend : q.«end».val = body.«end».val := c8 rfl
      rw [hend] at c10
      have hfail1 : Eventually (fun n => cx st (specSrc src) (specToks toks) pos.val n
          (tryAltN (tryRule false))) .fail :=
        try_altN_empty st src toks false pos.val _ bs hk0 hk1 hsb (by simpa [tryRule] using c10)
      step with try_star_spec st toks src seeds hr he x f hf pos hfit0 bs body hk0 hk1 hsb hpe hlt hE hF hX
        s3 g1 (by rw [g2.1]; exact hml) c4 c5 (hmb.grow g2.2) as ⟨r6, s5, a⟩
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a
      exact ⟨a1, g2.trans a2, a3, a4, a5, agree_next (cx_mono st _ _ pos.val _) hfail1 a6⟩

end seedbed_python.parser
