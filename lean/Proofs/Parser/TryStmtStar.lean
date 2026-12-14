import Proofs.Parser.TryStmtAlts
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def tryF3 (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (p : Nat) :
    Nat → Option (Spec.Res Spec.Value) :=
  fun n => (cx st (specSrc src) (specToks toks) p n (tryAltN .except_star_block)).bind
    (chooseNext 2 (some .fail))

def tryF2 (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (p : Nat) :
    Nat → Option (Spec.Res Spec.Value) :=
  fun n => (cx st (specSrc src) (specToks toks) p n (tryAltN .except_block)).bind
    (chooseNext 1 (tryF3 st src toks p n))

def tryF1 (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (p : Nat) :
    Nat → Option (Spec.Res Spec.Value) :=
  fun n => (cx st (specSrc src) (specToks toks) p n tryAlt0).bind (chooseNext 0 (tryF2 st src toks p n))

def tryStarM (source : Slice U8) (state3 : Parser) (val pos : Usize)
    (body : Hit (alloc.vec.Vec tree.NodeId)) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let (r5, state4) ←
    compound.repeat_except_star_block source state3 val
      { items := (alloc.vec.Vec.new tree.NodeId), «end» := body.«end» }
  let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
  match cf5 with
  | core.ops.control_flow.ControlFlow.Continue val5 =>
    if val5.«end» = body.«end»
    then
      let r6 ← no_match tree.NodeId
      ok (r6, state4)
    else tryTailFinishM true source state4 val pos body.value val5.items val5.«end»
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r6 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r6, state4)

theorem try_star_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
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
    (hX : StmtSpec st toks src .except_star_block compound.parse_except_star_block x)
    (s : Parser) (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) (hmb : MeansAll (viewOf s) body.value.val bs) :
    tryStarM src s x pos body ⦃ r s' =>
      AltPostS st toks src seeds pos (tryF3 st src toks pos.val) f
        (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .try_stmt pos.val nodes t hit)
        s r s' ⦄ := by
  unfold tryStarM compound.repeat_except_star_block
  step with repeat_except_star_block_loop_step st toks src seeds hr he x f body.«end» hf
    (fun e he' => SeedsFit.later hfit0 (by scalar_tac)) hX (toks.val.length - body.«end».val + 1) s
    ⟨alloc.vec.Vec.new tree.NodeId, body.«end»⟩ [] (by simp only []; scalar_tac) (Nat.le_refl _) hlt
    (by unfold SeqL; simp [alloc.vec.Vec.new]; scalar_tac) hg hml hm hms as ⟨r5, s4, g1, g2, g3⟩
  step as ⟨cf5, hcf5⟩
  cases cf5 with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf5
      subst hcf5
      step*
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      cases e with
      | InvalidSyntax o =>
        exact agree_last (r := .Err (.InvalidSyntax o)) (try_altN_err st src toks true pos.val _ bs hk0 hk1 hsb g3)
      | TooDeep o =>
        exact agree_last (r := .Err (.TooDeep o)) (try_altN_deep st src toks true pos.val _ f bs hk0 hk1 hsb g3)
      | TooLarge => exact g3
  | Continue q =>
    simp only [unbranch] at hcf5
    subst hcf5
    obtain ⟨c1, c2, c3, c4, c5, ids, acc', c6, c7, c8, c9, c10⟩ := g3
    simp only [] at c1 c2 c3 c6 c8 c9 c10
    have hnew : (alloc.vec.Vec.new tree.NodeId).val = [] := rfl
    rw [hnew, List.nil_append] at c6
    simp only [List.nil_append] at c10
    by_cases hend : q.«end» = body.«end»
    · simp only [hend, ↓reduceIte]
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      have hacc : acc' = [] := by
        by_contra hne
        have := c9 hne
        rw [hend] at this
        exact absurd this (Nat.lt_irrefl _)
      subst hacc
      refine ⟨g1, g2, trivial, trivial, ⟨c4, c5⟩, ?_⟩
      rw [hend] at c10
      exact agree_last (r := .Ok none) (try_altN_empty st src toks true pos.val _ bs hk0 hk1 hsb
        (by simpa [tryRule] using c10))
    · simp only [hend, ↓reduceIte]
      obtain ⟨a', rest, hacc⟩ : ∃ a' rest, acc' = a' :: rest := by
        cases acc' with
        | nil => exact absurd (UScalar.eq_of_val_eq (c8 rfl)) hend
        | cons a rest => exact ⟨a, rest, rfl⟩
      subst hacc
      have hmeans := c7.meansAll
      rw [← c6] at hmeans
      have hne : NotEof toks q.«end».val := by
        rcases c3 with h | h
        · exact absurd (UScalar.eq_of_val_eq h) hend
        · exact h
      have hltq := notEof_lt he hne
      have hq : body.«end».val < q.«end».val := c9 (by simp)
      have hI : IterAns (StepN st src toks (tryRule true)) toks.val.length [] body.«end».val
          (.ok (.list (a' :: rest)) q.«end».val) := by simpa [tryRule] using c10
      step with try_tail_finish_spec st toks src seeds hr he true x f hf pos q.«end» (by scalar_tac) hfit0
        hltq hne hE hF pos.val (pos.val + 1) bs body.value q.items (a' :: rest) s4 g1
        (by rw [g2.1]; exact hml) c4 c5 (hmb.grow g2.2) hmeans as ⟨r6, s5, a, hne6⟩
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a
      refine ⟨a1, g2.trans a2, a3, a4, a5, ?_⟩
      exact agree_last (agree_embed
        (fun xx hx => try_altN_ok st src toks true pos.val body.«end».val q.«end».val bs a' rest hk0 hk1 hsb hI hx)
        (fun ff hn => try_altN_none_after st src toks true pos.val body.«end».val q.«end».val ff bs a' rest
          hk0 hk1 hsb hI hn) a6)

end seedbed_python.parser
