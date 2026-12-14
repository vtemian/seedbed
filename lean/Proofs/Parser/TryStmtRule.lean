import Proofs.Parser.TryStmtBody
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def tryBlockM (source : Slice U8) (state : Parser) (val1 val pos : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let (r2, state1) ← compound.parse_block source state val1 val
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | core.ops.control_flow.ControlFlow.Continue val2 =>
    match val2 with
    | none =>
      let r3 ← no_match tree.NodeId
      ok (r3, state1)
    | some body => tryAfterBodyM source state1 val pos body
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r3, state1)

def tryBody : RuleFn := fun source state pos val => do
  let b ← parser.«at» state pos token.TokenKind.KwTry
  if b
  then
    let i ← pos + 1#usize
    let r1 ← parser.forced state i token.TokenKind.Colon
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 => tryBlockM source state val1 val pos
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r2, state)
  else
    let r1 ← no_match tree.NodeId
    ok (r1, state)

theorem parse_try_stmt_eq : compound.parse_try_stmt = viaDescend tryBody := by
  funext src s pos x
  unfold compound.parse_try_stmt viaDescend tryBody tryBlockM tryAfterBodyM tryHandlersM tryStarM
    tryTailFinishM
  rfl

theorem try_block_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (he : EndsEof toks) (x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (pos val1 : Usize) (hfit0 : SeedsFit .try_stmt seeds pos.val)
    (hk0 : Spec.kindAt (specToks toks) pos.val = some .KwTry)
    (hk1 : Spec.kindAt (specToks toks) (pos.val + 1) = some .Colon)
    (hv1 : val1.val = pos.val + 1 + 1) (hlt : val1.val < toks.val.length)
    (hB : ListSpec st toks src .block compound.parse_block x)
    (hE : ListSpec st toks src .else_block compound.parse_else_block x)
    (hF : ListSpec st toks src .finally_block compound.parse_finally_block x)
    (hH : StmtSpec st toks src .except_block compound.parse_except_block x)
    (hX : StmtSpec st toks src .except_star_block compound.parse_except_star_block x)
    (s : Parser) (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    tryBlockM src s val1 x pos ⦃ r s' =>
      AltPostS st toks src seeds pos (tryF1 st src toks pos.val) f
        (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .try_stmt pos.val nodes t hit)
        s r s' ⦄ := by
  unfold tryBlockM
  step with hB seeds s val1 he (SeedsFit.later hfit0 (by scalar_tac)) hg hlt hml hm hms as ⟨r2, s1, h2⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h2
  rw [hv1] at b6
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
      | InvalidSyntax o =>
        exact agree_first (r := .Err (.InvalidSyntax o))
          (try_head_block_error st src toks [.ref .finally_block] pos.val hk0 hk1 b6) (by simp)
      | TooDeep o =>
        exact agree_first (r := .Err (.TooDeep o))
          (try_head_block_deep st src toks [.ref .finally_block] pos.val f hk0 hk1
            (run_none_of_parseRule (parseRule_none_le st _ _ hf b6))) (by simp)
      | TooLarge => exact agree_first (r := .Err .TooLarge) b6 (by simp)
  | Continue val2 =>
    simp only [unbranch] at hcf2
    subst hcf2
    simp only []
    cases val2 with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      refine ⟨b1, b2, trivial, trivial, ⟨b5, b7⟩, ?_⟩
      exact agree_next (cx_mono st _ _ pos.val _)
        (try_head_block_fail st src toks [.ref .finally_block] pos.val hk0 hk1 b6)
        (agree_next (cx_mono st _ _ pos.val _)
          (try_head_block_fail st src toks (.plus (.ref .except_block) :: tryTailItems) pos.val hk0 hk1 b6)
          (agree_last (r := .Ok none)
            (try_head_block_fail st src toks (.plus (.ref .except_star_block) :: tryTailItems) pos.val
              hk0 hk1 b6)))
    | some body =>
      simp only []
      obtain ⟨bs, hsb, hmb⟩ := b6
      obtain ⟨c1, c2, c3, c4⟩ := b3
      have hlt2 : body.«end».val < toks.val.length := notEof_lt he b4
      step with try_after_body_spec st toks src seeds hr he x f hf pos hfit0 bs body hk0 hk1 hsb
        (by scalar_tac) hlt2 hE hF hH hX s1 b1 (by rw [b2.1]; exact hml) b5 b7 hmb as ⟨r4, s3, a⟩
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a
      exact ⟨a1, b2.trans a2, a3, a4, a5, a6⟩

theorem try_disp_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (hr : Room toks) (he : EndsEof toks) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit0 : SeedsFit .try_stmt seeds pos.val)
    (hB : ListSpec st toks src .block compound.parse_block x)
    (hE : ListSpec st toks src .else_block compound.parse_else_block x)
    (hF : ListSpec st toks src .finally_block compound.parse_finally_block x)
    (hH : StmtSpec st toks src .except_block compound.parse_except_block x)
    (hX : StmtSpec st toks src .except_star_block compound.parse_except_star_block x) :
    AltSpecS st toks src seeds pos tryBody x (tryF1 st src toks pos.val) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .try_stmt pos.val nodes t hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold tryBody
  step with at_kind_spec s pos .KwTry
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk0 := kindAt_of_at toks s pos.val .KwTry ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i, hi⟩
    have hi' : i.val = pos.val + 1 := hi
    step with forced_spec toks s i .Colon
      (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) hg as ⟨r1, hr1, hr1'⟩
    step as ⟨cf, hcf⟩
    cases cf with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e =>
        simp only [unbranch] at hcf
        subst hcf
        obtain ⟨off, rfl, hne⟩ := hr1' _ rfl
        step*
        obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
        refine ⟨hg, Grow.refl _, trivial, trivial, trivial, ?_⟩
        rw [hi'] at hne
        exact agree_first (r := .Err (.InvalidSyntax off))
          (try_head_forced_miss st src toks [.ref .finally_block] pos.val hk0 hne) (by simp)
    | Continue val1 =>
      simp only [unbranch] at hcf
      subst hcf
      obtain ⟨he1, hk1⟩ := hr1 _ rfl
      have hk1' : Spec.kindAt (specToks toks) (pos.val + 1) = some .Colon := by rw [← hi']; exact hk1
      have hlt2 : val1.val < toks.val.length := by
        obtain ⟨hl1, hkc⟩ := tok_of_kindAt toks s i.val .Colon ht hk1
        have := next_lt_at he ht hl1 hkc (by simp)
        scalar_tac
      exact try_block_spec st toks src seeds hr he x f hf pos val1 hfit0 hk0 hk1' (by scalar_tac) hlt2
        hB hE hF hH hX s hg hml hm hms
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val .KwTry ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    refine ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, ?_⟩
    exact agree_next (cx_mono st _ _ pos.val _)
      (try_head_tok_miss st src toks [.ref .finally_block] pos.val hk')
      (agree_next (cx_mono st _ _ pos.val _)
        (try_head_tok_miss st src toks (.plus (.ref .except_block) :: tryTailItems) pos.val hk')
        (agree_last (r := .Ok none)
          (try_head_tok_miss st src toks (.plus (.ref .except_star_block) :: tryTailItems) pos.val hk')))

theorem try_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (x : Usize)
    (hr : Room toks)
    (hB : ListSpec st toks src .block compound.parse_block x)
    (hE : ListSpec st toks src .else_block compound.parse_else_block x)
    (hF : ListSpec st toks src .finally_block compound.parse_finally_block x)
    (hH : StmtSpec st toks src .except_block compound.parse_except_block x)
    (hX : StmtSpec st toks src .except_star_block compound.parse_except_star_block x) :
    RawSpecS st toks src .try_stmt tryBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altS st toks src seeds .try_stmt _ x pos s _ (fun n => ?_) hg hml hm hms
    (try_disp_alt st toks src seeds hr he pos x _ (by scalar_tac) hfit hB hE hF hH hX)
  rw [chain_run st _ _ .try_stmt pos.val [tryAlt0, tryAltN .except_block] (tryAltN .except_star_block)
    (try_not_leftRec st) (try_body st) n]
  rfl

theorem parse_try_stmt_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hB : ∀ c, c.val + 1 = b.val → ListSpec st toks src .block compound.parse_block c)
    (hE : ∀ c, c.val + 1 = b.val → ListSpec st toks src .else_block compound.parse_else_block c)
    (hF : ∀ c, c.val + 1 = b.val → ListSpec st toks src .finally_block compound.parse_finally_block c)
    (hH : ∀ c, c.val + 1 = b.val → StmtSpec st toks src .except_block compound.parse_except_block c)
    (hX : ∀ c, c.val + 1 = b.val →
      StmtSpec st toks src .except_star_block compound.parse_except_star_block c) :
    StmtSpec st toks src .try_stmt compound.parse_try_stmt b := by
  rw [parse_try_stmt_eq]
  exact desc_stmt_step st toks src .try_stmt tryBody b
    (fun c hc => try_raw_step st toks src c hr (hB c hc) (hE c hc) (hF c hc) (hH c hc) (hX c hc))

end seedbed_python.parser
