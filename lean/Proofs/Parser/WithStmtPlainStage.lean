import Proofs.Parser.WithStmtStage
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def WcHit (toks : alloc.vec.Vec token.Token) (q : Usize) :
    core.result.Result (Option (Hit compound.WithClauses)) error.ParseError → Prop
  | .Ok (some hit) => q.val < hit.«end».val ∧ NotEof toks hit.«end».val
  | .Ok none => True
  | .Err _ => True

def FbF (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (fl : compound.Flavor) (c q : Nat) :
    Nat → Option (Spec.Res Spec.Value) :=
  fun n => SQ st src toks n (plHead plTailL) (forPre fl c) q

def FaF (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (fl : compound.Flavor) (c q : Nat) :
    Nat → Option (Spec.Res Spec.Value) :=
  fun n => SQ st src toks n (parHead (parTailL fl)) (forPre fl c) q

def plainStageM (tried : Option Usize) (source : Slice U8) (state1 : Parser) (pos budget : Usize) :
    Result (core.result.Result (Option (Hit compound.WithClauses)) error.ParseError × Parser) := do
  let (r1, state2) ← compound.with_plain_head source state1 pos budget
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none =>
      let r2 ← parser.no_match compound.WithClauses
      ok (r2, state2)
    | some head =>
      let b ← compound.block_was_tried tried head.«end»
      if b
      then
        let r2 ← parser.no_match compound.WithClauses
        ok (r2, state2)
      else
        let (r2, state3) ← compound.parse_block source state2 head.«end» budget
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          match val2 with
          | none =>
            let r3 ← parser.no_match compound.WithClauses
            ok (r3, state3)
          | some body =>
            let r3 ←
              parser.matched ({ items := head.value, body := body.value } : compound.WithClauses) body.«end»
            ok (r3, state3)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (Option (Hit compound.WithClauses)) (core.convert.FromSame error.ParseError) residual
          ok (r3, state3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit compound.WithClauses)) (core.convert.FromSame error.ParseError) residual
    ok (r2, state2)

theorem block_was_tried_spec (tried : Option Usize) (e : Usize) :
    compound.block_was_tried tried e ⦃ b => b = true → ∃ t, tried = some t ∧ t = e ⦄ := by
  unfold compound.block_was_tried
  cases tried with
  | none => simp
  | some t => simp

theorem plain_stage_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (hr : Room toks) (he : EndsEof toks) (y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (fl : compound.Flavor)
    (c : Nat) (q : Usize) (hcq : c < q.val) (hfit : SeedsFit .with_stmt seeds c)
    (hp : q.val < toks.val.length)
    (hW : RuleSpec st toks src .with_item compound.parse_with_item y)
    (hB : ListSpec st toks src .block compound.parse_block y)
    (tried : Option Usize)
    (htried : ∀ t, tried = some t → SpecAns st (specSrc src) (specToks toks) .block t.val .noMatch)
    (s1 : Parser) (hg : Good toks s1) (hml : s1.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val)
    (hms : MemoSolid toks s1.memo.val) :
    plainStageM tried src s1 q y ⦃ r s' => Good toks s' ∧ Grow s1 s' ∧ WcHit toks q r ∧
      IfOk r (MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
        MemoSolid toks s'.memo.val) ∧
      AgreeG (FbF st (specSrc src) (specToks toks) fl c q.val) f
        (QW st (specSrc src) (specToks toks) fl (viewOf s') (parIdx fl + 1)) (viewOf s').Big r ⦄ := by
  unfold plainStageM
  step with plain_head_spec st toks src seeds hr he y f hf q (SeedsFit.later hfit hcq) hp hW s1 hg hml hm hms
    as ⟨r1, s2, g1, g2, g3, g4, g5⟩
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      subst_vars
      refine ⟨g1, g2, trivial, trivial, ?_⟩
      cases e with
      | InvalidSyntax o => exact g5 _ _
      | TooDeep o => exact g5 _ _
      | TooLarge => exact g5
  | Continue val1 =>
    simp only [unbranch] at hcf
    subst hcf
    cases val1 with
    | none =>
      simp only []
      step*
      subst_vars
      exact ⟨g1, g2, trivial, ⟨g4.1, g4.2⟩, g5 _ _⟩
    | some head =>
      simp only []
      obtain ⟨gh1, gh2⟩ := g3
      obtain ⟨a3, L, hmL, hI, hIn⟩ := g5
      step with block_was_tried_spec tried head.«end» as ⟨b, hb⟩
      split
      · rename_i hbt
        have h' := hb hbt
        have hns : SpecAns st (specSrc src) (specToks toks) .block head.«end».val .noMatch := by
          exact htried _ h'
        step*
        subst_vars
        exact ⟨g1, g2, trivial, ⟨g4.1, g4.2⟩,
          hI plTailL (forPre fl c) _ (tail_fail st _ _ plTailL plTailA
            (fun n acc e => sq_tailN st _ _ n acc e) _ _ hns)⟩
      · rename_i hbt
        have hlt := notEof_lt he gh2
        step with hB seeds s2 head.«end» he (SeedsFit.later hfit (by scalar_tac)) g1 hlt
          (by rw [g2.1]; exact hml) g4.1 g4.2 as ⟨r2, s3, h2⟩
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h2
        have hS := stage_block st (specSrc src) (specToks toks) plHead plTailL plTailA
          (fun n acc e => sq_tailN st _ _ n acc e) (forPre fl c) [.list L, .tok a3] q.val head.«end».val f
          (y.val / 2) hf (fun rest acc x h => hI rest acc x h) (fun rest acc h => hIn rest acc h) (viewOf s3) r2 b6
        step as ⟨cf2, hcf2⟩
        cases cf2 with
        | Break residual =>
          cases residual with
          | Ok y => exact nomatch y
          | Err e =>
            simp only [unbranch] at hcf2
            subst hcf2
            step*
            subst_vars
            refine ⟨b1, g2.trans b2, trivial, trivial, ?_⟩
            exact agreeG_of_stage st (specSrc src) (specToks toks) head _ hS
              (fun bs body hmb => ⟨Spec.nodesOf L, bs, hmL.grow b2.2, hmb,
                fun p e => with_pl_action st _ _ fl c a3 L bs p e⟩) (by simp)
        | Continue val2 =>
          simp only [unbranch] at hcf2
          subst hcf2
          cases val2 with
          | none =>
            simp only []
            step*
            subst_vars
            exact ⟨b1, g2.trans b2, trivial, ⟨b5, b7⟩, hS.1⟩
          | some body =>
            simp only []
            step*
            subst_vars
            refine ⟨b1, g2.trans b2, ⟨?_, b4⟩, ⟨b5, b7⟩, ?_⟩
            · have := b3.1
              scalar_tac
            · exact agreeG_of_stage st (specSrc src) (specToks toks) head _ hS
                (fun bs body hmb => ⟨Spec.nodesOf L, bs, hmL.grow b2.2, hmb,
                  fun p e => with_pl_action st _ _ fl c a3 L bs p e⟩) (by simp)

end seedbed_python.parser
