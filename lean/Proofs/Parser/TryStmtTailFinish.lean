import Proofs.Parser.TryStmtTail
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def tryTailFinishM (star : Bool) (source : Slice U8) (state3 : Parser) (val pos : Usize)
    (bodyv items : alloc.vec.Vec tree.NodeId) (hend : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let (r5, state4) ← compound.try_tail source state3 val hend
  let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
  match cf5 with
  | core.ops.control_flow.ControlFlow.Continue val5 =>
    compound.finish_try state4 pos { body := bodyv, handlers := items, star := star } val5
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r6 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r6, state4)

theorem try_tail_finish_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (he : EndsEof toks) (star : Bool) (x : Usize) (f : Nat)
    (hf : f ≤ x.val / 2) (pos hend : Usize) (hpe : pos.val < hend.val)
    (hfit0 : SeedsFit .try_stmt seeds pos.val) (hlt : hend.val < toks.val.length)
    (hneof : NotEof toks hend.val)
    (hE : ListSpec st toks src .else_block compound.parse_else_block x)
    (hF : ListSpec st toks src .finally_block compound.parse_finally_block x)
    (a b : Nat) (bs : List Spec.Node) (bodyv items : alloc.vec.Vec tree.NodeId)
    (hsl : List (Spec.PTree Spec.Value))
    (s : Parser) (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val)
    (hmb : MeansAll (viewOf s) bodyv.val bs) (hmh : MeansAll (viewOf s) items.val (Spec.nodesOf hsl)) :
    tryTailFinishM star src s x pos bodyv items hend ⦃ r s' =>
      AltPostS st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n tryTailItems
          [.tok a, .tok b, .val (.nodes bs), .list hsl] hend.val) f
        (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .try_stmt pos.val nodes
          (.alt (tryIdx star) t) hit) s r s' ∧ r ≠ core.result.Result.Ok none ⦄ := by
  unfold tryTailFinishM
  step with try_tail_spec st toks src seeds he x f hf hend pos.val hpe hfit0 hlt hE hF
    [.tok a, .tok b, .val (.nodes bs), .list hsl] s hg hml hm hms as ⟨r5, s4, g1, g2, g3⟩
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
      refine ⟨⟨g1, g2, trivial, trivial, trivial, ?_⟩, by simp⟩
      cases e with
      | InvalidSyntax o => exact g3
      | TooDeep o => exact g3
      | TooLarge => exact g3
  | Continue t =>
    simp only [unbranch] at hcf5
    subst hcf5
    obtain ⟨c1, c2, c3, c4, c5, oo, fo, c6, c7, c8⟩ := g3
    step with finish_try_spec toks hr s4 ⟨bodyv, items, star⟩ t pos bs (Spec.nodesOf hsl) (oo.getD [])
      (fo.getD []) g1 c2 (hmb.grow g2.2) (hmh.grow g2.2) c7 c8 as ⟨r6, s5, f1, f2, f3, f4⟩
    rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hmean⟩
    · exact ⟨⟨f1, g2.trans f2, trivial, trivial, trivial, hbig⟩, by simp⟩
    · refine ⟨⟨f1, g2.trans f2, ⟨by scalar_tac, c2, hid⟩, ?_,
        ⟨by rw [f3]; exact c4.grow f2.2, by rw [f3]; exact c5⟩,
        .seq ([.tok a, .tok b, .val (.nodes bs), .list hsl] ++ [optT oo, optT fo]), c6, _, ?_, hmean⟩, by simp⟩
      · show NotEof toks t.«end».val
        rcases c3 with h | h
        · rw [h]; exact hneof
        · exact h
      · have := try_actionsN st (specSrc src) (specToks toks) star a b bs hsl oo fo pos.val t.«end».val
        simpa using this

end seedbed_python.parser
