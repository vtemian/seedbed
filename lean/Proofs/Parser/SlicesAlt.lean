import Proofs.Parser.ElemAdv
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def GPostS (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (f : Nat) (first : Hit tree.NodeId) (t0 : Spec.PTree Spec.Value)
    (s' : Parser) : core.result.Result Sequence error.ParseError → Prop
  | .Ok q' => SeqOk toks q' ∧ first.«end».val ≤ q'.«end».val ∧ SolidEnd toks q'.«end».val ∧
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val ∧
      ∃ ids acc', q'.items.val = first.value :: ids ∧ (ids ≠ [] → first.«end».val < q'.«end».val) ∧
        CollectsS (viewOf s') ids acc' ∧
        IterAns (GS st src toks) toks.val.length [t0] first.«end».val
          (.ok (.list (t0 :: acc')) q'.«end».val)
  | .Err (.InvalidSyntax _) => IterAns (GS st src toks) toks.val.length [t0] first.«end».val .error
  | .Err (.TooDeep _) => IterNone (GS st src toks) f [t0] first.«end».val
  | .Err .TooLarge => (viewOf s').Big

theorem slices_gather_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (pos0 : Usize)
    (he : EndsEof toks) (hfS : SeedsFit .slice seeds pos0.val)
    (hfT : SeedsFit .starred_expression seeds pos0.val)
    (hS : RuleSpec st toks src .slice display.parse_slice y)
    (hT : RuleSpec st toks src .starred_expression argument.parse_starred_expression y)
    (s : Parser) (first : Hit tree.NodeId) (t0 : Spec.PTree Spec.Value) (items0 : alloc.vec.Vec tree.NodeId)
    (hi0 : items0.val = [first.value]) (hpe : pos0.val ≤ first.«end».val)
    (hq : first.«end».val ≤ toks.val.length) (hse : SolidEnd toks first.«end».val) (hgd : Good toks s)
    (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    repeat_separated src s y .CommaSliceOrStarred ⟨items0, first.«end»⟩ ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ GPostS st toks src seeds f first t0 s' r ⦄ := by
  unfold repeat_separated
  refine WP.spec_mono (repeat_loop_stepS st toks src seeds hr .CommaSliceOrStarred
    (tokThen .Comma expression.slice_or_starred) y f pos0
    (fun src s pos x => by unfold parser.separated_item tokThen; simp [parser.separator])
    (fun e he' => gs_alt st toks src seeds e y f hf he
      (SeedsFit.later hfS (by scalar_tac)) (SeedsFit.later hfT (by scalar_tac)) hS hT)
    (toks.val.length - first.«end».val + 1)
    s ⟨items0, first.«end»⟩ [t0] (by simp only []; scalar_tac) hpe
    (by unfold SeqOk; simp only [hi0]; exact ⟨hq, by simp⟩) hse hgd hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨a1, a2, a3⟩
  refine ⟨a1, a2, ?_⟩
  match r, a3 with
  | .Ok q', ⟨c1, c2, c3, c4, c5, ids, acc', c6, c9, c7, c8⟩ =>
    simp only [] at c1 c2 c3 c6 c8 c9
    refine ⟨c1, c2, c3, c4, c5, ids, acc', ?_, c9, c7, ?_⟩
    · rw [c6, hi0]; rfl
    · simpa using c8
  | .Err (.InvalidSyntax _), c => exact c
  | .Err (.TooDeep _), c => exact c
  | .Err .TooLarge, c => exact c

end seedbed_python.parser
