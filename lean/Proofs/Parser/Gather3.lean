import Proofs.Parser.Gather2
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def GPost (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (k : token.TokenKind) (N : Spec.Rule) (f : Nat) (first : Hit tree.NodeId) (t0 : Spec.PTree Spec.Value)
    (s' : Parser) : core.result.Result Sequence error.ParseError → Prop
  | .Ok q' => SeqOk toks q' ∧ first.«end».val ≤ q'.«end».val ∧ SolidEnd toks q'.«end».val ∧
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val ∧
      ∃ ids acc', q'.items.val = first.value :: ids ∧ (ids ≠ [] → first.«end».val < q'.«end».val) ∧
        Collects (viewOf s') ids acc' ∧
        IterAns (GStep st src toks k N) toks.val.length [t0] first.«end».val
          (.ok (.list (t0 :: acc'.map gUnwrap)) q'.«end».val)
  | .Err (.InvalidSyntax _) => IterAns (GStep st src toks k N) toks.val.length [t0] first.«end».val .error
  | .Err (.TooDeep _) => IterNone (GStep st src toks k N) f [t0] first.«end».val
  | .Err .TooLarge => (viewOf s').Big

theorem gather_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (which : Separated) (g : RuleFn) (k : token.TokenKind)
    (N : Spec.Rule) (y : Usize) (f : Nat) (pos0 : Usize)
    (hg : ∀ src s pos x, parser.separated_item src s pos x which = g src s pos x)
    (hI : ∀ e : Usize, pos0.val ≤ e.val →
      AltSpec st toks src seeds e g y (fun n => cx st (specSrc src) (specToks toks) e.val n (preAlt k N))
        f (SepQ e.val))
    (s : Parser) (first : Hit tree.NodeId) (t0 : Spec.PTree Spec.Value) (items0 : alloc.vec.Vec tree.NodeId)
    (hi0 : items0.val = [first.value]) (hpe : pos0.val ≤ first.«end».val)
    (hq : first.«end».val ≤ toks.val.length) (hse : SolidEnd toks first.«end».val) (hgd : Good toks s)
    (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    repeat_separated src s y which ⟨items0, first.«end»⟩ ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ GPost st toks src seeds k N f first t0 s' r ⦄ := by
  refine WP.spec_mono (repeat_separated_step st toks src seeds hr which g k N y f pos0 hg hI s
    ⟨items0, first.«end»⟩ [] hpe (by unfold SeqOk; simp only [hi0]; exact ⟨hq, by simp⟩) hse hgd hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨a1, a2, a3⟩
  refine ⟨a1, a2, ?_⟩
  match r, a3 with
  | .Ok q', ⟨c1, c2, c3, c4, c5, ids, acc', c6, c9, c7, c8⟩ =>
    simp only [] at c1 c2 c3 c6 c8 c9
    refine ⟨c1, c2, c3, c4, c5, ids, acc', ?_, c9, c7, ?_⟩
    · rw [c6, hi0]; rfl
    · simp only [List.nil_append] at c8
      exact giterAns_of_iterAns st src toks k N _ _ t0 acc' _ c8
  | .Err (.InvalidSyntax _), c => exact giterAns_of_error st src toks k N _ _ t0 c
  | .Err (.TooDeep _), c => exact giterNone_of_none st src toks k N _ _ t0 c
  | .Err .TooLarge, c => exact c

end seedbed_python.parser
