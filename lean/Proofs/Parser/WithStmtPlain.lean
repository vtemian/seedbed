import Proofs.Parser.WithStmtHeads
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem plain_head_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (hr : Room toks) (he : EndsEof toks) (y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (q : Usize)
    (hfit : SeedsFit .with_item seeds q.val) (hp : q.val < toks.val.length)
    (hW : RuleSpec st toks src .with_item compound.parse_with_item y)
    (s : Parser) (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    compound.with_plain_head src s q y ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HeadHit toks q r ∧
      IfOk r (MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
        MemoSolid toks s'.memo.val) ∧
      PlAgree st (specSrc src) (specToks toks) q.val f (viewOf s') r ⦄ := by
  unfold compound.with_plain_head
  step with with_items_spec st toks src seeds hr he y f hf q hfit hp hW s hg hml hm hms
    as ⟨r1, s1, g1, g2, g3, g4, g5⟩
  have ht := g1.1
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
      | InvalidSyntax o => exact fun rest acc => g5 _ _
      | TooDeep o => exact fun rest acc => g5 _ _
      | TooLarge => exact g5
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      subst_vars
      exact ⟨g1, g2, trivial, ⟨g4.1, g4.2⟩, fun rest acc => g5 _ _⟩
    | some items =>
      simp only []
      obtain ⟨gh1, gh2, gh3⟩ := g3
      obtain ⟨L, hmL, hI, hIn⟩ := g5
      step with at_kind_spec s1 items.«end» .Colon (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
        as ⟨b, hb⟩
      split
      · rename_i hbt
        obtain ⟨hlt, hkk⟩ := hb.mp hbt
        have hkC := kindAt_of_at toks s1 items.«end».val .Colon ht hlt hkk
        have hn := next_lt_at he ht hlt hkk (by simp)
        step as ⟨i, hi⟩
        have hi' : i.val = items.«end».val + 1 := hi
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (some _)›
        obtain ⟨hP, hPn⟩ := pl_full st src toks f q.val items.«end».val L hI hIn hkC
        refine ⟨g1, g2, ⟨by scalar_tac, ?_⟩, ⟨g4.1, g4.2⟩, items.«end».val, L, hmL, ?_, ?_⟩
        · have e1 : i.val - 1 = items.«end».val := by scalar_tac
          refine ⟨by scalar_tac, ?_⟩
          rw [e1]
          subst ht
          exact ⟨hlt, by simp [hkk]⟩
        · simpa only [hi'] using hP
        · simpa only [hi'] using hPn
      · rename_i hbt
        have hnC := kindAt_of_not_at toks s1 items.«end».val .Colon ht (fun h => hbt (hb.mpr h))
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
        exact ⟨g1, g2, trivial, ⟨g4.1, g4.2⟩, fun rest acc => pl_fail st src toks q.val items.«end».val L hI hnC rest acc⟩

end seedbed_python.parser
