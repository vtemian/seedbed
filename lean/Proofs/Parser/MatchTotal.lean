import Proofs.Parser.BranchTotal
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

@[step]
theorem repeat_case_block_loop_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (q : Sequence) (hg : Good toks s) (hD2 : AllD2 toks b)
    (hr : Room toks) (hq : SeqOk toks q) :
    pattern.repeat_case_block_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧
        q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold pattern.repeat_case_block_loop
  auto_total
termination_by Usize.max - q.«end».val
decreasing_by scalar_decr_tac

@[step]
theorem repeat_case_block_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (q : Sequence) (hg : Good toks s) (hD2 : AllD2 toks b)
    (hr : Room toks) (hq : SeqOk toks q) :
    pattern.repeat_case_block src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧
        q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold pattern.repeat_case_block
  auto_total

theorem parse_match_stmt_d2 (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD2 toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    pattern.parse_match_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold pattern.parse_match_stmt
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD2 : AllD2 toks v := ih v (by have := hr0 v rfl; scalar_tac)
    have hD : AllD toks v := allD toks hr v.val v rfl
    auto_total
  | Err e => auto_total

theorem parse_case_block_d2 (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD2 toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    pattern.parse_case_block src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold pattern.parse_case_block
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD2 : AllD2 toks v := ih v (by have := hr0 v rfl; scalar_tac)
    have hD : AllD toks v := allD toks hr v.val v rfl
    auto_total
  | Err e => auto_total

end seedbed_python.parser
