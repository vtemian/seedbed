import Proofs.Parser.AssignmentScan
import Proofs.Parser.TargetTotal
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

@[step]
theorem parse_augassign_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    statement.parse_augassign src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold statement.parse_augassign
  auto_total

@[step]
theorem annotation_value_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    statement.annotation_value src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ v, r = .Ok v → pos.val ≤ v.2.val ∧ v.2.val ≤ toks.val.length ⦄ := by
  unfold statement.annotation_value
  auto_total

@[step]
theorem annotated_name_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    statement.annotated_name src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.annotated_name
  step*
  all_goals first
    | close_post
    | close_side
    | (rcases val1 with ⟨v, e⟩; auto_total)

@[step]
theorem parenthesized_single_target_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (_hp : pos.val ≤ toks.val.length) :
    statement.parenthesized_single_target src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.parenthesized_single_target
  auto_total

@[step]
theorem annotated_target_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    statement.annotated_target src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.annotated_target
  step*
  all_goals first
    | close_post
    | close_side
    | (rcases val3 with ⟨v, e⟩; auto_total)
    | (rcases val2 with ⟨v, e⟩; auto_total)

@[step]
theorem repeat_assigned_target_loop_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (q : Sequence) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks)
    (hq : SeqOk toks q) :
    statement.repeat_assigned_target_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧
        q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold statement.repeat_assigned_target_loop
  auto_total
termination_by Usize.max - q.«end».val
decreasing_by first | scalar_decr_tac | (simp_all [HitOk, unbranch]; scalar_decr_tac)

@[step]
theorem repeat_assigned_target_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (q : Sequence) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks)
    (hq : SeqOk toks q) :
    statement.repeat_assigned_target src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧
        q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold statement.repeat_assigned_target
  exact repeat_assigned_target_loop_total toks b src s q hg hD hr hq

@[step]
theorem chained_assignment_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    statement.chained_assignment src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.chained_assignment
  step with repeat_assigned_target_total toks b src s ⟨alloc.vec.Vec.new tree.NodeId, pos⟩ hg hD hr
    (by unfold SeqOk; exact ⟨hp, Nat.zero_le _⟩) as ⟨r, s1, g1, g2, g3⟩
  step as ⟨cf, hcf⟩
  cases cf with
  | Continue q =>
    have hv : r = .Ok q := by simp [hcf, unbranch]
    subst hv
    obtain ⟨p1, p2, p3⟩ := g3 q rfl
    clear hcf
    step*
    all_goals first
      | close_post
      | close_side
  | Break e => auto_total

@[step]
theorem augmented_assignment_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    statement.augmented_assignment src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.augmented_assignment
  auto_total

theorem parse_assignment_total (toks : alloc.vec.Vec token.Token) (b : Usize) (_hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    statement.parse_assignment src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.parse_assignment
  step with no_assignment_marker_spec s pos b as ⟨skip, hskip⟩
  split
  · auto_total
  unfold statement.assignment_full
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_return_stmt_total (toks : alloc.vec.Vec token.Token) (b : Usize) (_hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    statement.parse_return_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.parse_return_stmt
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_break_stmt_total (toks : alloc.vec.Vec token.Token) (b : Usize) (_hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    statement.parse_break_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.parse_break_stmt
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_continue_stmt_total (toks : alloc.vec.Vec token.Token) (b : Usize) (_hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    statement.parse_continue_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.parse_continue_stmt
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

end seedbed_python.parser
