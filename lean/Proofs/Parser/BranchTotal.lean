import Proofs.Parser.BranchBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

structure AllD2 (toks : alloc.vec.Vec token.Token) (b : Usize) : Prop where
  parse_block : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → compound.parse_block src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  parse_if_stmt : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → compound.parse_if_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_elif_stmt : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → compound.parse_elif_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_else_block : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → compound.parse_else_block src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  parse_while_stmt : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → compound.parse_while_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_statements : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_statements src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  parse_statement : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_statement src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitList toks pos r ⦄
  parse_compound_stmt : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_compound_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄

@[step]
theorem parse_block_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD2 : AllD2 toks b) (hp : pos.val ≤ toks.val.length) :
    compound.parse_block src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ :=
  hD2.parse_block src s pos hg hp

@[step]
theorem parse_if_stmt_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD2 : AllD2 toks b) (hp : pos.val ≤ toks.val.length) :
    compound.parse_if_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD2.parse_if_stmt src s pos hg hp

@[step]
theorem parse_elif_stmt_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD2 : AllD2 toks b) (hp : pos.val ≤ toks.val.length) :
    compound.parse_elif_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD2.parse_elif_stmt src s pos hg hp

@[step]
theorem parse_else_block_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD2 : AllD2 toks b) (hp : pos.val ≤ toks.val.length) :
    compound.parse_else_block src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ :=
  hD2.parse_else_block src s pos hg hp

@[step]
theorem parse_while_stmt_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD2 : AllD2 toks b) (hp : pos.val ≤ toks.val.length) :
    compound.parse_while_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD2.parse_while_stmt src s pos hg hp

@[step]
theorem parse_statements_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD2 : AllD2 toks b) (hp : pos.val ≤ toks.val.length) :
    statement.parse_statements src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ :=
  hD2.parse_statements src s pos hg hp

@[step]
theorem parse_statement_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD2 : AllD2 toks b) (hp : pos.val ≤ toks.val.length) :
    statement.parse_statement src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitList toks pos r ⦄ :=
  hD2.parse_statement src s pos hg hp

@[step]
theorem parse_compound_stmt_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD2 : AllD2 toks b) (hp : pos.val ≤ toks.val.length) :
    statement.parse_compound_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD2.parse_compound_stmt src s pos hg hp

@[step]
theorem block_indented_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD2 : AllD2 toks b)
    (_hp : pos.val ≤ toks.val.length) :
    compound.block_indented src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold compound.block_indented
  auto_list

@[step]
theorem branch_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (keyword : token.TokenKind) (hg : Good toks s) (hr : Room toks)
    (hD2 : AllD2 toks b) (_hp : pos.val ≤ toks.val.length) :
    compound.branch src s pos b keyword ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold compound.branch
  have hD : AllD toks b := allD toks hr b.val b rfl
  auto_list

@[step]
theorem if_chain_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (keyword : token.TokenKind) (hg : Good toks s) (hr : Room toks)
    (hD2 : AllD2 toks b) (hp : pos.val ≤ toks.val.length) :
    compound.if_chain src s pos b keyword ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold compound.if_chain
  auto_total

@[step]
theorem compound_if_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD2 : AllD2 toks b)
    (hp : pos.val ≤ toks.val.length) :
    statement.compound_if src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.compound_if
  auto_total

@[step]
theorem compound_while_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD2 : AllD2 toks b)
    (hp : pos.val ≤ toks.val.length) :
    statement.compound_while src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.compound_while
  auto_total

@[step]
theorem repeat_statement_loop_d2 (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (q : Sequence) (hg : Good toks s) (hD2 : AllD2 toks b)
    (hr : Room toks) (hq1 : q.items.val.length ≤ q.«end».val)
    (hq2 : q.«end».val ≤ toks.val.length) :
    statement.repeat_statement_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → q'.items.val.length ≤ q'.«end».val ∧
        q'.«end».val ≤ toks.val.length ∧ q.«end».val ≤ q'.«end».val ⦄ := by
  unfold statement.repeat_statement_loop
  step*
  all_goals close_loop
termination_by Usize.max - q.«end».val
decreasing_by scalar_decr_tac

theorem parse_block_d2 (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD2 toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    compound.parse_block src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold compound.parse_block
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD2 : AllD2 toks v := ih v (by have := hr0 v rfl; scalar_tac)
    step*
    all_goals first | close_end | close_list | close_side
  | Err e => auto_list

theorem parse_if_stmt_d2 (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD2 toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    compound.parse_if_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold compound.parse_if_stmt
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD2 : AllD2 toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_elif_stmt_d2 (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD2 toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    compound.parse_elif_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold compound.parse_elif_stmt
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD2 : AllD2 toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_else_block_d2 (toks : alloc.vec.Vec token.Token) (b : Usize) (_hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD2 toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    compound.parse_else_block src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold compound.parse_else_block
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD2 : AllD2 toks v := ih v (by have := hr0 v rfl; scalar_tac)
    step*
    all_goals first | close_end | close_list | close_side
  | Err e => auto_list

theorem parse_while_stmt_d2 (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD2 toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    compound.parse_while_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold compound.parse_while_stmt
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD2 : AllD2 toks v := ih v (by have := hr0 v rfl; scalar_tac)
    have hD : AllD toks v := allD toks hr v.val v rfl
    auto_total
  | Err e => auto_total

theorem parse_statements_d2 (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD2 toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    statement.parse_statements src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold statement.parse_statements statement.repeat_statement
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD2 : AllD2 toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_list
  | Err e => auto_list

theorem parse_statement_d2 (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD2 toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    statement.parse_statement src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitList toks pos r ⦄ := by
  unfold statement.parse_statement
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD2 : AllD2 toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_list
  | Err e => auto_list

theorem parse_compound_stmt_d2 (toks : alloc.vec.Vec token.Token) (b : Usize) (_hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD2 toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    statement.parse_compound_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.parse_compound_stmt
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD2 : AllD2 toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem allD2 (toks : alloc.vec.Vec token.Token) (hr : Room toks) :
    ∀ n (b : Usize), b.val = n → AllD2 toks b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b hb
    have ih' : ∀ b' : Usize, b'.val < b.val → AllD2 toks b' := fun b' h => ih b'.val (hb ▸ h) b' rfl
    exact {
      parse_block := parse_block_d2 toks b hr ih',
      parse_if_stmt := parse_if_stmt_d2 toks b hr ih',
      parse_elif_stmt := parse_elif_stmt_d2 toks b hr ih',
      parse_else_block := parse_else_block_d2 toks b hr ih',
      parse_while_stmt := parse_while_stmt_d2 toks b hr ih',
      parse_statements := parse_statements_d2 toks b hr ih',
      parse_statement := parse_statement_d2 toks b hr ih',
      parse_compound_stmt := parse_compound_stmt_d2 toks b hr ih' }

@[step]
theorem parse_block_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    compound.parse_block src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ :=
  (allD2 toks hr b.val b rfl).parse_block src s pos hg hp

@[step]
theorem parse_if_stmt_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    compound.parse_if_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  (allD2 toks hr b.val b rfl).parse_if_stmt src s pos hg hp

@[step]
theorem parse_elif_stmt_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    compound.parse_elif_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  (allD2 toks hr b.val b rfl).parse_elif_stmt src s pos hg hp

@[step]
theorem parse_else_block_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    compound.parse_else_block src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ :=
  (allD2 toks hr b.val b rfl).parse_else_block src s pos hg hp

@[step]
theorem parse_while_stmt_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    compound.parse_while_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  (allD2 toks hr b.val b rfl).parse_while_stmt src s pos hg hp

@[step]
theorem parse_compound_stmt_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    statement.parse_compound_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  (allD2 toks hr b.val b rfl).parse_compound_stmt src s pos hg hp

@[step]
theorem parse_statement_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    statement.parse_statement src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitList toks pos r ⦄ :=
  (allD2 toks hr b.val b rfl).parse_statement src s pos hg hp

@[step]
theorem parse_statements_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    statement.parse_statements src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitEnd toks pos r ⦄ :=
  (allD2 toks hr b.val b rfl).parse_statements src s pos hg hp

@[step]
theorem repeat_statement_loop_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (q : Sequence) (hg : Good toks s)
    (hr : Room toks) (hq1 : q.items.val.length ≤ q.«end».val)
    (hq2 : q.«end».val ≤ toks.val.length) :
    statement.repeat_statement_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → q'.items.val.length ≤ q'.«end».val ∧
        q'.«end».val ≤ toks.val.length ∧ q.«end».val ≤ q'.«end».val ⦄ :=
  repeat_statement_loop_d2 toks b src s q hg (allD2 toks hr b.val b rfl) hr hq1 hq2

end seedbed_python.parser
