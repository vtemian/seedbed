import Proofs.Parser.DefinitionTotal
import Proofs.Parser.MatchTotal
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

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
  rw [parse_statement_eq]
  unfold viaDescendL statementBody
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

theorem parse_for_stmt_d2 (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD2 toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    compound.parse_for_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold compound.parse_for_stmt
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD2 : AllD2 toks v := ih v (by have := hr0 v rfl; scalar_tac)
    step*
    all_goals first
      | close_post
      | close_side
      | (rcases header with ⟨⟨ni, ni1⟩, hend⟩
         dsimp only
         auto_total)
  | Err e => auto_total

theorem parse_with_stmt_d2 (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD2 toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    compound.parse_with_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold compound.parse_with_stmt
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD2 : AllD2 toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_try_stmt_d2 (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD2 toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    compound.parse_try_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold compound.parse_try_stmt
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD2 : AllD2 toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e =>
    step as ⟨cf, hcf⟩
    cases cf with
    | Continue val => simp [unbranch] at hcf
    | Break r => auto_total

theorem parse_except_block_d2 (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD2 toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    compound.parse_except_block src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold compound.parse_except_block
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD2 : AllD2 toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_except_star_block_d2 (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD2 toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    compound.parse_except_star_block src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold compound.parse_except_star_block
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD2 : AllD2 toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_finally_block_d2 (toks : alloc.vec.Vec token.Token) (b : Usize) (_hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD2 toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    compound.parse_finally_block src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold compound.parse_finally_block
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD2 : AllD2 toks v := ih v (by have := hr0 v rfl; scalar_tac)
    step*
    all_goals first | close_end | close_list | close_side
  | Err e => auto_list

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
      parse_compound_stmt := parse_compound_stmt_d2 toks b hr ih',
      parse_for_stmt := parse_for_stmt_d2 toks b hr ih',
      parse_with_stmt := parse_with_stmt_d2 toks b hr ih',
      parse_try_stmt := parse_try_stmt_d2 toks b hr ih',
      parse_except_block := parse_except_block_d2 toks b hr ih',
      parse_except_star_block := parse_except_star_block_d2 toks b hr ih',
      parse_finally_block := parse_finally_block_d2 toks b hr ih',
      parse_function_def := parse_function_def_d2 toks b hr ih',
      parse_function_def_raw := parse_function_def_raw_d2 toks b hr ih',
      parse_class_def := parse_class_def_d2 toks b hr ih',
      parse_class_def_raw := parse_class_def_raw_d2 toks b hr ih',
      parse_match_stmt := parse_match_stmt_d2 toks b hr ih',
      parse_case_block := parse_case_block_d2 toks b hr ih' }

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
theorem parse_for_stmt_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    compound.parse_for_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  (allD2 toks hr b.val b rfl).parse_for_stmt src s pos hg hp

@[step]
theorem parse_with_stmt_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    compound.parse_with_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  (allD2 toks hr b.val b rfl).parse_with_stmt src s pos hg hp

@[step]
theorem parse_try_stmt_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    compound.parse_try_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  (allD2 toks hr b.val b rfl).parse_try_stmt src s pos hg hp

@[step]
theorem parse_except_block_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    compound.parse_except_block src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  (allD2 toks hr b.val b rfl).parse_except_block src s pos hg hp

@[step]
theorem parse_except_star_block_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    compound.parse_except_star_block src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  (allD2 toks hr b.val b rfl).parse_except_star_block src s pos hg hp

@[step]
theorem parse_finally_block_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    compound.parse_finally_block src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ :=
  (allD2 toks hr b.val b rfl).parse_finally_block src s pos hg hp

@[step]
theorem parse_function_def_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    definition.parse_function_def src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  (allD2 toks hr b.val b rfl).parse_function_def src s pos hg hp

@[step]
theorem parse_function_def_raw_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    definition.parse_function_def_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  (allD2 toks hr b.val b rfl).parse_function_def_raw src s pos hg hp

@[step]
theorem parse_class_def_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    definition.parse_class_def src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  (allD2 toks hr b.val b rfl).parse_class_def src s pos hg hp

@[step]
theorem parse_class_def_raw_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    definition.parse_class_def_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  (allD2 toks hr b.val b rfl).parse_class_def_raw src s pos hg hp

@[step]
theorem parse_match_stmt_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    pattern.parse_match_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  (allD2 toks hr b.val b rfl).parse_match_stmt src s pos hg hp

@[step]
theorem parse_case_block_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    pattern.parse_case_block src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  (allD2 toks hr b.val b rfl).parse_case_block src s pos hg hp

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
