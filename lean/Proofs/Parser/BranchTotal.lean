import Proofs.Parser.BranchBase
import Proofs.Parser.LoopTryBase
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
  parse_for_stmt : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → compound.parse_for_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_with_stmt : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → compound.parse_with_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_try_stmt : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → compound.parse_try_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_except_block : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → compound.parse_except_block src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_except_star_block : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → compound.parse_except_star_block src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_finally_block : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → compound.parse_finally_block src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  parse_function_def : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → definition.parse_function_def src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_function_def_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → definition.parse_function_def_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_class_def : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → definition.parse_class_def src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_class_def_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → definition.parse_class_def_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_match_stmt : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_match_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_case_block : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_case_block src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄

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
theorem parse_for_stmt_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD2 : AllD2 toks b) (hp : pos.val ≤ toks.val.length) :
    compound.parse_for_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD2.parse_for_stmt src s pos hg hp

@[step]
theorem parse_with_stmt_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD2 : AllD2 toks b) (hp : pos.val ≤ toks.val.length) :
    compound.parse_with_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD2.parse_with_stmt src s pos hg hp

@[step]
theorem parse_try_stmt_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD2 : AllD2 toks b) (hp : pos.val ≤ toks.val.length) :
    compound.parse_try_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD2.parse_try_stmt src s pos hg hp

@[step]
theorem parse_except_block_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD2 : AllD2 toks b) (hp : pos.val ≤ toks.val.length) :
    compound.parse_except_block src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD2.parse_except_block src s pos hg hp

@[step]
theorem parse_except_star_block_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD2 : AllD2 toks b) (hp : pos.val ≤ toks.val.length) :
    compound.parse_except_star_block src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD2.parse_except_star_block src s pos hg hp

@[step]
theorem parse_finally_block_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD2 : AllD2 toks b) (hp : pos.val ≤ toks.val.length) :
    compound.parse_finally_block src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ :=
  hD2.parse_finally_block src s pos hg hp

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
theorem parse_function_def_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD2 : AllD2 toks b) (hp : pos.val ≤ toks.val.length) :
    definition.parse_function_def src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD2.parse_function_def src s pos hg hp

@[step]
theorem parse_function_def_raw_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD2 : AllD2 toks b) (hp : pos.val ≤ toks.val.length) :
    definition.parse_function_def_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD2.parse_function_def_raw src s pos hg hp

@[step]
theorem parse_class_def_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD2 : AllD2 toks b) (hp : pos.val ≤ toks.val.length) :
    definition.parse_class_def src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD2.parse_class_def src s pos hg hp

@[step]
theorem parse_class_def_raw_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD2 : AllD2 toks b) (hp : pos.val ≤ toks.val.length) :
    definition.parse_class_def_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD2.parse_class_def_raw src s pos hg hp

@[step]
theorem parse_match_stmt_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD2 : AllD2 toks b) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_match_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD2.parse_match_stmt src s pos hg hp

@[step]
theorem parse_case_block_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD2 : AllD2 toks b) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_case_block src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD2.parse_case_block src s pos hg hp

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
theorem ends_statements_total (toks : alloc.vec.Vec token.Token) (s : Parser)
    (pos b : Usize) (hg : Good toks s) : statement.ends_statements s pos b ⦃ _ => True ⦄ := by
  unfold statement.ends_statements
  step*

@[step]
theorem repeat_statement_loop_d2 (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (q : Sequence) (hg : Good toks s) (hD2 : AllD2 toks b)
    (hr : Room toks) (hq1 : q.items.val.length ≤ q.«end».val)
    (hq2 : q.«end».val ≤ toks.val.length) :
    statement.repeat_statement_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → q'.items.val.length ≤ q'.«end».val ∧
        q'.«end».val ≤ toks.val.length ∧ q.«end».val ≤ q'.«end».val ⦄ := by
  rw [repeat_statement_eq]
  step*
  all_goals close_loop
termination_by Usize.max - q.«end».val
decreasing_by scalar_decr_tac

