import Proofs.Parser.Total
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

macro "close_loop" : tactic => `(tactic| first
  | close_list
  | (simp_all [HitList, HitEnd, unbranch, SeqOk]; done)
  | (simp_all [HitList, HitEnd, unbranch, SeqOk]; scalar_tac)
  | (simp_all [HitList, HitEnd, unbranch, SeqOk]; and_intros <;> scalar_tac)
  | (refine ⟨by assumption, by grow_chain, ?_⟩
     intro q' hq'
     simp_all [HitList, HitEnd, unbranch, SeqOk]
     and_intros <;> scalar_tac))

@[step]
theorem simple_stmts_single_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    statement.simple_stmts_single src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitList toks pos r ⦄ := by
  unfold statement.simple_stmts_single
  auto_list

@[step]
theorem simple_stmts_gathered_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (pos : Usize) (hg : Good toks s) (hD : AllD toks b)
    (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    statement.simple_stmts_gathered src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitList toks pos r ⦄ := by
  unfold statement.simple_stmts_gathered
  auto_list

@[step]
theorem parse_simple_stmts_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    statement.parse_simple_stmts src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitList toks pos r ⦄ := by
  unfold statement.parse_simple_stmts
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := allD toks hr v.val v rfl
    auto_list
  | Err e => auto_list

@[step]
theorem parse_statement_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    statement.parse_statement src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitList toks pos r ⦄ := by
  unfold statement.parse_statement
  auto_list

@[step]
theorem repeat_statement_loop_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (q : Sequence) (hg : Good toks s)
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

@[step]
theorem parse_statements_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    statement.parse_statements src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitEnd toks pos r ⦄ := by
  unfold statement.parse_statements statement.repeat_statement
  step as ⟨r, hr0⟩
  step as ⟨cf, hcf⟩
  cases cf with
  | Continue v =>
    simp only []
    step with repeat_statement_loop_total toks v src s ⟨alloc.vec.Vec.new tree.NodeId, pos⟩
      hg hr (by simp) hp as ⟨r1, s1, g1, g2, g3⟩
    auto_list
  | Break e => auto_list

@[step]
theorem expressions_tuple_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    expression.expressions_tuple src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold expression.expressions_tuple
  auto_total

@[step]
theorem expressions_single_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    expression.expressions_single src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold expression.expressions_single
  auto_total

@[step]
theorem parse_expressions_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    expression.parse_expressions src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold expression.parse_expressions
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := allD toks hr v.val v rfl
    auto_total
  | Err e => auto_total

theorem parse_file_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    statement.parse_file src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.parse_file
  auto_list

end seedbed_python.parser
