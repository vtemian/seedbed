import Proofs.Parser.BranchTotal
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

@[step]
theorem compound_with_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD2 : AllD2 toks b)
    (hp : pos.val ≤ toks.val.length) :
    statement.compound_with src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.compound_with
  auto_total

@[step]
theorem compound_for_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD2 : AllD2 toks b)
    (hp : pos.val ≤ toks.val.length) :
    statement.compound_for src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.compound_for
  auto_total

@[step]
theorem compound_try_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD2 : AllD2 toks b)
    (hp : pos.val ≤ toks.val.length) :
    statement.compound_try src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.compound_try
  auto_total

@[step]
theorem handler_body_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (parts : Option tree.NodeId × Option text.TextRange × Usize)
    (hg : Good toks s) (hD2 : AllD2 toks b) (hr : Room toks) (hse : pos.val ≤ parts.2.2.val)
    (hp : parts.2.2.val ≤ toks.val.length) :
    compound.handler_body src s pos b parts ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  obtain ⟨o, o1, i⟩ := parts
  unfold compound.handler_body
  dsimp only at *
  auto_total

@[step]
theorem type_clause_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos start : Usize) (hg : Good toks s) (hD2 : AllD2 toks b) (hr : Room toks)
    (hse : pos.val ≤ start.val) (hp : start.val ≤ toks.val.length) :
    compound.type_clause src s pos b start ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold compound.type_clause
  have hD : AllD toks b := allD toks hr b.val b rfl
  auto_total

@[step]
theorem named_clause_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos start : Usize) (hg : Good toks s) (hD2 : AllD2 toks b) (hr : Room toks)
    (hse : pos.val ≤ start.val) (hp : start.val ≤ toks.val.length) :
    compound.named_clause src s pos b start ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold compound.named_clause
  have hD : AllD toks b := allD toks hr b.val b rfl
  auto_total

@[step]
theorem expression_ends_at_total (toks : alloc.vec.Vec token.Token) (s : Parser) (start e : Usize)
    (hg : Good toks s) :
    compound.expression_ends_at s start e ⦃ _ => True ⦄ := by
  unfold compound.expression_ends_at
  step with memo_get_spec toks s start .Expression hg as ⟨m, hm⟩
  cases m <;> simp

@[step]
theorem types_clause_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos start : Usize) (hg : Good toks s) (hD2 : AllD2 toks b) (hr : Room toks)
    (hse : pos.val ≤ start.val) (hp : start.val ≤ toks.val.length) :
    compound.types_clause src s pos b start ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold compound.types_clause
  have hD : AllD toks b := allD toks hr b.val b rfl
  auto_total

@[step]
theorem except_type_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD2 : AllD2 toks b) (hr : Room toks)
    (_hp : pos.val ≤ toks.val.length) :
    compound.except_type src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold compound.except_type
  auto_total

@[step]
theorem except_named_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD2 : AllD2 toks b) (hr : Room toks)
    (_hp : pos.val ≤ toks.val.length) :
    compound.except_named src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold compound.except_named
  auto_total

@[step]
theorem except_types_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD2 : AllD2 toks b) (hr : Room toks)
    (_hp : pos.val ≤ toks.val.length) :
    compound.except_types src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold compound.except_types
  auto_total

@[step]
theorem except_bare_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD2 : AllD2 toks b) (hr : Room toks)
    (_hp : pos.val ≤ toks.val.length) :
    compound.except_bare src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold compound.except_bare
  auto_total

@[step]
theorem except_star_type_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD2 : AllD2 toks b) (hr : Room toks)
    (_hp : pos.val ≤ toks.val.length) :
    compound.except_star_type src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold compound.except_star_type
  auto_total

@[step]
theorem except_star_named_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD2 : AllD2 toks b) (hr : Room toks)
    (_hp : pos.val ≤ toks.val.length) :
    compound.except_star_named src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold compound.except_star_named
  auto_total

@[step]
theorem except_star_types_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD2 : AllD2 toks b) (hr : Room toks)
    (_hp : pos.val ≤ toks.val.length) :
    compound.except_star_types src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold compound.except_star_types
  auto_total

@[step]
theorem with_clauses_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD2 : AllD2 toks b) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    compound.with_clauses src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold compound.with_clauses
  step*
  all_goals first | close_list | close_side

@[step]
theorem repeat_except_block_loop_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (q : Sequence) (hg : Good toks s) (hD2 : AllD2 toks b)
    (hr : Room toks) (hq : SeqOk toks q) :
    compound.repeat_except_block_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧
        q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold compound.repeat_except_block_loop
  auto_total
termination_by Usize.max - q.«end».val
decreasing_by scalar_decr_tac

@[step]
theorem repeat_except_block_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (q : Sequence) (hg : Good toks s) (hD2 : AllD2 toks b)
    (hr : Room toks) (hq : SeqOk toks q) :
    compound.repeat_except_block src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧
        q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold compound.repeat_except_block
  auto_total

@[step]
theorem repeat_except_star_block_loop_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (q : Sequence) (hg : Good toks s) (hD2 : AllD2 toks b)
    (hr : Room toks) (hq : SeqOk toks q) :
    compound.repeat_except_star_block_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧
        q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold compound.repeat_except_star_block_loop
  auto_total
termination_by Usize.max - q.«end».val
decreasing_by scalar_decr_tac

@[step]
theorem repeat_except_star_block_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (q : Sequence) (hg : Good toks s) (hD2 : AllD2 toks b)
    (hr : Room toks) (hq : SeqOk toks q) :
    compound.repeat_except_star_block src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧
        q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold compound.repeat_except_star_block
  auto_total

@[step]
theorem try_tail_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD2 : AllD2 toks b)
    (hp : pos.val ≤ toks.val.length) :
    compound.try_tail src s b pos ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ t, r = .Ok t → pos.val ≤ t.«end».val ∧ t.«end».val ≤ toks.val.length ⦄ := by
  unfold compound.try_tail
  step as ⟨r, state1, hg1, hgr1, hh1⟩
  step as ⟨cf, hcf⟩
  cases cf with
  | Continue val =>
    cases val with
    | none =>
      simp only []
      step*
      all_goals close_list
    | some hit =>
      simp only []
      step*
      all_goals first | close_list | close_side
  | Break e =>
    step*
    close_list

end seedbed_python.parser
