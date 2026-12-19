import Proofs.Parser.CompareAlt
import Proofs.Parser.ExprStart
import Proofs.Parser.FastBinary
import Proofs.Parser.FirstRound
import Proofs.Parser.LiteralPatternTotal
import Proofs.Parser.PrimaryExpression
import Proofs.Parser.PrimaryCallDef
import Proofs.Parser.StopGrowth
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser


@[step]
theorem repeat_compare_pair_loop_total (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s : Parser) (b : Usize) (pairs : expression.Comparisons) (hg : Good toks s)
    (hD : AllD toks b) (hr : Room toks) (hq : PairsOk toks pairs) :
    expression.repeat_compare_pair_loop src s b pairs ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q, r = .Ok q → PairsOk toks q ∧ pairs.«end».val ≤ q.«end».val ⦄ := by
  unfold expression.repeat_compare_pair_loop
  step*
  all_goals first | close_post | close_side | (rcases hit with ⟨⟨co, ni⟩, e⟩; auto_total)
termination_by Usize.max - pairs.«end».val
decreasing_by scalar_decr_tac

@[step]
theorem repeat_compare_pair_total (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s : Parser) (b : Usize) (pairs : expression.Comparisons) (hg : Good toks s)
    (hD : AllD toks b) (hr : Room toks) (hq : PairsOk toks pairs) :
    expression.repeat_compare_pair src s b pairs ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q, r = .Ok q → PairsOk toks q ∧ pairs.«end».val ≤ q.«end».val ⦄ := by
  unfold expression.repeat_compare_pair
  exact repeat_compare_pair_loop_total toks src s b pairs hg hD hr hq

@[step]
theorem starred_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (_hp : pos.val ≤ toks.val.length) :
    expression.starred src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.starred
  auto_total

@[step]
theorem expression_without_walrus_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.expression_without_walrus src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.expression_without_walrus
  auto_total

@[step]
theorem bool_operand_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize) (op : tree.BoolOperator)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.bool_operand src s pos b op ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.bool_operand
  cases op <;> auto_total

@[step]
theorem compare_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.compare src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.compare
  simp only [compare_tail_eq, expression.finish_compare]
  step as ⟨r, s', hg', hgrow, hhit⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  cases r with
  | Ok val => cases val <;> auto_total
  | Err e => auto_total

@[step]
theorem binary_right_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize) (which : expression.BinaryLevel)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.binary_right src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.binary_right
  cases which <;> auto_total

@[step]
theorem power_operator_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.power_operator src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.power_operator
  step*
  all_goals first | close_post | close_side | (subst_vars; close_post)

@[step]
theorem awaited_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (_hp : pos.val ≤ toks.val.length) :
    expression.awaited src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.awaited
  auto_total

@[step]
theorem attribute_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.attribute src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.attribute
  auto_total

@[step]
theorem call_with_generator_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.call_with_generator src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.call_with_generator
  auto_total

@[step]
theorem call_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.call src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  rw [call_eq]
  unfold seedThen callTail callRest addTwo
  rw [← parse_primary_eq]
  step*
  all_goals first
    | close_post
    | close_side
    | (split <;> first | auto_total | (rename_i hit _; rcases hit with ⟨⟨a, k⟩, e⟩; auto_total))

@[step]
theorem subscript_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.subscript src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.subscript
  auto_total

@[step]
theorem atom_braced_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.atom_braced src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.atom_braced
  auto_total

@[step]
theorem atom_bracketed_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.atom_bracketed src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.atom_bracketed
  auto_total

@[step]
theorem atom_parenthesized_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.atom_parenthesized src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.atom_parenthesized
  auto_total

@[step]
theorem group_inner_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.group_inner src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.group_inner
  auto_total

@[step]
theorem yield_from_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (_hp : pos.val ≤ toks.val.length) :
    expression.yield_from src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.yield_from
  auto_total

@[step]
theorem yield_value_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (_hp : pos.val ≤ toks.val.length) :
    expression.yield_value src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.yield_value
  auto_total

open Lean Meta Elab Tactic in
elab "cases_pair" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    for decl in ← getLCtx do
      if !decl.isImplementationDetail then
        let ty ← whnf decl.type
        if ty.isAppOfArity ``Prod 2 then
          let subgoals ← goal.cases decl.fvarId
          replaceMainGoal (subgoals.map (·.mvarId)).toList
          return
    throwError "no pair in context"

open Lean Meta Elab Tactic in
elab "cases_hit" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    for decl in ← getLCtx do
      if !decl.isImplementationDetail then
        let ty ← whnf decl.type
        if ty.isAppOf ``Hit then
          let subgoals ← goal.cases decl.fvarId
          replaceMainGoal (subgoals.map (·.mvarId)).toList
          return
    throwError "no hit in context"

syntax "auto_kv" : tactic
macro_rules
  | `(tactic| auto_kv) => `(tactic| (step*; all_goals first
    | close_post
    | close_side
    | (cases_hit; cases_pair; (try dsimp only); auto_kv)
    | (split <;> auto_kv)))

syntax "auto_pair" : tactic
macro_rules
  | `(tactic| auto_pair) => `(tactic| (step*; all_goals first | close_post | close_side | (cases_pair; (try dsimp only); auto_pair) | (split <;> auto_pair)))

@[step]
theorem tuple_items_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.tuple_items src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold expression.tuple_items
  auto_list

@[step]
theorem single_slice_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.single_slice src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.single_slice
  auto_total

@[step]
theorem slice_or_starred_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.slice_or_starred src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.slice_or_starred
  auto_total

@[step]
theorem optional_expression_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    display.optional_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ v, r = .Ok v → pos.val ≤ v.2.val ∧ v.2.val ≤ toks.val.length ∧
        ∀ id, v.1 = some id → id.val < s'.arena.nodes.val.length ⦄ := by
  unfold display.optional_expression
  auto_pair

@[step]
theorem slice_step_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    display.slice_step src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ v, r = .Ok v → pos.val ≤ v.2.val ∧ v.2.val ≤ toks.val.length ⦄ := by
  unfold display.slice_step
  auto_pair

@[step]
theorem plain_index_spec (s : Parser) (pos e x : Usize) (hp : pos.val < Usize.max) :
    display.plain_index s pos e x ⦃ b => b = true → 32 < x.val ∧
      Spec.kindAt (specToks s.tokens) (pos.val + 1) ≠ some .ColonEqual ∧
      Spec.kindAt (specToks s.tokens) e.val ≠ some .ColonEqual ⦄ := by
  unfold display.plain_index
  split
  · step as ⟨i, hi⟩
    step with at_kind_spec s i .ColonEqual kind_colon as ⟨b, hb⟩
    split
    · simp
    · rename_i hn
      step with at_kind_spec s e .ColonEqual kind_colon as ⟨b', hb'⟩
      intro h
      rw [← hi]
      exact ⟨by scalar_tac,
        kindAt_of_not_at _ s i.val .ColonEqual rfl (fun h' => hn (hb.mpr h')),
        kindAt_of_not_at _ s e.val .ColonEqual rfl (fun h' => of_decide_eq_true h (hb'.mpr h'))⟩
  · simp

@[step]
theorem slice_raw_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    display.slice_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold display.slice_raw
  auto_pair

@[step]
theorem singleton_optional_spec (key : Option tree.NodeId) :
    display.singleton_optional key ⦃ v => v.val.length = 1 ⦄ := by
  unfold display.singleton_optional
  step*

@[step]
theorem unpacked_pair_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (_hp : pos.val ≤ toks.val.length) :
    display.unpacked_pair src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold display.unpacked_pair
  auto_kv

@[step]
theorem comma_pair_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (_hp : pos.val ≤ toks.val.length) :
    display.comma_pair src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold display.comma_pair
  step*
  all_goals first
    | close_post
    | close_side
    | exact ⟨by assumption, by assumption, HitEnd.shift (by assumption) (by scalar_tac)⟩

@[step]
theorem repeat_pairs_loop_total (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s : Parser) (b : Usize) (q : display.PairSequence) (hg : Good toks s)
    (hD : AllD toks b) (hr : Room toks) (hq : PairSeqOk toks q) :
    display.repeat_pairs_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → PairSeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ⦄ := by
  unfold display.repeat_pairs_loop
  step*
  all_goals first | close_post | close_side | (rcases hit with ⟨⟨o, ni⟩, e⟩; auto_total)
termination_by Usize.max - q.«end».val
decreasing_by scalar_decr_tac

@[step]
theorem repeat_pairs_total (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s : Parser) (b : Usize) (q : display.PairSequence) (hg : Good toks s)
    (hD : AllD toks b) (hr : Room toks) (hq : PairSeqOk toks q) :
    display.repeat_pairs src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → PairSeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ⦄ := by
  unfold display.repeat_pairs
  exact repeat_pairs_loop_total toks src s b q hg hD hr hq

@[step]
theorem repeat_star_named_expression_loop_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (q : Sequence) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks)
    (hq : SeqOk toks q) :
    expression.repeat_star_named_expression_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧
        q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold expression.repeat_star_named_expression_loop
  auto_total
termination_by Usize.max - q.«end».val
decreasing_by scalar_decr_tac

@[step]
theorem repeat_star_named_expression_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (q : Sequence) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks)
    (hq : SeqOk toks q) :
    expression.repeat_star_named_expression src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧
        q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold expression.repeat_star_named_expression
  exact repeat_star_named_expression_loop_total toks b src s q hg hD hr hq

@[step]
theorem expression_statement_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    statement.expression_statement src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.expression_statement
  auto_total

@[step]
theorem keyword_statement_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize) (which : statement.KeywordStatement)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    statement.keyword_statement src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.keyword_statement
  cases which <;> auto_total

@[step]
theorem raise_cause_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (_hp : pos.val ≤ toks.val.length) :
    statement.raise_cause src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.raise_cause
  auto_total

@[step]
theorem named_or_plain_expression_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    argument.named_or_plain_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold argument.named_or_plain_expression
  auto_total

@[step]
theorem argument_item_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    argument.argument_item src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold argument.argument_item
  auto_total

@[step]
theorem separated_item_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize) (which : Separated)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (_hp : pos.val ≤ toks.val.length) :
    separated_item src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold separated_item
  cases which <;> auto_total

@[step]
theorem expression_raw_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.expression_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.expression_raw expression.expression_full
  step as ⟨close, hc⟩
  split
  · auto_total
  step as ⟨attempt, ha⟩
  split
  · have hb := (ha (by assumption)).1
    step as ⟨c, hc⟩
    step with hD.parse_primary_lower c (by scalar_tac) src s pos hg hp
    auto_total
  · auto_total

@[step]
theorem inversion_raw_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.inversion_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.inversion_raw
  auto_total

@[step]
theorem factor_raw_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.factor_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.factor_raw
  auto_total

@[step]
theorem repeat_separated_loop_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser)
    (which : Separated) (q : Sequence) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks)
    (hq : SeqOk toks q) :
    repeat_separated_loop src s b which q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold repeat_separated_loop
  auto_total
termination_by Usize.max - q.«end».val
decreasing_by scalar_decr_tac

@[step]
theorem keyword_statements_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    statement.keyword_statements src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.keyword_statements
  auto_total

@[step]
theorem raise_with_exception_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (_hp : pos.val ≤ toks.val.length) :
    statement.raise_with_exception src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.raise_with_exception
  auto_total

@[step]
theorem star_expression_raw_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.star_expression_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.star_expression_raw
  auto_total

@[step]
theorem await_primary_raw_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.await_primary_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.await_primary_raw
  auto_total

@[step]
theorem primary_raw_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.primary_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.primary_raw
  auto_total

@[step]
theorem repeat_separated_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser)
    (which : Separated) (q : Sequence) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks)
    (hq : SeqOk toks q) :
    repeat_separated src s b which q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold repeat_separated
  auto_total

@[step]
theorem slices_tuple_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.slices_tuple src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.slices_tuple
  auto_total

@[step]
theorem bitwise_or_raw_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.bitwise_or_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  exact FastBinary.bitwise_or_raw_total toks src b hr (hD.parse_bitwise_xor src) s pos hg hp

@[step]
theorem simple_stmt_raw_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    statement.simple_stmt_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.simple_stmt_raw
  auto_total

@[step]
theorem bool_op_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize) (op : tree.BoolOperator)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.bool_op src s pos b op ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.bool_op
  cases op <;> step*
  all_goals first | close_post | close_side | (subst_vars; close_post)

@[step]
theorem star_expressions_body_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.star_expressions_body src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.star_expressions_body
  auto_total

@[step]
theorem disjunction_raw_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.disjunction_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.disjunction_raw
  auto_total

@[step]
theorem conjunction_raw_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.conjunction_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.conjunction_raw
  auto_total

@[step]
theorem string_part_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    string.string_part src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold string.string_part
  auto_total

@[step]
theorem atom_strings_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.atom_strings src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.atom_strings
  auto_total

@[step]
theorem repeat_fstring_middle_loop_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser)
    (q : Sequence) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hq : SeqOk toks q) :
    string.repeat_fstring_middle_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold string.repeat_fstring_middle_loop
  auto_total
termination_by Usize.max - q.«end».val
decreasing_by scalar_decr_tac

@[step]
theorem repeat_fstring_middle_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser)
    (q : Sequence) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hq : SeqOk toks q) :
    string.repeat_fstring_middle src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold string.repeat_fstring_middle
  auto_total

@[step]
theorem repeat_format_spec_loop_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser)
    (q : Sequence) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hq : SeqOk toks q) :
    string.repeat_format_spec_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold string.repeat_format_spec_loop
  auto_total
termination_by Usize.max - q.«end».val
decreasing_by scalar_decr_tac

@[step]
theorem repeat_format_spec_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser)
    (q : Sequence) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hq : SeqOk toks q) :
    string.repeat_format_spec src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold string.repeat_format_spec
  auto_total

@[step]
theorem repeat_string_part_loop_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser)
    (q : Sequence) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hq : SeqOk toks q)
    (hn : NodesIn s q.items.val) :
    string.repeat_string_part_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → PartsPost toks s' q q' ⦄ := by
  unfold string.repeat_string_part_loop
  step as ⟨r, s1, g1, g2, g3⟩
  step as ⟨cf, hcf⟩
  cases cf with
  | Continue val =>
    have hv : r = .Ok val := by simp [hcf, unbranch]
    subst hv
    cases val with
    | none =>
      simp only [WP.spec_ok]
      exact ⟨g1, g2, fun q' h => by cases h; exact parts_refl hq (hn.mono g2)⟩
    | some hit =>
      simp only []
      split
      · rename_i hgt
        obtain ⟨h1, h2, h3⟩ := g3
        step as ⟨v, hv'⟩
        step with repeat_string_part_loop_total toks b src s1 ⟨v, hit.«end»⟩ g1 hD hr
          (by unfold SeqOk; simp only [hv', List.length_append, List.length_singleton]; unfold SeqOk at hq; scalar_tac)
          (by rw [hv']; exact hn.push g2 h3) as ⟨r2, s2, k1, k2, k3⟩
        refine ⟨k1, Grow.trans g2 k2, fun q' hq' => ?_⟩
        refine parts_trans (q1 := ⟨v, hit.«end»⟩) (by simp only []; scalar_tac) (by simp only [hv', List.length_append, List.length_singleton]; scalar_tac) (by simp only [hv', List.length_append, List.length_singleton]; scalar_tac) (fun _ => by simp only [hv', List.length_append, List.length_singleton]; scalar_tac) (k3 q' hq')
      · simp only [WP.spec_ok]
        exact ⟨g1, g2, fun q' h => by cases h; exact parts_refl hq (hn.mono g2)⟩
  | Break res =>
    step*
termination_by Usize.max - q.«end».val
decreasing_by scalar_decr_tac

@[step]
theorem repeat_string_part_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser)
    (q : Sequence) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hq : SeqOk toks q)
    (hn : NodesIn s q.items.val) :
    string.repeat_string_part src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → PartsPost toks s' q q' ⦄ := by
  unfold string.repeat_string_part
  exact repeat_string_part_loop_total toks b src s q hg hD hr hq hn

@[step]
theorem repeat_tstring_middle_loop_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser)
    (q : Sequence) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hq : SeqOk toks q) :
    string.repeat_tstring_middle_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold string.repeat_tstring_middle_loop
  auto_total
termination_by Usize.max - q.«end».val
decreasing_by scalar_decr_tac

@[step]
theorem repeat_tstring_middle_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser)
    (q : Sequence) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hq : SeqOk toks q) :
    string.repeat_tstring_middle src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold string.repeat_tstring_middle
  auto_total

@[step]
theorem repeat_tstring_format_spec_loop_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser)
    (q : Sequence) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hq : SeqOk toks q) :
    string.repeat_tstring_format_spec_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold string.repeat_tstring_format_spec_loop
  auto_total
termination_by Usize.max - q.«end».val
decreasing_by scalar_decr_tac

@[step]
theorem repeat_tstring_format_spec_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser)
    (q : Sequence) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hq : SeqOk toks q) :
    string.repeat_tstring_format_spec src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold string.repeat_tstring_format_spec
  auto_total

@[step]
theorem repeat_tstring_loop_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser)
    (q : Sequence) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hq : SeqOk toks q) :
    string.repeat_tstring_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold string.repeat_tstring_loop
  auto_total
termination_by Usize.max - q.«end».val
decreasing_by scalar_decr_tac

@[step]
theorem repeat_tstring_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser)
    (q : Sequence) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hq : SeqOk toks q) :
    string.repeat_tstring src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold string.repeat_tstring
  auto_total

@[step]
theorem tstring_raw_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    string.tstring_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold string.tstring_raw
  auto_total

@[step]
theorem template_strings_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    string.template_strings src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  have h32 := hr.1
  unfold string.template_strings
  step with repeat_tstring_total toks b src s ⟨alloc.vec.Vec.new tree.NodeId, pos⟩ hg hD hr
    (by unfold SeqOk; exact ⟨hp, Nat.zero_le _⟩) as ⟨r, s1, g1, g2, g3⟩
  step as ⟨cf, hcf⟩
  cases cf with
  | Continue q =>
    have hv : r = .Ok q := by simp [hcf, unbranch]
    subst hv
    obtain ⟨p1, p2, p3⟩ := g3 q rfl
    simp only []
    split
    · step as ⟨r2, hr2⟩
      simp only [hr2, HitOk]
      exact ⟨g1, g2, trivial⟩
    · rename_i hne
      step with concatenate_tstrings_spec h32 toks s1 q.items.deref pos q.«end» g1 hr (by scalar_tac) p1.1
        as ⟨r2, s2, k1, k2, k3⟩
      exact ⟨k1, Grow.trans g2 k2, k3⟩
  | Break e => auto_total

@[step]
theorem strings_raw_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    string.strings_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  have h32 := hr.1
  unfold string.strings_raw
  have guard : string.single_string s pos ⦃ _ => True ⦄ := by
    unfold string.single_string
    auto_total
  step with guard as ⟨single⟩
  split
  · exact parse_string_total toks src s pos b hg hr
  unfold string.strings_full
  step with repeat_string_part_total toks b src s ⟨alloc.vec.Vec.new tree.NodeId, pos⟩ hg hD hr
    (by unfold SeqOk; exact ⟨hp, Nat.zero_le _⟩) (by intro n hn; simp [alloc.vec.Vec.new] at hn)
    as ⟨r, s1, g1, g2, g3⟩
  step as ⟨cf, hcf⟩
  cases cf with
  | Continue q =>
    have hv : r = .Ok q := by simp [hcf, unbranch]
    subst hv
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := g3 q rfl
    simp only []
    split
    · rename_i hgt
      step with concatenate_strings_spec h32 toks src s1 q.items.deref pos q.«end» g1 hr
        (by simpa [alloc.vec.Vec.deref] using p6)
        (by have := p5 (by scalar_tac); simpa [alloc.vec.Vec.deref] using this) (by scalar_tac) p1.1
        as ⟨r2, s2, k1, k2, k3⟩
      exact ⟨k1, Grow.trans g2 k2, k3⟩
    · step as ⟨r2, s2, k1, k2, k3⟩
      exact ⟨k1, Grow.trans g2 k2, k3⟩
  | Break e => auto_total

@[step]
theorem memo_dispatch_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize) (rule : Memoized)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    memo_dispatch src s pos b rule ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold memo_dispatch
  cases rule <;> auto_total

@[step]
theorem first_round_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize) (rule : Memoized)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    first_round src s pos b rule ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold first_round
  cases rule <;> auto_total

@[step]
theorem memoized_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize) (rule : Memoized)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    memoized src s pos b rule ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold memoized
  cases rule <;> auto_total

theorem parse_star_target_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    target.parse_star_target src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold target.parse_star_target
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_target_with_star_atom_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    target.parse_target_with_star_atom src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold target.parse_target_with_star_atom
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

@[step]
theorem grow_loop_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (rule : Memoized) (best : Memo) (best_end : Usize) (hg : Good toks s) (hD : AllD toks b)
    (hr : Room toks) (hp : pos.val ≤ toks.val.length)
    (hbest : MemoFits toks.val.length s.arena.nodes.val.length pos.val best) :
    grow_loop src s pos b rule best best_end ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold grow_loop
  step as ⟨s1, hg1, hw1, ha1⟩
  step as ⟨stop, hstop⟩
  split
  · step as ⟨r, hr1⟩
    subst hr1
    exact ⟨hg1, hw1, HitOk.mono (hitOk_memoRes hbest) hw1⟩
  step with next_round_spec src s1 pos b rule best_end _
    (memo_dispatch_total toks b src s1 pos rule hg1 hD hr hp)
    (fun _ _ => first_round_total toks b src s1 pos rule hg1 hD hr hp) as ⟨s2, r, hg2, hw2, hok⟩
  step*
  all_goals first
    | close_post
    | close_side
    | (refine ⟨by assumption, by grow_chain, ?_⟩
       subst_vars
       exact HitOk.mono (hitOk_memoRes hbest) (by grow_chain))
termination_by Usize.max - best_end.val
decreasing_by scalar_decr_tac

@[step]
theorem grow_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize) (rule : Memoized)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    grow src s pos b rule ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold grow
  cases rule <;> auto_total

@[step]
theorem left_recursive_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize) (rule : Memoized)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    left_recursive src s pos b rule ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold left_recursive
  cases rule <;> auto_total

theorem parse_t_primary_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    target.parse_t_primary src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold target.parse_t_primary
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_del_target_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    target.parse_del_target src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold target.parse_del_target
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_star_expressions_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_star_expressions src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_star_expressions
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_star_expression_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_star_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_star_expression
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_expression_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_expression
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem conditional_body_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.conditional_body src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.conditional_body
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem conditional_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.conditional src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.conditional
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hv := hr0 v rfl
    have hD : AllD toks v := ih v (by scalar_tac)
    have body := conditional_body_total toks v hr (fun c h => ih c (by scalar_tac)) src s pos hg hp
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with body as ⟨r', s', hg', hgrow, hhit⟩
    cases r' with
    | Ok val => cases val <;> auto_total
    | Err e => auto_total
  | Err e => auto_total

theorem parse_named_expression_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_named_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_named_expression
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_assignment_expression_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_assignment_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_assignment_expression
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_disjunction_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_disjunction src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_disjunction
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_conjunction_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_conjunction src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_conjunction
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_inversion_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_inversion src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_inversion
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem unary_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize) (which : expression.Unary)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    expression.unary src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.unary
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_comparison_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_comparison src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_comparison
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

@[step]
theorem gather_pairs_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (which : pattern.PairItem) (hg : Good toks s) (hD : AllD toks b)
    (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    pattern.gather_pairs src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitEnd toks pos r ⦄ := by
  unfold pattern.gather_pairs
  step*
  all_goals first
    | close_post
    | close_side
    | (rcases first with ⟨⟨o, ni⟩, e⟩; dsimp only; step*; all_goals first | close_side | (refine ⟨by assumption, Grow.trans r_post1 ‹Grow state1 _›, ?_⟩; simp_all [unbranch, HitEnd, PairSeqOk]; first | done | scalar_tac))

end seedbed_python.parser
