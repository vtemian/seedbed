import Proofs.Parser.Basic
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def SeqOk (toks : alloc.vec.Vec token.Token) (q : Sequence) : Prop :=
  q.«end».val ≤ toks.val.length ∧ q.items.val.length ≤ q.«end».val + 1

def PairsOk (toks : alloc.vec.Vec token.Token) (q : expression.Comparisons) : Prop :=
  q.«end».val ≤ toks.val.length ∧ q.ops.val.length ≤ q.«end».val + 1 ∧
    q.comparators.val.length ≤ q.«end».val + 1

syntax "close_side" : tactic
macro_rules
  | `(tactic| close_side) => `(tactic| first
    | (simp_all [unbranch, SeqOk, PairsOk, HitOk, HitEnd, MemoFits]; done)
    | (simp_all [unbranch, SeqOk, PairsOk, HitOk, HitEnd, MemoFits]; scalar_tac)
    | (simp_all [unbranch, SeqOk, PairsOk, HitOk, HitEnd, MemoFits]; and_intros <;> scalar_tac))

syntax "auto_total" : tactic
macro_rules
  | `(tactic| auto_total) => `(tactic| (step*; all_goals first | close_post | close_side | (split <;> auto_total)))

@[step]
theorem finish_spec (toks : alloc.vec.Vec token.Token) (s : Parser) (kind : tree.NodeKind)
    (start e : Usize) (hg : Good toks s) (hr : Room toks) (hse : start.val ≤ e.val)
    (he : e.val ≤ toks.val.length) :
    action.finish s kind start e ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks start s' r ⦄ := by
  unfold action.finish
  auto_total

@[step]
theorem store_name_spec (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    action.store_name s pos ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ id, r = .Ok id → id.val < s'.nodes.val.length ⦄ := by
  unfold action.store_name
  step*

@[step]
theorem constant_spec (toks : alloc.vec.Vec token.Token) (s : Parser) (value : tree.Constant)
    (pos : Usize) (hg : Good toks s) (hr : Room toks) (hp : pos.val < toks.val.length) :
    expression.constant s value pos ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.constant
  step*

@[step]
theorem singleton_seq_spec (node : tree.NodeId) :
    action.singleton_seq node ⦃ v => v.val.length = 1 ⦄ := by
  unfold action.singleton_seq
  step*

@[step]
theorem first_item_spec (value : tree.NodeId) (e : Usize) :
    first_item value e ⦃ q => q.«end» = e ∧ q.items.val.length = 1 ⦄ := by
  unfold first_item
  step*

@[step]
theorem optional_spec (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (kind : token.TokenKind) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    optional s pos kind ⦃ q => pos.val ≤ q.val ∧ q.val ≤ toks.val.length ⦄ := by
  unfold optional
  step*

@[step]
theorem separator_spec (w : Separated) : separator w ⦃ _ => True ⦄ := by
  cases w <;> simp [separator]

@[step]
theorem binary_operator_spec (w : expression.Binary) : expression.binary_operator w ⦃ _ => True ⦄ := by
  cases w <;> simp [expression.binary_operator]

@[step]
theorem binary_token_spec (w : expression.Binary) : expression.binary_token w ⦃ _ => True ⦄ := by
  cases w <;> simp [expression.binary_token]

@[step]
theorem unary_operator_spec (w : expression.Unary) : expression.unary_operator w ⦃ _ => True ⦄ := by
  cases w <;> simp [expression.unary_operator]

@[step]
theorem unary_token_spec (w : expression.Unary) : expression.unary_token w ⦃ _ => True ⦄ := by
  cases w <;> simp [expression.unary_token]

@[step]
theorem bool_separator_spec (w : tree.BoolOperator) : expression.bool_separator w ⦃ _ => True ⦄ := by
  cases w <;> simp [expression.bool_separator]

@[step]
theorem starts_keyword_statement_spec (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize) (w : statement.KeywordStatement) (hg : Good toks s) :
    statement.starts_keyword_statement s pos w ⦃ _ => True ⦄ := by
  unfold statement.starts_keyword_statement
  cases w <;> step*

@[step]
theorem same_text_loop_spec (source : Slice U8) (i : Usize) (word : Slice U8) (index : Usize)
    (h : i.val + word.length ≤ source.length) :
    same_text_loop source i word index ⦃ _ => True ⦄ := by
  unfold same_text_loop
  dsimp only
  split
  · step*
  · simp
termination_by word.length - index.val
decreasing_by scalar_decr_tac

@[step]
theorem same_text_spec (source : Slice U8) (range : text.TextRange) (word : Slice U8) :
    same_text source range word ⦃ _ => True ⦄ := by
  unfold same_text
  split
  · simp
  · dsimp only
    split
    · simp
    · step*

@[step]
theorem at_soft_keyword_spec (toks : alloc.vec.Vec token.Token) (source : Slice U8) (s : Parser) (pos : Usize) (word : Slice U8) (hg : Good toks s) :
    at_soft_keyword source s pos word ⦃ _ => True ⦄ := by
  unfold at_soft_keyword
  step*

@[step]
theorem parse_nonlocal_stmt_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) :
    statement.parse_nonlocal_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.parse_nonlocal_stmt
  auto_total

@[step]
theorem parse_global_stmt_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) :
    statement.parse_global_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.parse_global_stmt
  auto_total

@[step]
theorem parse_continue_stmt_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) :
    statement.parse_continue_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.parse_continue_stmt
  auto_total

@[step]
theorem parse_break_stmt_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) :
    statement.parse_break_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.parse_break_stmt
  auto_total

@[step]
theorem parse_assert_stmt_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) :
    statement.parse_assert_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.parse_assert_stmt
  auto_total

@[step]
theorem parse_yield_stmt_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) :
    statement.parse_yield_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.parse_yield_stmt
  auto_total

@[step]
theorem parse_del_stmt_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) :
    statement.parse_del_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.parse_del_stmt
  auto_total

@[step]
theorem parse_import_stmt_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) :
    statement.parse_import_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.parse_import_stmt
  auto_total

@[step]
theorem parse_return_stmt_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) :
    statement.parse_return_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.parse_return_stmt
  auto_total

@[step]
theorem parse_assignment_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) :
    statement.parse_assignment src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.parse_assignment
  auto_total

@[step]
theorem parse_type_alias_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) :
    statement.parse_type_alias src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.parse_type_alias
  auto_total

@[step]
theorem parse_compound_stmt_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) :
    statement.parse_compound_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.parse_compound_stmt
  auto_total

@[step]
theorem parse_yield_expr_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) :
    expression.parse_yield_expr src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_yield_expr
  auto_total

@[step]
theorem parse_slices_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) :
    expression.parse_slices src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_slices
  auto_total

@[step]
theorem parse_arguments_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) :
    expression.parse_arguments src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold expression.parse_arguments
  auto_total

@[step]
theorem parse_genexp_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) :
    expression.parse_genexp src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_genexp
  auto_total

@[step]
theorem parse_tuple_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) :
    expression.parse_tuple src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_tuple
  auto_total

@[step]
theorem parse_lambdef_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) :
    expression.parse_lambdef src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_lambdef
  auto_total

@[step]
theorem parse_setcomp_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) :
    expression.parse_setcomp src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_setcomp
  auto_total

@[step]
theorem parse_dictcomp_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) :
    expression.parse_dictcomp src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_dictcomp
  auto_total

@[step]
theorem parse_set_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) :
    expression.parse_set src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_set
  auto_total

@[step]
theorem parse_dict_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) :
    expression.parse_dict src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_dict
  auto_total

@[step]
theorem parse_listcomp_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) :
    expression.parse_listcomp src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_listcomp
  auto_total

@[step]
theorem parse_list_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) :
    expression.parse_list src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_list
  auto_total

@[step]
theorem parse_strings_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) :
    expression.parse_strings src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_strings
  auto_total

@[step]
theorem parse_compare_op_bitwise_or_pair_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) :
    expression.parse_compare_op_bitwise_or_pair src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold expression.parse_compare_op_bitwise_or_pair
  auto_total

@[step]
theorem parse_pass_stmt_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) (hr : Room toks) :
    statement.parse_pass_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.parse_pass_stmt
  auto_total

@[step]
theorem type_alias_statement_total (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s : Parser) (pos b : Usize) (hg : Good toks s) :
    statement.type_alias_statement src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.type_alias_statement
  auto_total

@[step]
theorem atom_braced_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) :
    expression.atom_braced src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.atom_braced
  auto_total

@[step]
theorem atom_bracketed_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) :
    expression.atom_bracketed src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.atom_bracketed
  auto_total

@[step]
theorem atom_strings_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) :
    expression.atom_strings src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.atom_strings
  auto_total

@[step]
theorem repeat_compare_pair_loop_total (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s : Parser) (b : Usize) (pairs : expression.Comparisons) (hg : Good toks s)
    (hr : Room toks) (hq : PairsOk toks pairs) :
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
    (hr : Room toks) (hq : PairsOk toks pairs) :
    expression.repeat_compare_pair src s b pairs ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q, r = .Ok q → PairsOk toks q ∧ pairs.«end».val ≤ q.«end».val ⦄ := by
  unfold expression.repeat_compare_pair
  exact repeat_compare_pair_loop_total toks src s b pairs hg hr hq

end seedbed_python.parser
