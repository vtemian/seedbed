import Proofs.Parser.OptList
import Proofs.Parser.StringHelpers2
import Proofs.Parser.StringValues
import Proofs.Parser.TstringHelpers
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def HitPairN (toks : alloc.vec.Vec token.Token) (p : Nat) :
    core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId × alloc.vec.Vec tree.NodeId)))
      error.ParseError → Prop
  | .Ok (some hit) => p ≤ hit.«end».val ∧ hit.«end».val ≤ toks.val.length ∧
    hit.value.1.val.length + hit.value.2.val.length + p ≤ hit.«end».val + 1
  | .Ok none => True
  | .Err _ => True

def HitPair (toks : alloc.vec.Vec token.Token) (pos : Usize)
    (r : core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId × alloc.vec.Vec tree.NodeId)))
      error.ParseError) : Prop :=
  HitPairN toks pos.val r

theorem HitPair.shift {toks : alloc.vec.Vec token.Token} {pos i : Usize}
    {r : core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId × alloc.vec.Vec tree.NodeId))) error.ParseError}
    (h : HitPair toks i r) (hi : i.val = pos.val + 1) : HitPair toks pos r := by
  unfold HitPair at *
  rcases r with (_ | o) | e
  · trivial
  · obtain ⟨h1, h2, h3⟩ := h
    exact ⟨by scalar_tac, h2, by scalar_tac⟩
  · trivial

def HitKw (toks : alloc.vec.Vec token.Token) (pos : Usize) :
    core.result.Result (Option (Hit argument.KeywordGather)) error.ParseError → Prop
  | .Ok (some hit) => pos.val ≤ hit.«end».val ∧ hit.«end».val ≤ toks.val.length ∧
    hit.value.starred.val.length + hit.value.keywords.val.length + pos.val ≤ hit.«end».val + 1 ∧
    hit.value.«end» = hit.«end»
  | .Ok none => True
  | .Err _ => True

def KwSeqOk (toks : alloc.vec.Vec token.Token) (q : argument.KeywordGather) : Prop :=
  q.«end».val ≤ toks.val.length ∧
    q.starred.val.length + q.keywords.val.length ≤ q.«end».val + 1

@[step]
theorem add_keyword_item_spec (toks : alloc.vec.Vec token.Token) (s : Parser)
    (q : argument.KeywordGather) (item_pos : Usize) (value : tree.NodeId) (e : Usize)
    (hg : Good toks s) (hr : Room toks) (hq : KwSeqOk toks q) :
    argument.add_keyword_item s q item_pos value e ⦃ q' => q'.«end» = e ∧
      q'.starred.val.length + q'.keywords.val.length =
        q.starred.val.length + q.keywords.val.length + 1 ⦄ := by
  unfold argument.add_keyword_item
  unfold KwSeqOk at hq
  unfold Room at hr
  step*
  all_goals (simp_all; scalar_tac)

syntax "auto_hp" : tactic
macro_rules
  | `(tactic| auto_hp) => `(tactic| (step*; all_goals first
    | close_post
    | (rcases hit with ⟨⟨v1, v2⟩, e⟩; dsimp only; step*; all_goals (simp_all [unbranch, HitPair, HitPairN, SeqOk, Room, alloc.vec.Vec.deref]; try (refine ⟨by assumption, by grow_chain, ?_⟩; simp_all [HitPair, HitPairN, unbranch, alloc.vec.Vec.deref])); done)
    | exact ⟨by assumption, by assumption, HitPair.shift (by assumption) (by scalar_tac)⟩
    | (refine ⟨by assumption, by grow_chain, ?_⟩; first
      | (simp_all [unbranch, HitPair, HitPairN, HitKw, KwSeqOk, HitOk, HitEnd, SeqOk, Room, alloc.vec.Vec.deref]; done)
      | (simp_all [unbranch, HitPair, HitPairN, HitKw, KwSeqOk, HitOk, HitEnd, SeqOk, Room, alloc.vec.Vec.deref]; scalar_tac)
      | (simp_all [unbranch, HitPair, HitPairN, HitKw, KwSeqOk, HitOk, HitEnd, SeqOk, Room, alloc.vec.Vec.deref]; and_intros <;> scalar_tac))
    | (simp_all [unbranch, HitPair, HitPairN, HitKw, KwSeqOk, HitOk, HitEnd, SeqOk, Room, alloc.vec.Vec.deref]; done)
    | (simp_all [unbranch, HitPair, HitPairN, HitKw, KwSeqOk, HitOk, HitEnd, SeqOk, Room, alloc.vec.Vec.deref]; scalar_tac)
    | (simp_all [unbranch, HitPair, HitPairN, HitKw, KwSeqOk, HitOk, HitEnd, SeqOk, Room, alloc.vec.Vec.deref]; and_intros <;> scalar_tac)
    | (split <;> auto_hp)))

structure AllD (toks : alloc.vec.Vec token.Token) (b : Usize) : Prop where
  parse_star_expressions : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_star_expressions src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_star_expression : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_star_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_expression : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  conditional : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.conditional src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_named_expression : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_named_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_assignment_expression : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_assignment_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_disjunction : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_disjunction src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_conjunction : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_conjunction src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_inversion : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_inversion src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  unary : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (which : expression.Unary), Good toks s →
    pos.val ≤ toks.val.length → expression.unary src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_comparison : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_comparison src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_bitwise_or : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_bitwise_or src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_bitwise_xor : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_bitwise_xor src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_bitwise_and : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_bitwise_and src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_shift_expr : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_shift_expr src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_sum : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_sum src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_term : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_term src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_factor : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_factor src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_power : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_power src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_await_primary : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_await_primary src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_primary : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_primary src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_atom : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_atom src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_group : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_group src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_yield_expr : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_yield_expr src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_tuple : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_tuple src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_list : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_list src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_set : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_set src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_slices : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_slices src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_slice : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → display.parse_slice src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_dict : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_dict src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_double_starred_kvpairs : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → display.parse_double_starred_kvpairs src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  parse_double_starred_kvpair : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → display.parse_double_starred_kvpair src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  parse_kvpair : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → display.parse_kvpair src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  parse_star_named_expression : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_star_named_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_star_named_expressions : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_star_named_expressions src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄
  parse_genexp : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_genexp src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_listcomp : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_listcomp src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_setcomp : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_setcomp src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_dictcomp : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_dictcomp src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_for_if_clauses : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → comprehension.parse_for_if_clauses src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄
  parse_for_if_clause : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → comprehension.parse_for_if_clause src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_args : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → argument.parse_args src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitPair toks pos r ⦄
  parse_kwargs : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → argument.parse_kwargs src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitPair toks pos r ⦄
  parse_starred_expression : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → argument.parse_starred_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_kwarg_or_starred : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → argument.parse_kwarg_or_starred src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_kwarg_or_double_starred : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → argument.parse_kwarg_or_double_starred src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_arguments : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_arguments src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  parse_simple_stmt : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_simple_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_raise_stmt : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_raise_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_compare_op_bitwise_or_pair : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_compare_op_bitwise_or_pair src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  compare_pair : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (which : expression.Compare), Good toks s →
    pos.val ≤ toks.val.length → expression.compare_pair src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  parse_strings : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_strings src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_annotated_rhs : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_annotated_rhs src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_fstring : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_fstring src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_fstring_middle : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_fstring_middle src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_fstring_replacement_field : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_fstring_replacement_field src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_fstring_full_format_spec : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_fstring_full_format_spec src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_fstring_format_spec : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_fstring_format_spec src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_tstring : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_tstring src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_tstring_middle : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_tstring_middle src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_tstring_replacement_field : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_tstring_replacement_field src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_tstring_full_format_spec : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_tstring_full_format_spec src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_tstring_format_spec : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_tstring_format_spec src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_tstring_format_spec_replacement_field : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_tstring_format_spec_replacement_field src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄

@[step]
theorem parse_star_expressions_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_star_expressions src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_star_expressions src s pos hg hp

@[step]
theorem parse_star_expression_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_star_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_star_expression src s pos hg hp

@[step]
theorem parse_expression_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_expression src s pos hg hp

@[step]
theorem conditional_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.conditional src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.conditional src s pos hg hp

@[step]
theorem parse_named_expression_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_named_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_named_expression src s pos hg hp

@[step]
theorem parse_assignment_expression_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_assignment_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_assignment_expression src s pos hg hp

@[step]
theorem parse_disjunction_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_disjunction src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_disjunction src s pos hg hp

@[step]
theorem parse_conjunction_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_conjunction src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_conjunction src s pos hg hp

@[step]
theorem parse_inversion_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_inversion src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_inversion src s pos hg hp

@[step]
theorem unary_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize) (which : expression.Unary)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.unary src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.unary src s pos which hg hp

@[step]
theorem parse_comparison_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_comparison src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_comparison src s pos hg hp

@[step]
theorem parse_bitwise_or_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_bitwise_or src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_bitwise_or src s pos hg hp

@[step]
theorem parse_bitwise_xor_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_bitwise_xor src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_bitwise_xor src s pos hg hp

@[step]
theorem parse_bitwise_and_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_bitwise_and src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_bitwise_and src s pos hg hp

@[step]
theorem parse_shift_expr_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_shift_expr src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_shift_expr src s pos hg hp

@[step]
theorem parse_sum_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_sum src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_sum src s pos hg hp

@[step]
theorem parse_term_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_term src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_term src s pos hg hp

@[step]
theorem parse_factor_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_factor src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_factor src s pos hg hp

@[step]
theorem parse_power_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_power src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_power src s pos hg hp

@[step]
theorem parse_await_primary_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_await_primary src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_await_primary src s pos hg hp

@[step]
theorem parse_primary_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_primary src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_primary src s pos hg hp

@[step]
theorem parse_atom_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_atom src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_atom src s pos hg hp

@[step]
theorem parse_group_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_group src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_group src s pos hg hp

@[step]
theorem parse_yield_expr_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_yield_expr src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_yield_expr src s pos hg hp

@[step]
theorem parse_tuple_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_tuple src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_tuple src s pos hg hp

@[step]
theorem parse_list_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_list src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_list src s pos hg hp

@[step]
theorem parse_set_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_set src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_set src s pos hg hp

@[step]
theorem parse_slices_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_slices src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_slices src s pos hg hp

@[step]
theorem parse_slice_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    display.parse_slice src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_slice src s pos hg hp

@[step]
theorem parse_dict_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_dict src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_dict src s pos hg hp

@[step]
theorem parse_double_starred_kvpairs_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    display.parse_double_starred_kvpairs src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ :=
  hD.parse_double_starred_kvpairs src s pos hg hp

@[step]
theorem parse_double_starred_kvpair_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    display.parse_double_starred_kvpair src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ :=
  hD.parse_double_starred_kvpair src s pos hg hp

@[step]
theorem parse_kvpair_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    display.parse_kvpair src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ :=
  hD.parse_kvpair src s pos hg hp

@[step]
theorem parse_star_named_expression_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_star_named_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_star_named_expression src s pos hg hp

@[step]
theorem parse_star_named_expressions_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_star_named_expressions src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄ :=
  hD.parse_star_named_expressions src s pos hg hp

@[step]
theorem parse_genexp_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_genexp src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_genexp src s pos hg hp

@[step]
theorem parse_listcomp_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_listcomp src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_listcomp src s pos hg hp

@[step]
theorem parse_setcomp_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_setcomp src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_setcomp src s pos hg hp

@[step]
theorem parse_dictcomp_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_dictcomp src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_dictcomp src s pos hg hp

@[step]
theorem parse_for_if_clauses_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    comprehension.parse_for_if_clauses src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄ :=
  hD.parse_for_if_clauses src s pos hg hp

@[step]
theorem parse_for_if_clause_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    comprehension.parse_for_if_clause src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_for_if_clause src s pos hg hp

@[step]
theorem parse_strings_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    string.parse_strings src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_strings src s pos hg hp

@[step]
theorem parse_annotated_rhs_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    statement.parse_annotated_rhs src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_annotated_rhs src s pos hg hp

@[step]
theorem parse_fstring_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    string.parse_fstring src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_fstring src s pos hg hp

@[step]
theorem parse_fstring_middle_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    string.parse_fstring_middle src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_fstring_middle src s pos hg hp

@[step]
theorem parse_fstring_replacement_field_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    string.parse_fstring_replacement_field src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_fstring_replacement_field src s pos hg hp

@[step]
theorem parse_fstring_full_format_spec_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    string.parse_fstring_full_format_spec src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_fstring_full_format_spec src s pos hg hp

@[step]
theorem parse_fstring_format_spec_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    string.parse_fstring_format_spec src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_fstring_format_spec src s pos hg hp

@[step]
theorem parse_tstring_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    string.parse_tstring src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_tstring src s pos hg hp

@[step]
theorem parse_tstring_middle_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    string.parse_tstring_middle src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_tstring_middle src s pos hg hp

@[step]
theorem parse_tstring_replacement_field_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    string.parse_tstring_replacement_field src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_tstring_replacement_field src s pos hg hp

@[step]
theorem parse_tstring_full_format_spec_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    string.parse_tstring_full_format_spec src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_tstring_full_format_spec src s pos hg hp

@[step]
theorem parse_tstring_format_spec_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    string.parse_tstring_format_spec src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_tstring_format_spec src s pos hg hp

@[step]
theorem parse_tstring_format_spec_replacement_field_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    string.parse_tstring_format_spec_replacement_field src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_tstring_format_spec_replacement_field src s pos hg hp

@[step]
theorem parse_args_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    argument.parse_args src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitPair toks pos r ⦄ :=
  hD.parse_args src s pos hg hp

@[step]
theorem parse_kwargs_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    argument.parse_kwargs src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitPair toks pos r ⦄ :=
  hD.parse_kwargs src s pos hg hp

@[step]
theorem parse_starred_expression_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    argument.parse_starred_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_starred_expression src s pos hg hp

@[step]
theorem parse_kwarg_or_starred_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    argument.parse_kwarg_or_starred src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_kwarg_or_starred src s pos hg hp

@[step]
theorem parse_kwarg_or_double_starred_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    argument.parse_kwarg_or_double_starred src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_kwarg_or_double_starred src s pos hg hp

@[step]
theorem parse_arguments_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_arguments src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ :=
  hD.parse_arguments src s pos hg hp

@[step]
theorem parse_simple_stmt_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    statement.parse_simple_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_simple_stmt src s pos hg hp

@[step]
theorem parse_raise_stmt_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    statement.parse_raise_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_raise_stmt src s pos hg hp

@[step]
theorem parse_compare_op_bitwise_or_pair_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_compare_op_bitwise_or_pair src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ :=
  hD.parse_compare_op_bitwise_or_pair src s pos hg hp

@[step]
theorem compare_pair_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize) (which : expression.Compare)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.compare_pair src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ :=
  hD.compare_pair src s pos which hg hp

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
theorem star_expressions_single_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.star_expressions_single src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.star_expressions_single
  auto_total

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
  auto_total

@[step]
theorem binary_left_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize) (which : expression.Binary)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.binary_left src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.binary_left
  cases which <;> auto_total

@[step]
theorem binary_right_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize) (which : expression.Binary)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.binary_right src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.binary_right
  cases which <;> auto_total

@[step]
theorem power_operator_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.power_operator src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.power_operator
  auto_total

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
  unfold expression.call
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
      ∀ v, r = .Ok v → pos.val ≤ v.2.val ∧ v.2.val ≤ toks.val.length ⦄ := by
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
theorem slice_range_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    display.slice_range src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold display.slice_range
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
  unfold expression.expression_raw
  auto_total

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
theorem binary_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize) (which : expression.Binary)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.binary src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.binary
  cases which <;> auto_total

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
  unfold expression.bitwise_or_raw
  auto_total

@[step]
theorem bitwise_xor_raw_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.bitwise_xor_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.bitwise_xor_raw
  auto_total

@[step]
theorem bitwise_and_raw_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.bitwise_and_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.bitwise_and_raw
  auto_total

@[step]
theorem shift_expr_raw_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.shift_expr_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.shift_expr_raw
  auto_total

@[step]
theorem sum_raw_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.sum_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.sum_raw
  auto_total

@[step]
theorem term_raw_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.term_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.term_raw
  auto_total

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
  cases op <;> auto_total

@[step]
theorem star_expressions_tuple_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.star_expressions_tuple src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.star_expressions_tuple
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
theorem memoized_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize) (rule : Memoized)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    memoized src s pos b rule ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold memoized
  cases rule <;> auto_total

@[step]
theorem grow_loop_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (rule : Memoized) (best : Memo) (best_end : Usize) (hg : Good toks s) (hD : AllD toks b)
    (hr : Room toks) (hp : pos.val ≤ toks.val.length)
    (hbest : MemoFits toks.val.length s.arena.nodes.val.length pos.val best) :
    grow_loop src s pos b rule best best_end ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold grow_loop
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

theorem conditional_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.conditional src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.conditional
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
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

theorem parse_bitwise_or_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_bitwise_or src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_bitwise_or
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_bitwise_xor_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_bitwise_xor src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_bitwise_xor
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_bitwise_and_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_bitwise_and src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_bitwise_and
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_shift_expr_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_shift_expr src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_shift_expr
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_sum_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_sum src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_sum
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_term_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_term src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_term
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_factor_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_factor src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_factor
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_power_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_power src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_power
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_await_primary_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_await_primary src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_await_primary
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_primary_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_primary src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_primary
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_atom_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_atom src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_atom
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_group_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    expression.parse_group src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_group
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_yield_expr_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_yield_expr src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_yield_expr
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_tuple_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    expression.parse_tuple src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_tuple
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_list_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    expression.parse_list src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_list
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_set_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    expression.parse_set src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_set
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_slices_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_slices src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_slices
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_slice_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    display.parse_slice src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold display.parse_slice
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_star_named_expression_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_star_named_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_star_named_expression
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_star_named_expressions_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_star_named_expressions src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄ := by
  unfold expression.parse_star_named_expressions
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_list
  | Err e => auto_list

theorem parse_simple_stmt_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    statement.parse_simple_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.parse_simple_stmt
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_raise_stmt_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    statement.parse_raise_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.parse_raise_stmt
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem compare_pair_total (toks : alloc.vec.Vec token.Token) (b : Usize) (_hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (which : expression.Compare) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.compare_pair src s pos b which ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold expression.compare_pair
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    step as ⟨cf, hcf⟩
    cases cf with
    | Continue d =>
      obtain rfl : v = d := by simpa [unbranch] using hcf
      have ih' : ∀ b' : Usize, b'.val < v.val → AllD toks b' :=
        fun b' h => ih b' (by have := hr0 v rfl; scalar_tac)
      clear hcf hr0
      step as ⟨tk⟩
      step with at_spec toks s pos tk hg as ⟨c, hc⟩
      by_cases hb : c = true
      · have hlt := hc hb
        auto_total
      · auto_total
    | Break e => auto_total
  | Err e => auto_total

theorem parse_eq_bitwise_or_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (hr : Room toks) (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_eq_bitwise_or src s pos b ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold expression.parse_eq_bitwise_or
  exact compare_pair_total toks b hr ih src s pos _ hg hp

theorem parse_noteq_bitwise_or_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (hr : Room toks) (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_noteq_bitwise_or src s pos b ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold expression.parse_noteq_bitwise_or
  exact compare_pair_total toks b hr ih src s pos _ hg hp

theorem parse_lte_bitwise_or_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (hr : Room toks) (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_lte_bitwise_or src s pos b ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold expression.parse_lte_bitwise_or
  exact compare_pair_total toks b hr ih src s pos _ hg hp

theorem parse_lt_bitwise_or_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (hr : Room toks) (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_lt_bitwise_or src s pos b ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold expression.parse_lt_bitwise_or
  exact compare_pair_total toks b hr ih src s pos _ hg hp

theorem parse_gte_bitwise_or_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (hr : Room toks) (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_gte_bitwise_or src s pos b ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold expression.parse_gte_bitwise_or
  exact compare_pair_total toks b hr ih src s pos _ hg hp

theorem parse_gt_bitwise_or_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (hr : Room toks) (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_gt_bitwise_or src s pos b ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold expression.parse_gt_bitwise_or
  exact compare_pair_total toks b hr ih src s pos _ hg hp

theorem parse_notin_bitwise_or_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (hr : Room toks) (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_notin_bitwise_or src s pos b ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold expression.parse_notin_bitwise_or
  exact compare_pair_total toks b hr ih src s pos _ hg hp

theorem parse_in_bitwise_or_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (hr : Room toks) (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_in_bitwise_or src s pos b ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold expression.parse_in_bitwise_or
  exact compare_pair_total toks b hr ih src s pos _ hg hp

theorem parse_isnot_bitwise_or_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (hr : Room toks) (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_isnot_bitwise_or src s pos b ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold expression.parse_isnot_bitwise_or
  exact compare_pair_total toks b hr ih src s pos _ hg hp

theorem parse_is_bitwise_or_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (hr : Room toks) (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_is_bitwise_or src s pos b ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold expression.parse_is_bitwise_or
  exact compare_pair_total toks b hr ih src s pos _ hg hp

attribute [step] parse_eq_bitwise_or_total parse_noteq_bitwise_or_total parse_lte_bitwise_or_total parse_lt_bitwise_or_total parse_gte_bitwise_or_total parse_gt_bitwise_or_total parse_notin_bitwise_or_total parse_in_bitwise_or_total parse_isnot_bitwise_or_total parse_is_bitwise_or_total

theorem parse_compare_op_bitwise_or_pair_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_compare_op_bitwise_or_pair src s pos b ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold expression.parse_compare_op_bitwise_or_pair
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    have ih' : ∀ b' : Usize, b'.val < v.val → AllD toks b' :=
      fun b' h => ih b' (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

@[step]
theorem repeat_for_if_clause_loop_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser)
    (q : Sequence) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hq : SeqOk toks q) :
    comprehension.repeat_for_if_clause_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold comprehension.repeat_for_if_clause_loop
  auto_total
termination_by Usize.max - q.«end».val
decreasing_by scalar_decr_tac

@[step]
theorem repeat_for_if_clause_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser)
    (q : Sequence) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hq : SeqOk toks q) :
    comprehension.repeat_for_if_clause src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold comprehension.repeat_for_if_clause
  auto_total

@[step]
theorem repeat_if_condition_loop_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser)
    (q : Sequence) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hq : SeqOk toks q) :
    comprehension.repeat_if_condition_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold comprehension.repeat_if_condition_loop
  auto_total
termination_by Usize.max - q.«end».val
decreasing_by scalar_decr_tac

@[step]
theorem repeat_if_condition_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser)
    (q : Sequence) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hq : SeqOk toks q) :
    comprehension.repeat_if_condition src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold comprehension.repeat_if_condition
  auto_total

@[step]
theorem genexp_element_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    expression.genexp_element src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.genexp_element
  auto_total

@[step]
theorem clause_after_for_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (is_async : U32) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    comprehension.clause_after_for src s pos b is_async ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold comprehension.clause_after_for
  auto_total

@[step]
theorem named_keyword_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    argument.named_keyword src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold argument.named_keyword
  auto_total

@[step]
theorem keyword_item_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (which : argument.KeywordItem) (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    argument.keyword_item src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold argument.keyword_item
  cases which <;> auto_total

@[step]
theorem comma_keyword_item_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (which : argument.KeywordItem) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (_hp : pos.val ≤ toks.val.length) :
    argument.comma_keyword_item src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold argument.comma_keyword_item
  auto_total

@[step]
theorem trailing_keywords_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (_hp : pos.val ≤ toks.val.length) :
    argument.trailing_keywords src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitPairN toks (pos.val + 1) r ⦄ := by
  unfold argument.trailing_keywords
  auto_hp

@[step]
theorem repeat_keywords_loop_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser)
    (which : argument.KeywordItem) (q : argument.KeywordGather) (hg : Good toks s) (hD : AllD toks b)
    (hr : Room toks) (hq : KwSeqOk toks q) :
    argument.repeat_keywords_loop src s b which q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → KwSeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧
        q'.starred.val.length + q'.keywords.val.length + q.«end».val ≤
          q'.«end».val + (q.starred.val.length + q.keywords.val.length) ⦄ := by
  unfold argument.repeat_keywords_loop
  step*
  all_goals first
    | close_post
    | (simp_all [unbranch, KwSeqOk, HitOk, Room]; done)
    | (simp_all [unbranch, KwSeqOk, HitOk, Room]; scalar_tac)
termination_by Usize.max - q.«end».val
decreasing_by scalar_decr_tac

@[step]
theorem repeat_keywords_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser)
    (which : argument.KeywordItem) (q : argument.KeywordGather) (hg : Good toks s) (hD : AllD toks b)
    (hr : Room toks) (hq : KwSeqOk toks q) :
    argument.repeat_keywords src s b which q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → KwSeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧
        q'.starred.val.length + q'.keywords.val.length + q.«end».val ≤
          q'.«end».val + (q.starred.val.length + q.keywords.val.length) ⦄ := by
  unfold argument.repeat_keywords
  exact repeat_keywords_loop_total toks b src s which q hg hD hr hq

@[step]
theorem keyword_gather_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (which : argument.KeywordItem) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    argument.keyword_gather src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitKw toks pos r ⦄ := by
  unfold argument.keyword_gather
  step*
  all_goals first
    | close_post
    | (refine ⟨by assumption, by grow_chain, ?_⟩; first
      | (simp_all [unbranch, HitKw, KwSeqOk, HitOk, Room]; scalar_tac)
      | simp_all [unbranch, HitKw, KwSeqOk, HitOk, Room])
    | (simp_all [unbranch, KwSeqOk, HitOk, Room])

@[step]
theorem keywords_only_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (which : argument.KeywordItem) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    argument.keywords_only src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitPair toks pos r ⦄ := by
  unfold argument.keywords_only
  auto_hp

theorem double_starred_after_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (first : Hit argument.KeywordGather) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks)
    (_h1 : pos.val ≤ first.«end».val) (_h2 : first.«end».val ≤ toks.val.length)
    (h3 : first.value.starred.val.length + first.value.keywords.val.length + pos.val ≤ first.«end».val + 1) :
    argument.double_starred_after src s b first ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitPair toks pos r ⦄ := by
  unfold argument.double_starred_after
  auto_hp

@[step]
theorem starred_then_double_starred_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    argument.starred_then_double_starred src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitPair toks pos r ⦄ := by
  unfold argument.starred_then_double_starred
  step as ⟨r, s1, g1, g2, g3⟩
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch]
    auto_hp
  | Ok v =>
    cases v with
    | none =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch]
      auto_hp
    | some first =>
      obtain ⟨g4, g5, g6, g7⟩ := g3
      simp only [core.result.Result.Insts.CoreOpsTry.branch]
      step with double_starred_after_total toks b src s1 pos first g1 hD hr g4 g5 g6 as ⟨r2, s2, h1, h2, h3⟩
      auto_hp

@[step]
theorem positional_arguments_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    argument.positional_arguments src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitPair toks pos r ⦄ := by
  unfold argument.positional_arguments
  step*
  all_goals try close_post
  all_goals try (rcases hit with ⟨⟨v1, v2⟩, e⟩)
  all_goals try dsimp only
  all_goals try step*
  all_goals first
    | (simp_all [unbranch, HitPair, HitPairN, HitOk, SeqOk, Room, alloc.vec.Vec.deref]; done)
    | (refine ⟨by assumption, by grow_chain, ?_⟩; simp_all [unbranch, HitPair, HitPairN, HitOk, SeqOk, Room, alloc.vec.Vec.deref]; done)
    | (simp_all [unbranch, HitPair, HitPairN, HitOk, SeqOk, Room, alloc.vec.Vec.deref]; scalar_tac)
    | (refine ⟨by assumption, by grow_chain, ?_⟩; simp_all [unbranch, HitPair, HitPairN, HitOk, SeqOk, Room, alloc.vec.Vec.deref]; scalar_tac)

theorem parse_dict_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    expression.parse_dict src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_dict
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_kv
  | Err e => auto_total

theorem parse_double_starred_kvpairs_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    display.parse_double_starred_kvpairs src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold display.parse_double_starred_kvpairs
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_kv
  | Err e => auto_total

theorem parse_double_starred_kvpair_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    display.parse_double_starred_kvpair src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold display.parse_double_starred_kvpair
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_kv
  | Err e => auto_total

theorem parse_kvpair_total (toks : alloc.vec.Vec token.Token) (b : Usize) (_hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    display.parse_kvpair src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold display.parse_kvpair
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_kv
  | Err e => auto_total

theorem parse_genexp_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    expression.parse_genexp src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_genexp
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_listcomp_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    expression.parse_listcomp src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_listcomp
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_setcomp_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    expression.parse_setcomp src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_setcomp
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_dictcomp_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    expression.parse_dictcomp src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_dictcomp
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_kv
  | Err e => auto_total

theorem parse_for_if_clauses_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    comprehension.parse_for_if_clauses src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄ := by
  unfold comprehension.parse_for_if_clauses
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    step as ⟨cf, hcf⟩
    cases cf with
    | Continue w =>
      have hw : w = v := by simp_all [unbranch]
      subst hw
      simp only []
      step with repeat_for_if_clause_total toks w src s ⟨alloc.vec.Vec.new tree.NodeId, pos⟩ hg hD hr
        (by unfold SeqOk; exact ⟨hp, Nat.zero_le _⟩) as ⟨r1, s1, g1, g2, g3⟩
      clear hD ih hr0 hcf
      auto_list
    | Break e => auto_list
  | Err e => auto_list

theorem parse_for_if_clause_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    comprehension.parse_for_if_clause src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold comprehension.parse_for_if_clause
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_strings_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    string.parse_strings src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold string.parse_strings
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_annotated_rhs_total (toks : alloc.vec.Vec token.Token) (b : Usize) (_hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    statement.parse_annotated_rhs src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.parse_annotated_rhs
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_fstring_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    string.parse_fstring src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold string.parse_fstring
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_fstring_middle_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    string.parse_fstring_middle src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold string.parse_fstring_middle
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_fstring_replacement_field_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    string.parse_fstring_replacement_field src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold string.parse_fstring_replacement_field
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_fstring_full_format_spec_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    string.parse_fstring_full_format_spec src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold string.parse_fstring_full_format_spec
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    step*
    all_goals first
      | close_post
      | close_side
      | (simp_all [unbranch, SeqOk, HitOk, Room, alloc.vec.Vec.new]; first | scalar_tac | exact ⟨by grow_chain, by scalar_tac⟩)
  | Err e => auto_total

theorem parse_fstring_format_spec_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    string.parse_fstring_format_spec src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold string.parse_fstring_format_spec
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_tstring_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    string.parse_tstring src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold string.parse_tstring
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_tstring_middle_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    string.parse_tstring_middle src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold string.parse_tstring_middle
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_tstring_replacement_field_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    string.parse_tstring_replacement_field src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold string.parse_tstring_replacement_field
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_tstring_full_format_spec_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    string.parse_tstring_full_format_spec src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold string.parse_tstring_full_format_spec
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    step*
    all_goals first
      | close_post
      | close_side
      | (simp_all [unbranch, SeqOk, HitOk, Room, alloc.vec.Vec.new]; first | scalar_tac | exact ⟨by grow_chain, by scalar_tac⟩)
  | Err e => auto_total

theorem parse_tstring_format_spec_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    string.parse_tstring_format_spec src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold string.parse_tstring_format_spec
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_tstring_format_spec_replacement_field_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    string.parse_tstring_format_spec_replacement_field src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold string.parse_tstring_format_spec_replacement_field
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_args_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    argument.parse_args src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitPair toks pos r ⦄ := by
  unfold argument.parse_args
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_hp
  | Err e => auto_hp

theorem parse_kwargs_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    argument.parse_kwargs src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitPair toks pos r ⦄ := by
  unfold argument.parse_kwargs
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_hp
  | Err e => auto_hp

theorem parse_starred_expression_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    argument.parse_starred_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold argument.parse_starred_expression
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_kwarg_or_starred_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    argument.parse_kwarg_or_starred src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold argument.parse_kwarg_or_starred
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_kwarg_or_double_starred_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    argument.parse_kwarg_or_double_starred src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold argument.parse_kwarg_or_double_starred
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_arguments_total (toks : alloc.vec.Vec token.Token) (b : Usize) (_hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_arguments src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold expression.parse_arguments
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_hp
  | Err e => auto_hp

theorem allD (toks : alloc.vec.Vec token.Token) (hr : Room toks) : ∀ n (b : Usize), b.val = n → AllD toks b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b hb
    have ih' : ∀ b' : Usize, b'.val < b.val → AllD toks b' := fun b' h => ih b'.val (hb ▸ h) b' rfl
    exact {
      parse_star_expressions := parse_star_expressions_total toks b hr ih',
      parse_star_expression := parse_star_expression_total toks b hr ih',
      parse_expression := parse_expression_total toks b hr ih',
      conditional := conditional_total toks b hr ih',
      parse_named_expression := parse_named_expression_total toks b hr ih',
      parse_assignment_expression := parse_assignment_expression_total toks b hr ih',
      parse_disjunction := parse_disjunction_total toks b hr ih',
      parse_conjunction := parse_conjunction_total toks b hr ih',
      parse_inversion := parse_inversion_total toks b hr ih',
      unary := unary_total toks b hr ih',
      parse_comparison := parse_comparison_total toks b hr ih',
      parse_bitwise_or := parse_bitwise_or_total toks b hr ih',
      parse_bitwise_xor := parse_bitwise_xor_total toks b hr ih',
      parse_bitwise_and := parse_bitwise_and_total toks b hr ih',
      parse_shift_expr := parse_shift_expr_total toks b hr ih',
      parse_sum := parse_sum_total toks b hr ih',
      parse_term := parse_term_total toks b hr ih',
      parse_factor := parse_factor_total toks b hr ih',
      parse_power := parse_power_total toks b hr ih',
      parse_await_primary := parse_await_primary_total toks b hr ih',
      parse_primary := parse_primary_total toks b hr ih',
      parse_atom := parse_atom_total toks b hr ih',
      parse_group := parse_group_total toks b hr ih',
      parse_yield_expr := parse_yield_expr_total toks b hr ih',
      parse_tuple := parse_tuple_total toks b hr ih',
      parse_list := parse_list_total toks b hr ih',
      parse_set := parse_set_total toks b hr ih',
      parse_slices := parse_slices_total toks b hr ih',
      parse_slice := parse_slice_total toks b hr ih',
      parse_dict := parse_dict_total toks b hr ih',
      parse_double_starred_kvpairs := parse_double_starred_kvpairs_total toks b hr ih',
      parse_double_starred_kvpair := parse_double_starred_kvpair_total toks b hr ih',
      parse_kvpair := parse_kvpair_total toks b hr ih',
      parse_star_named_expression := parse_star_named_expression_total toks b hr ih',
      parse_star_named_expressions := parse_star_named_expressions_total toks b hr ih',
      parse_genexp := parse_genexp_total toks b hr ih',
      parse_listcomp := parse_listcomp_total toks b hr ih',
      parse_setcomp := parse_setcomp_total toks b hr ih',
      parse_dictcomp := parse_dictcomp_total toks b hr ih',
      parse_for_if_clauses := parse_for_if_clauses_total toks b hr ih',
      parse_for_if_clause := parse_for_if_clause_total toks b hr ih',
      parse_args := parse_args_total toks b hr ih',
      parse_kwargs := parse_kwargs_total toks b hr ih',
      parse_starred_expression := parse_starred_expression_total toks b hr ih',
      parse_kwarg_or_starred := parse_kwarg_or_starred_total toks b hr ih',
      parse_kwarg_or_double_starred := parse_kwarg_or_double_starred_total toks b hr ih',
      parse_arguments := parse_arguments_total toks b hr ih',
      parse_simple_stmt := parse_simple_stmt_total toks b hr ih',
      parse_raise_stmt := parse_raise_stmt_total toks b hr ih',
      parse_compare_op_bitwise_or_pair := parse_compare_op_bitwise_or_pair_total toks b hr ih',
      compare_pair := fun src s pos which hg hp => compare_pair_total toks b hr ih' src s pos which hg hp,
      parse_strings := parse_strings_total toks b hr ih',
      parse_annotated_rhs := parse_annotated_rhs_total toks b hr ih',
      parse_fstring := parse_fstring_total toks b hr ih',
      parse_fstring_middle := parse_fstring_middle_total toks b hr ih',
      parse_fstring_replacement_field := parse_fstring_replacement_field_total toks b hr ih',
      parse_fstring_full_format_spec := parse_fstring_full_format_spec_total toks b hr ih',
      parse_fstring_format_spec := parse_fstring_format_spec_total toks b hr ih',
      parse_tstring := parse_tstring_total toks b hr ih',
      parse_tstring_middle := parse_tstring_middle_total toks b hr ih',
      parse_tstring_replacement_field := parse_tstring_replacement_field_total toks b hr ih',
      parse_tstring_full_format_spec := parse_tstring_full_format_spec_total toks b hr ih',
      parse_tstring_format_spec := parse_tstring_format_spec_total toks b hr ih',
      parse_tstring_format_spec_replacement_field := parse_tstring_format_spec_replacement_field_total toks b hr ih' }

structure Returns (toks : alloc.vec.Vec token.Token) (b : Usize) : Prop where
  parse_star_expressions : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_star_expressions src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_star_expression : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_star_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_expression : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  conditional : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.conditional src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_named_expression : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_named_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_assignment_expression : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_assignment_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_disjunction : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_disjunction src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_conjunction : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_conjunction src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_inversion : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_inversion src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  unary : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (which : expression.Unary), Good toks s →
    pos.val ≤ toks.val.length → expression.unary src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_comparison : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_comparison src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_bitwise_or : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_bitwise_or src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_bitwise_xor : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_bitwise_xor src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_bitwise_and : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_bitwise_and src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_shift_expr : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_shift_expr src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_sum : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_sum src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_term : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_term src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_factor : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_factor src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_power : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_power src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_await_primary : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_await_primary src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_primary : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_primary src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_atom : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_atom src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_group : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_group src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_yield_expr : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_yield_expr src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_tuple : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_tuple src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_list : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_list src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_set : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_set src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_slices : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_slices src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_slice : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → display.parse_slice src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_dict : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_dict src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_double_starred_kvpairs : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → display.parse_double_starred_kvpairs src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  parse_double_starred_kvpair : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → display.parse_double_starred_kvpair src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  parse_kvpair : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → display.parse_kvpair src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  parse_star_named_expression : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_star_named_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_star_named_expressions : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_star_named_expressions src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄
  parse_genexp : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_genexp src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_listcomp : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_listcomp src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_setcomp : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_setcomp src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_dictcomp : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_dictcomp src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_for_if_clauses : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → comprehension.parse_for_if_clauses src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄
  parse_for_if_clause : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → comprehension.parse_for_if_clause src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_args : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → argument.parse_args src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitPair toks pos r ⦄
  parse_kwargs : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → argument.parse_kwargs src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitPair toks pos r ⦄
  parse_starred_expression : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → argument.parse_starred_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_kwarg_or_starred : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → argument.parse_kwarg_or_starred src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_kwarg_or_double_starred : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → argument.parse_kwarg_or_double_starred src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_arguments : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_arguments src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  parse_simple_stmt : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_simple_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_raise_stmt : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_raise_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_compare_op_bitwise_or_pair : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_compare_op_bitwise_or_pair src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  compare_pair : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (which : expression.Compare), Good toks s →
    pos.val ≤ toks.val.length → expression.compare_pair src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  star_expressions_single : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.star_expressions_single src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  starred : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.starred src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  expression_without_walrus : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.expression_without_walrus src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  bool_operand : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (op : tree.BoolOperator), Good toks s →
    pos.val ≤ toks.val.length → expression.bool_operand src s pos b op ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  compare : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.compare src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  binary_left : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (which : expression.Binary), Good toks s →
    pos.val ≤ toks.val.length → expression.binary_left src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  binary_right : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (which : expression.Binary), Good toks s →
    pos.val ≤ toks.val.length → expression.binary_right src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  power_operator : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.power_operator src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  awaited : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.awaited src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  «attribute» : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.attribute src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  call_with_generator : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.call_with_generator src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  call : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.call src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  subscript : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.subscript src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  atom_parenthesized : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.atom_parenthesized src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  group_inner : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.group_inner src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  yield_from : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.yield_from src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  yield_value : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.yield_value src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  expression_statement : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.expression_statement src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  keyword_statement : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (which : statement.KeywordStatement), Good toks s →
    pos.val ≤ toks.val.length → statement.keyword_statement src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  raise_cause : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.raise_cause src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  separated_item : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (which : Separated), Good toks s →
    pos.val ≤ toks.val.length → separated_item src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  expression_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.expression_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  inversion_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.inversion_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  factor_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.factor_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  binary : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (which : expression.Binary), Good toks s →
    pos.val ≤ toks.val.length → expression.binary src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  genexp_element : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.genexp_element src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  clause_after_for : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (is_async : U32), Good toks s →
    pos.val ≤ toks.val.length → comprehension.clause_after_for src s pos b is_async ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  repeat_for_if_clause_loop : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    comprehension.repeat_for_if_clause_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  repeat_for_if_clause : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    comprehension.repeat_for_if_clause src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  repeat_if_condition_loop : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    comprehension.repeat_if_condition_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  repeat_if_condition : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    comprehension.repeat_if_condition src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  argument_item : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → argument.argument_item src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  named_or_plain_expression : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → argument.named_or_plain_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  trailing_keywords : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → argument.trailing_keywords src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitPairN toks (pos.val + 1) r ⦄
  positional_arguments : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → argument.positional_arguments src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitPair toks pos r ⦄
  keywords_only : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (which : argument.KeywordItem), Good toks s →
    pos.val ≤ toks.val.length → argument.keywords_only src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitPair toks pos r ⦄
  starred_then_double_starred : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → argument.starred_then_double_starred src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitPair toks pos r ⦄
  double_starred_after : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (first : Hit argument.KeywordGather), Good toks s →
    pos.val ≤ first.«end».val → first.«end».val ≤ toks.val.length →
    first.value.starred.val.length + first.value.keywords.val.length + pos.val ≤ first.«end».val + 1 →
    argument.double_starred_after src s b first ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitPair toks pos r ⦄
  keyword_gather : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (which : argument.KeywordItem), Good toks s →
    pos.val ≤ toks.val.length → argument.keyword_gather src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitKw toks pos r ⦄
  keyword_item : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (which : argument.KeywordItem), Good toks s →
    pos.val ≤ toks.val.length → argument.keyword_item src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  named_keyword : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → argument.named_keyword src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  repeat_keywords_loop : ∀ (src : Slice U8) (s : Parser) (which : argument.KeywordItem) (q : argument.KeywordGather), Good toks s → KwSeqOk toks q →
    argument.repeat_keywords_loop src s b which q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → KwSeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.starred.val.length + q'.keywords.val.length + q.«end».val ≤ q'.«end».val + (q.starred.val.length + q.keywords.val.length) ⦄
  repeat_keywords : ∀ (src : Slice U8) (s : Parser) (which : argument.KeywordItem) (q : argument.KeywordGather), Good toks s → KwSeqOk toks q →
    argument.repeat_keywords src s b which q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → KwSeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.starred.val.length + q'.keywords.val.length + q.«end».val ≤ q'.«end».val + (q.starred.val.length + q.keywords.val.length) ⦄
  repeat_separated_loop : ∀ (src : Slice U8) (s : Parser) (which : Separated) (q : Sequence), Good toks s → SeqOk toks q →
    repeat_separated_loop src s b which q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  keyword_statements : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.keyword_statements src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  raise_with_exception : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.raise_with_exception src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  star_expression_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.star_expression_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  await_primary_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.await_primary_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  primary_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.primary_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  repeat_separated : ∀ (src : Slice U8) (s : Parser) (which : Separated) (q : Sequence), Good toks s → SeqOk toks q →
    repeat_separated src s b which q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  bitwise_or_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.bitwise_or_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  bitwise_xor_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.bitwise_xor_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  bitwise_and_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.bitwise_and_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  shift_expr_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.shift_expr_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  sum_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.sum_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  term_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.term_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  simple_stmt_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.simple_stmt_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  bool_op : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (op : tree.BoolOperator), Good toks s →
    pos.val ≤ toks.val.length → expression.bool_op src s pos b op ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  star_expressions_tuple : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.star_expressions_tuple src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  disjunction_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.disjunction_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  conjunction_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.conjunction_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  memo_dispatch : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (rule : Memoized), Good toks s →
    pos.val ≤ toks.val.length → memo_dispatch src s pos b rule ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  memoized : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (rule : Memoized), Good toks s →
    pos.val ≤ toks.val.length → memoized src s pos b rule ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  grow_loop : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (rule : Memoized) (best : Memo)
    (best_end : Usize), Good toks s → pos.val ≤ toks.val.length →
    MemoFits toks.val.length s.arena.nodes.val.length pos.val best →
    grow_loop src s pos b rule best best_end ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  grow : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (rule : Memoized), Good toks s →
    pos.val ≤ toks.val.length → grow src s pos b rule ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  left_recursive : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (rule : Memoized), Good toks s →
    pos.val ≤ toks.val.length → left_recursive src s pos b rule ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_strings : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_strings src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_annotated_rhs : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_annotated_rhs src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_fstring : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_fstring src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_fstring_middle : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_fstring_middle src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_fstring_replacement_field : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_fstring_replacement_field src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_fstring_full_format_spec : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_fstring_full_format_spec src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_fstring_format_spec : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_fstring_format_spec src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_tstring : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_tstring src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_tstring_middle : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_tstring_middle src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_tstring_replacement_field : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_tstring_replacement_field src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_tstring_full_format_spec : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_tstring_full_format_spec src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_tstring_format_spec : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_tstring_format_spec src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_tstring_format_spec_replacement_field : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_tstring_format_spec_replacement_field src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  string_part : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.string_part src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  atom_strings : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.atom_strings src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  strings_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.strings_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  repeat_fstring_middle_loop : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    string.repeat_fstring_middle_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  repeat_fstring_middle : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    string.repeat_fstring_middle src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  repeat_format_spec_loop : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    string.repeat_format_spec_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  repeat_format_spec : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    string.repeat_format_spec src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  repeat_string_part_loop : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q → NodesIn s q.items.val →
    string.repeat_string_part_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → PartsPost toks s' q q' ⦄
  repeat_string_part : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q → NodesIn s q.items.val →
    string.repeat_string_part src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → PartsPost toks s' q q' ⦄
  repeat_tstring_middle_loop : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    string.repeat_tstring_middle_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  repeat_tstring_middle : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    string.repeat_tstring_middle src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  repeat_tstring_format_spec_loop : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    string.repeat_tstring_format_spec_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  repeat_tstring_format_spec : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    string.repeat_tstring_format_spec src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  repeat_tstring_loop : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    string.repeat_tstring_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  repeat_tstring : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    string.repeat_tstring src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  tstring_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.tstring_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  template_strings : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.template_strings src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄

theorem parse_total (toks : alloc.vec.Vec token.Token) (hr : Room toks) (b : Usize) : Returns toks b := by
  have hD := allD toks hr b.val b rfl
  exact {
    parse_star_expressions := hD.parse_star_expressions,
    parse_star_expression := hD.parse_star_expression,
    parse_expression := hD.parse_expression,
    conditional := hD.conditional,
    parse_named_expression := hD.parse_named_expression,
    parse_assignment_expression := hD.parse_assignment_expression,
    parse_disjunction := hD.parse_disjunction,
    parse_conjunction := hD.parse_conjunction,
    parse_inversion := hD.parse_inversion,
    unary := hD.unary,
    parse_comparison := hD.parse_comparison,
    parse_bitwise_or := hD.parse_bitwise_or,
    parse_bitwise_xor := hD.parse_bitwise_xor,
    parse_bitwise_and := hD.parse_bitwise_and,
    parse_shift_expr := hD.parse_shift_expr,
    parse_sum := hD.parse_sum,
    parse_term := hD.parse_term,
    parse_factor := hD.parse_factor,
    parse_power := hD.parse_power,
    parse_await_primary := hD.parse_await_primary,
    parse_primary := hD.parse_primary,
    parse_atom := hD.parse_atom,
    parse_group := hD.parse_group,
    parse_yield_expr := hD.parse_yield_expr,
    parse_tuple := hD.parse_tuple,
    parse_list := hD.parse_list,
    parse_set := hD.parse_set,
    parse_slices := hD.parse_slices,
    parse_slice := hD.parse_slice,
    parse_dict := hD.parse_dict,
    parse_double_starred_kvpairs := hD.parse_double_starred_kvpairs,
    parse_double_starred_kvpair := hD.parse_double_starred_kvpair,
    parse_kvpair := hD.parse_kvpair,
    parse_star_named_expression := hD.parse_star_named_expression,
    parse_star_named_expressions := hD.parse_star_named_expressions,
    parse_genexp := hD.parse_genexp,
    parse_listcomp := hD.parse_listcomp,
    parse_setcomp := hD.parse_setcomp,
    parse_dictcomp := hD.parse_dictcomp,
    parse_for_if_clauses := hD.parse_for_if_clauses,
    parse_for_if_clause := hD.parse_for_if_clause,
    parse_args := hD.parse_args,
    parse_kwargs := hD.parse_kwargs,
    parse_starred_expression := hD.parse_starred_expression,
    parse_kwarg_or_starred := hD.parse_kwarg_or_starred,
    parse_kwarg_or_double_starred := hD.parse_kwarg_or_double_starred,
    parse_arguments := hD.parse_arguments,
    argument_item := fun src s pos hg hp => argument_item_total toks b src s pos hg hD hr hp,
    named_or_plain_expression := fun src s pos hg hp => named_or_plain_expression_total toks b src s pos hg hD hr hp,
    trailing_keywords := fun src s pos hg hp => trailing_keywords_total toks b src s pos hg hD hr hp,
    positional_arguments := fun src s pos hg hp => positional_arguments_total toks b src s pos hg hD hr hp,
    keywords_only := fun src s pos which hg hp => keywords_only_total toks b src s pos which hg hD hr hp,
    starred_then_double_starred := fun src s pos hg hp => starred_then_double_starred_total toks b src s pos hg hD hr hp,
    double_starred_after := fun src s pos first hg h1 h2 h3 => double_starred_after_total toks b src s pos first hg hD hr h1 h2 h3,
    keyword_gather := fun src s pos which hg hp => keyword_gather_total toks b src s pos which hg hD hr hp,
    keyword_item := fun src s pos which hg hp => keyword_item_total toks b src s pos which hg hD hr hp,
    named_keyword := fun src s pos hg hp => named_keyword_total toks b src s pos hg hD hr hp,
    repeat_keywords_loop := fun src s which q hg hq => repeat_keywords_loop_total toks b src s which q hg hD hr hq,
    repeat_keywords := fun src s which q hg hq => repeat_keywords_total toks b src s which q hg hD hr hq,
    genexp_element := fun src s pos hg hp => genexp_element_total toks b src s pos hg hD hr hp,
    clause_after_for := fun src s pos is_async hg hp => clause_after_for_total toks b src s pos is_async hg hD hr hp,
    repeat_for_if_clause_loop := fun src s q hg hq => repeat_for_if_clause_loop_total toks b src s q hg hD hr hq,
    repeat_for_if_clause := fun src s q hg hq => repeat_for_if_clause_total toks b src s q hg hD hr hq,
    repeat_if_condition_loop := fun src s q hg hq => repeat_if_condition_loop_total toks b src s q hg hD hr hq,
    repeat_if_condition := fun src s q hg hq => repeat_if_condition_total toks b src s q hg hD hr hq,
    parse_simple_stmt := hD.parse_simple_stmt,
    parse_raise_stmt := hD.parse_raise_stmt,
    parse_compare_op_bitwise_or_pair := hD.parse_compare_op_bitwise_or_pair,
    compare_pair := hD.compare_pair,
    star_expressions_single := fun src s pos hg hp => star_expressions_single_total toks b src s pos hg hD hr hp,
    starred := fun src s pos hg hp => starred_total toks b src s pos hg hD hr hp,
    expression_without_walrus := fun src s pos hg hp => expression_without_walrus_total toks b src s pos hg hD hr hp,
    bool_operand := fun src s pos op hg hp => bool_operand_total toks b src s pos op hg hD hr hp,
    compare := fun src s pos hg hp => compare_total toks b src s pos hg hD hr hp,
    binary_left := fun src s pos which hg hp => binary_left_total toks b src s pos which hg hD hr hp,
    binary_right := fun src s pos which hg hp => binary_right_total toks b src s pos which hg hD hr hp,
    power_operator := fun src s pos hg hp => power_operator_total toks b src s pos hg hD hr hp,
    awaited := fun src s pos hg hp => awaited_total toks b src s pos hg hD hr hp,
    «attribute» := fun src s pos hg hp => attribute_total toks b src s pos hg hD hr hp,
    call_with_generator := fun src s pos hg hp => call_with_generator_total toks b src s pos hg hD hr hp,
    call := fun src s pos hg hp => call_total toks b src s pos hg hD hr hp,
    subscript := fun src s pos hg hp => subscript_total toks b src s pos hg hD hr hp,
    atom_parenthesized := fun src s pos hg hp => atom_parenthesized_total toks b src s pos hg hD hr hp,
    group_inner := fun src s pos hg hp => group_inner_total toks b src s pos hg hD hr hp,
    yield_from := fun src s pos hg hp => yield_from_total toks b src s pos hg hD hr hp,
    yield_value := fun src s pos hg hp => yield_value_total toks b src s pos hg hD hr hp,
    expression_statement := fun src s pos hg hp => expression_statement_total toks b src s pos hg hD hr hp,
    keyword_statement := fun src s pos which hg hp => keyword_statement_total toks b src s pos which hg hD hr hp,
    raise_cause := fun src s pos hg hp => raise_cause_total toks b src s pos hg hD hr hp,
    separated_item := fun src s pos which hg hp => separated_item_total toks b src s pos which hg hD hr hp,
    expression_raw := fun src s pos hg hp => expression_raw_total toks b src s pos hg hD hr hp,
    inversion_raw := fun src s pos hg hp => inversion_raw_total toks b src s pos hg hD hr hp,
    factor_raw := fun src s pos hg hp => factor_raw_total toks b src s pos hg hD hr hp,
    binary := fun src s pos which hg hp => binary_total toks b src s pos which hg hD hr hp,
    repeat_separated_loop := fun src s which q hg hq => repeat_separated_loop_total toks b src s which q hg hD hr hq,
    keyword_statements := fun src s pos hg hp => keyword_statements_total toks b src s pos hg hD hr hp,
    raise_with_exception := fun src s pos hg hp => raise_with_exception_total toks b src s pos hg hD hr hp,
    star_expression_raw := fun src s pos hg hp => star_expression_raw_total toks b src s pos hg hD hr hp,
    await_primary_raw := fun src s pos hg hp => await_primary_raw_total toks b src s pos hg hD hr hp,
    primary_raw := fun src s pos hg hp => primary_raw_total toks b src s pos hg hD hr hp,
    repeat_separated := fun src s which q hg hq => repeat_separated_total toks b src s which q hg hD hr hq,
    bitwise_or_raw := fun src s pos hg hp => bitwise_or_raw_total toks b src s pos hg hD hr hp,
    bitwise_xor_raw := fun src s pos hg hp => bitwise_xor_raw_total toks b src s pos hg hD hr hp,
    bitwise_and_raw := fun src s pos hg hp => bitwise_and_raw_total toks b src s pos hg hD hr hp,
    shift_expr_raw := fun src s pos hg hp => shift_expr_raw_total toks b src s pos hg hD hr hp,
    sum_raw := fun src s pos hg hp => sum_raw_total toks b src s pos hg hD hr hp,
    term_raw := fun src s pos hg hp => term_raw_total toks b src s pos hg hD hr hp,
    simple_stmt_raw := fun src s pos hg hp => simple_stmt_raw_total toks b src s pos hg hD hr hp,
    bool_op := fun src s pos op hg hp => bool_op_total toks b src s pos op hg hD hr hp,
    star_expressions_tuple := fun src s pos hg hp => star_expressions_tuple_total toks b src s pos hg hD hr hp,
    disjunction_raw := fun src s pos hg hp => disjunction_raw_total toks b src s pos hg hD hr hp,
    conjunction_raw := fun src s pos hg hp => conjunction_raw_total toks b src s pos hg hD hr hp,
    memo_dispatch := fun src s pos rule hg hp => memo_dispatch_total toks b src s pos rule hg hD hr hp,
    memoized := fun src s pos rule hg hp => memoized_total toks b src s pos rule hg hD hr hp,
    grow_loop := fun src s pos rule best best_end hg hp hbest =>
      grow_loop_total toks b src s pos rule best best_end hg hD hr hp hbest,
    grow := fun src s pos rule hg hp => grow_total toks b src s pos rule hg hD hr hp,
    parse_strings := hD.parse_strings,
    parse_annotated_rhs := hD.parse_annotated_rhs,
    parse_fstring := hD.parse_fstring,
    parse_fstring_middle := hD.parse_fstring_middle,
    parse_fstring_replacement_field := hD.parse_fstring_replacement_field,
    parse_fstring_full_format_spec := hD.parse_fstring_full_format_spec,
    parse_fstring_format_spec := hD.parse_fstring_format_spec,
    parse_tstring := hD.parse_tstring,
    parse_tstring_middle := hD.parse_tstring_middle,
    parse_tstring_replacement_field := hD.parse_tstring_replacement_field,
    parse_tstring_full_format_spec := hD.parse_tstring_full_format_spec,
    parse_tstring_format_spec := hD.parse_tstring_format_spec,
    parse_tstring_format_spec_replacement_field := hD.parse_tstring_format_spec_replacement_field,
    string_part := fun src s pos hg hp => string_part_total toks b src s pos hg hD hr hp,
    atom_strings := fun src s pos hg hp => atom_strings_total toks b src s pos hg hD hr hp,
    strings_raw := fun src s pos hg hp => strings_raw_total toks b src s pos hg hD hr hp,
    repeat_fstring_middle_loop := fun src s q hg hq => repeat_fstring_middle_loop_total toks b src s q hg hD hr hq,
    repeat_fstring_middle := fun src s q hg hq => repeat_fstring_middle_total toks b src s q hg hD hr hq,
    repeat_format_spec_loop := fun src s q hg hq => repeat_format_spec_loop_total toks b src s q hg hD hr hq,
    repeat_format_spec := fun src s q hg hq => repeat_format_spec_total toks b src s q hg hD hr hq,
    repeat_string_part_loop := fun src s q hg hq hn => repeat_string_part_loop_total toks b src s q hg hD hr hq hn,
    repeat_string_part := fun src s q hg hq hn => repeat_string_part_total toks b src s q hg hD hr hq hn,
    repeat_tstring_middle_loop := fun src s q hg hq => repeat_tstring_middle_loop_total toks b src s q hg hD hr hq,
    repeat_tstring_middle := fun src s q hg hq => repeat_tstring_middle_total toks b src s q hg hD hr hq,
    repeat_tstring_format_spec_loop := fun src s q hg hq => repeat_tstring_format_spec_loop_total toks b src s q hg hD hr hq,
    repeat_tstring_format_spec := fun src s q hg hq => repeat_tstring_format_spec_total toks b src s q hg hD hr hq,
    repeat_tstring_loop := fun src s q hg hq => repeat_tstring_loop_total toks b src s q hg hD hr hq,
    repeat_tstring := fun src s q hg hq => repeat_tstring_total toks b src s q hg hD hr hq,
    tstring_raw := fun src s pos hg hp => tstring_raw_total toks b src s pos hg hD hr hp,
    template_strings := fun src s pos hg hp => template_strings_total toks b src s pos hg hD hr hp,
    left_recursive := fun src s pos rule hg hp => left_recursive_total toks b src s pos rule hg hD hr hp }

end seedbed_python.parser
