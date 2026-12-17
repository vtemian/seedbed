import Proofs.Parser.OptList
import Proofs.Parser.LambdaArgs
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
  parse_primary_lower : ∀ (c : Usize), c.val < b.val → ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_primary src s pos c ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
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
  parse_lambdef : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_lambdef src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_lambda_params : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → lambda.parse_lambda_params src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_lambda_parameters : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → lambda.parse_lambda_parameters src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_lambda_slash_with_default : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → lambda.parse_lambda_slash_with_default src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitSz slashSz toks pos r ⦄
  parse_lambda_star_etc : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → lambda.parse_lambda_star_etc src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitSz starSz toks pos r ⦄
  parse_lambda_param_with_default : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → lambda.parse_lambda_param_with_default src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitSz zeroSz toks pos r ⦄
  parse_lambda_param_maybe_default : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → lambda.parse_lambda_param_maybe_default src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitSz zeroSz toks pos r ⦄
  parse_default : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → parameter.parse_default src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_star_targets : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.parse_star_targets src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_star_targets_list_seq : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.parse_star_targets_list_seq src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄
  parse_star_targets_tuple_seq : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.parse_star_targets_tuple_seq src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄
  parse_star_target : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.parse_star_target src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_target_with_star_atom : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.parse_target_with_star_atom src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_star_atom : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.parse_star_atom src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_t_primary : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.parse_t_primary src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_t_lookahead : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.parse_t_lookahead src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  parse_single_target : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.parse_single_target src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_single_subscript_attribute_target : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.parse_single_subscript_attribute_target src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_del_targets : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.parse_del_targets src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄
  parse_del_target : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.parse_del_target src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_del_t_atom : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.parse_del_t_atom src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_simple_stmt : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_simple_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_raise_stmt : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_raise_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_assignment : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_assignment src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_return_stmt : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_return_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_break_stmt : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_break_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_continue_stmt : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_continue_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_del_stmt : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_del_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_yield_stmt : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_yield_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_assert_stmt : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_assert_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_type_alias : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_type_alias src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_import_stmt : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_import_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_import_name : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → import.parse_import_name src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_import_from : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → import.parse_import_from src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_import_from_targets : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → import.parse_import_from_targets src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄
  parse_import_from_as_names : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → import.parse_import_from_as_names src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄
  parse_import_from_as_name : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → import.parse_import_from_as_name src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_dotted_as_names : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → import.parse_dotted_as_names src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄
  parse_dotted_as_name : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → import.parse_dotted_as_name src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_dotted_name : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → import.parse_dotted_name src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_type_params : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → type_param.parse_type_params src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄
  parse_type_param_seq : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → type_param.parse_type_param_seq src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄
  parse_type_param : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → type_param.parse_type_param src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_type_param_bound : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → type_param.parse_type_param_bound src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_type_param_default : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → type_param.parse_type_param_default src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_type_param_starred_default : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → type_param.parse_type_param_starred_default src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_literal_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_literal_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_literal_expr : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_literal_expr src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_complex_number : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_complex_number src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_signed_number : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_signed_number src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_signed_real_number : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_signed_real_number src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_real_number : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_real_number src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_imaginary_number : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_imaginary_number src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_subject_expr : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_subject_expr src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_guard : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_guard src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_patterns : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_patterns src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_as_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_as_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_or_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_or_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_closed_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_closed_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_capture_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_capture_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_pattern_capture_target : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_pattern_capture_target src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_wildcard_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_wildcard_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_value_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_value_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_attr : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_attr src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_name_or_attr : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_name_or_attr src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_group_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_group_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_sequence_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_sequence_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_open_sequence_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_open_sequence_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  parse_maybe_sequence_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_maybe_sequence_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄
  parse_maybe_star_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_maybe_star_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_star_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_star_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_mapping_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_mapping_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_items_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_items_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  parse_key_value_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_key_value_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  parse_double_star_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_double_star_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_class_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_class_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_positional_patterns : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_positional_patterns src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄
  parse_keyword_patterns : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_keyword_patterns src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  parse_keyword_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_keyword_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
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
  parse_with_item : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → compound.parse_with_item src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄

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
theorem parse_assignment_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    statement.parse_assignment src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_assignment src s pos hg hp

@[step]
theorem parse_return_stmt_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    statement.parse_return_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_return_stmt src s pos hg hp

@[step]
theorem parse_break_stmt_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    statement.parse_break_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_break_stmt src s pos hg hp

@[step]
theorem parse_continue_stmt_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    statement.parse_continue_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_continue_stmt src s pos hg hp

@[step]
theorem parse_del_stmt_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    statement.parse_del_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_del_stmt src s pos hg hp

@[step]
theorem parse_yield_stmt_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    statement.parse_yield_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_yield_stmt src s pos hg hp

@[step]
theorem parse_assert_stmt_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    statement.parse_assert_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_assert_stmt src s pos hg hp

@[step]
theorem parse_type_alias_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    statement.parse_type_alias src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_type_alias src s pos hg hp

@[step]
theorem parse_import_stmt_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    statement.parse_import_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_import_stmt src s pos hg hp

@[step]
theorem parse_import_name_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    import.parse_import_name src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_import_name src s pos hg hp

@[step]
theorem parse_import_from_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    import.parse_import_from src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_import_from src s pos hg hp

@[step]
theorem parse_import_from_targets_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    import.parse_import_from_targets src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄ :=
  hD.parse_import_from_targets src s pos hg hp

@[step]
theorem parse_import_from_as_names_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    import.parse_import_from_as_names src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄ :=
  hD.parse_import_from_as_names src s pos hg hp

@[step]
theorem parse_with_item_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    compound.parse_with_item src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_with_item src s pos hg hp

@[step]
theorem parse_import_from_as_name_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    import.parse_import_from_as_name src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_import_from_as_name src s pos hg hp

@[step]
theorem parse_dotted_as_names_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    import.parse_dotted_as_names src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄ :=
  hD.parse_dotted_as_names src s pos hg hp

@[step]
theorem parse_dotted_as_name_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    import.parse_dotted_as_name src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_dotted_as_name src s pos hg hp

@[step]
theorem parse_dotted_name_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    import.parse_dotted_name src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_dotted_name src s pos hg hp

@[step]
theorem parse_type_params_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    type_param.parse_type_params src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄ :=
  hD.parse_type_params src s pos hg hp

@[step]
theorem parse_type_param_seq_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    type_param.parse_type_param_seq src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄ :=
  hD.parse_type_param_seq src s pos hg hp

@[step]
theorem parse_type_param_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    type_param.parse_type_param src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_type_param src s pos hg hp

@[step]
theorem parse_type_param_bound_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    type_param.parse_type_param_bound src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_type_param_bound src s pos hg hp

@[step]
theorem parse_type_param_default_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    type_param.parse_type_param_default src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_type_param_default src s pos hg hp

@[step]
theorem parse_type_param_starred_default_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    type_param.parse_type_param_starred_default src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_type_param_starred_default src s pos hg hp

@[step]
theorem parse_literal_pattern_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_literal_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_literal_pattern src s pos hg hp

@[step]
theorem parse_literal_expr_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_literal_expr src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_literal_expr src s pos hg hp

@[step]
theorem parse_complex_number_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_complex_number src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_complex_number src s pos hg hp

@[step]
theorem parse_signed_number_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_signed_number src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_signed_number src s pos hg hp

@[step]
theorem parse_signed_real_number_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_signed_real_number src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_signed_real_number src s pos hg hp

@[step]
theorem parse_real_number_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_real_number src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_real_number src s pos hg hp

@[step]
theorem parse_imaginary_number_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_imaginary_number src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_imaginary_number src s pos hg hp

@[step]
theorem parse_subject_expr_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_subject_expr src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_subject_expr src s pos hg hp

@[step]
theorem parse_guard_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_guard src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_guard src s pos hg hp

@[step]
theorem parse_patterns_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_patterns src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_patterns src s pos hg hp

@[step]
theorem parse_pattern_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_pattern src s pos hg hp

@[step]
theorem parse_as_pattern_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_as_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_as_pattern src s pos hg hp

@[step]
theorem parse_or_pattern_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_or_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_or_pattern src s pos hg hp

@[step]
theorem parse_closed_pattern_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_closed_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_closed_pattern src s pos hg hp

@[step]
theorem parse_capture_pattern_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hD : AllD toks b) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_capture_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_capture_pattern src s pos hg hp

@[step]
theorem parse_pattern_capture_target_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hD : AllD toks b) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_pattern_capture_target src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_pattern_capture_target src s pos hg hp

@[step]
theorem parse_wildcard_pattern_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hD : AllD toks b) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_wildcard_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_wildcard_pattern src s pos hg hp

@[step]
theorem parse_value_pattern_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hD : AllD toks b) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_value_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_value_pattern src s pos hg hp

@[step]
theorem parse_attr_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hD : AllD toks b) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_attr src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_attr src s pos hg hp

@[step]
theorem parse_name_or_attr_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hD : AllD toks b) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_name_or_attr src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_name_or_attr src s pos hg hp

@[step]
theorem parse_group_pattern_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hD : AllD toks b) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_group_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_group_pattern src s pos hg hp

@[step]
theorem parse_sequence_pattern_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hD : AllD toks b) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_sequence_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_sequence_pattern src s pos hg hp

@[step]
theorem parse_open_sequence_pattern_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hD : AllD toks b) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_open_sequence_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ :=
  hD.parse_open_sequence_pattern src s pos hg hp

@[step]
theorem parse_maybe_sequence_pattern_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hD : AllD toks b) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_maybe_sequence_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄ :=
  hD.parse_maybe_sequence_pattern src s pos hg hp

@[step]
theorem parse_maybe_star_pattern_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hD : AllD toks b) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_maybe_star_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_maybe_star_pattern src s pos hg hp

@[step]
theorem parse_star_pattern_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hD : AllD toks b) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_star_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_star_pattern src s pos hg hp

@[step]
theorem parse_mapping_pattern_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hD : AllD toks b) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_mapping_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_mapping_pattern src s pos hg hp

@[step]
theorem parse_items_pattern_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hD : AllD toks b) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_items_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ :=
  hD.parse_items_pattern src s pos hg hp

@[step]
theorem parse_key_value_pattern_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hD : AllD toks b) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_key_value_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ :=
  hD.parse_key_value_pattern src s pos hg hp

@[step]
theorem parse_double_star_pattern_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hD : AllD toks b) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_double_star_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_double_star_pattern src s pos hg hp

@[step]
theorem parse_class_pattern_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hD : AllD toks b) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_class_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_class_pattern src s pos hg hp

@[step]
theorem parse_positional_patterns_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hD : AllD toks b) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_positional_patterns src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄ :=
  hD.parse_positional_patterns src s pos hg hp

@[step]
theorem parse_keyword_patterns_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hD : AllD toks b) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_keyword_patterns src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ :=
  hD.parse_keyword_patterns src s pos hg hp

@[step]
theorem parse_keyword_pattern_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hD : AllD toks b) (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    pattern.parse_keyword_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ :=
  hD.parse_keyword_pattern src s pos hg hp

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
theorem parse_lambdef_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    expression.parse_lambdef src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_lambdef src s pos hg hp

@[step]
theorem parse_lambda_params_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    lambda.parse_lambda_params src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_lambda_params src s pos hg hp

@[step]
theorem parse_lambda_parameters_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    lambda.parse_lambda_parameters src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_lambda_parameters src s pos hg hp

@[step]
theorem parse_lambda_slash_with_default_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    lambda.parse_lambda_slash_with_default src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitSz slashSz toks pos r ⦄ :=
  hD.parse_lambda_slash_with_default src s pos hg hp

@[step]
theorem parse_lambda_star_etc_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    lambda.parse_lambda_star_etc src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitSz starSz toks pos r ⦄ :=
  hD.parse_lambda_star_etc src s pos hg hp

@[step]
theorem parse_lambda_param_with_default_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    lambda.parse_lambda_param_with_default src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitSz zeroSz toks pos r ⦄ :=
  hD.parse_lambda_param_with_default src s pos hg hp

@[step]
theorem parse_lambda_param_maybe_default_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    lambda.parse_lambda_param_maybe_default src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitSz zeroSz toks pos r ⦄ :=
  hD.parse_lambda_param_maybe_default src s pos hg hp

@[step]
theorem parse_default_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    parameter.parse_default src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_default src s pos hg hp

@[step]
theorem parse_star_targets_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    target.parse_star_targets src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_star_targets src s pos hg hp

@[step]
theorem parse_star_targets_list_seq_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    target.parse_star_targets_list_seq src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄ :=
  hD.parse_star_targets_list_seq src s pos hg hp

@[step]
theorem parse_star_targets_tuple_seq_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    target.parse_star_targets_tuple_seq src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄ :=
  hD.parse_star_targets_tuple_seq src s pos hg hp

@[step]
theorem parse_star_target_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    target.parse_star_target src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_star_target src s pos hg hp

@[step]
theorem parse_target_with_star_atom_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    target.parse_target_with_star_atom src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_target_with_star_atom src s pos hg hp

@[step]
theorem parse_star_atom_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    target.parse_star_atom src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_star_atom src s pos hg hp

@[step]
theorem parse_t_primary_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    target.parse_t_primary src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_t_primary src s pos hg hp

@[step]
theorem parse_t_lookahead_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    target.parse_t_lookahead src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ :=
  hD.parse_t_lookahead src s pos hg hp

@[step]
theorem parse_single_target_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    target.parse_single_target src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_single_target src s pos hg hp

@[step]
theorem parse_single_subscript_attribute_target_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    target.parse_single_subscript_attribute_target src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_single_subscript_attribute_target src s pos hg hp

@[step]
theorem parse_del_targets_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    target.parse_del_targets src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄ :=
  hD.parse_del_targets src s pos hg hp

@[step]
theorem parse_del_target_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    target.parse_del_target src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_del_target src s pos hg hp

@[step]
theorem parse_del_t_atom_of (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (hp : pos.val ≤ toks.val.length) :
    target.parse_del_t_atom src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ :=
  hD.parse_del_t_atom src s pos hg hp

end seedbed_python.parser
