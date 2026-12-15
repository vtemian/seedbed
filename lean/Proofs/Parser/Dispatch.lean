import Proofs.Parser.Entry
import Proofs.Parser.LambdaBase
import Proofs.Parser.ParameterTotal
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

open Lean Meta Elab Tactic in
elab "unfold_stubs" : tactic => do
  let target ← instantiateMVars (← getMainTarget)
  for const in target.getUsedConstants do
    match const with
    | .str _ part =>
      let info ← getConstInfo const
      let stub := info.value?.any fun value =>
        value.getUsedConstants.contains `seedbed_python.parser.not_yet
      if part.startsWith "parse_" && stub then
        liftMetaTactic fun goal => do
          let result ← Meta.unfold (← goal.getType) const
          let next ← match result.proof? with
            | some proof => goal.replaceTargetEq result.expr proof
            | none => goal.replaceTargetDefEq result.expr
          pure [next]
    | _ => pure ()

theorem HitPair.hitEnd {toks : alloc.vec.Vec token.Token} {pos : Usize}
    {r : core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId × alloc.vec.Vec tree.NodeId))) error.ParseError}
    (h : HitPair toks pos r) : HitEnd toks pos r := by
  unfold HitPair at h
  rcases r with (_ | o) | e
  · trivial
  · exact ⟨h.1, h.2.1⟩
  · trivial

macro "close_arm" : tactic => `(tactic| first
  | exact ⟨by assumption, by assumption, by apply_assumption; assumption⟩
  | (refine ⟨‹Good _ _›, ‹Grow _ _›, ?_⟩; apply_assumption; exact HitList.hitEnd ‹_›)
  | (refine ⟨‹Good _ _›, ‹Grow _ _›, ?_⟩; apply_assumption; exact HitLen.hitEnd ‹_›)
  | (refine ⟨‹Good _ _›, ‹Grow _ _›, ?_⟩; apply_assumption; exact HitPair.hitEnd ‹_›)
  | (refine ⟨‹Good _ _›, ‹Grow _ _›, ?_⟩; apply_assumption; exact HitSz.hitEnd ‹_›)
  | (refine ⟨‹Good _ _›, Grow.refl _, ?_⟩; apply_assumption <;>
    first | exact ‹Parser› | simp_all [HitOk, HitEnd]))

macro "dispatch_arm" : tactic => `(tactic| (unfold_stubs; step*; all_goals close_arm))

attribute [step] parse_file_total parse_star_expressions_total parse_star_expression_total
  parse_expression_total parse_named_expression_total parse_assignment_expression_total
  parse_disjunction_total parse_conjunction_total parse_inversion_total parse_comparison_total
  parse_bitwise_or_total parse_bitwise_xor_total parse_bitwise_and_total parse_shift_expr_total
  parse_sum_total parse_term_total parse_factor_total parse_power_total parse_await_primary_total
  parse_primary_total parse_atom_total parse_group_total parse_simple_stmt_total
  parse_raise_stmt_total parse_yield_expr_total parse_tuple_total parse_list_total
  parse_set_total parse_slices_total parse_slice_total parse_star_named_expression_total
  parse_star_named_expressions_total parse_dict_total parse_double_starred_kvpairs_total
  parse_double_starred_kvpair_total parse_kvpair_total parse_genexp_total parse_listcomp_total
  parse_setcomp_total parse_dictcomp_total parse_for_if_clauses_total parse_for_if_clause_total
  parse_args_total parse_kwargs_total parse_starred_expression_total parse_kwarg_or_starred_total
  parse_kwarg_or_double_starred_total parse_arguments_total parse_strings_total
  parse_annotated_rhs_total parse_fstring_total parse_fstring_middle_total
  parse_fstring_replacement_field_total parse_fstring_full_format_spec_total
  parse_fstring_format_spec_total parse_tstring_total parse_tstring_middle_total
  parse_tstring_replacement_field_total parse_tstring_full_format_spec_total
  parse_tstring_format_spec_total parse_tstring_format_spec_replacement_field_total
  parse_lambdef_total parse_lambda_params_total parse_lambda_parameters_total
  parse_lambda_slash_with_default_total parse_lambda_star_etc_total
  parse_lambda_param_with_default_total parse_lambda_param_maybe_default_total parse_default_total
  parse_star_targets_total parse_star_targets_list_seq_total parse_star_targets_tuple_seq_total
  parse_star_target_total parse_target_with_star_atom_total parse_star_atom_total
  parse_t_primary_total parse_t_lookahead_total parse_single_target_total
  parse_single_subscript_attribute_target_total parse_del_targets_total parse_del_target_total
  parse_del_t_atom_total parse_assignment_total parse_return_stmt_total parse_break_stmt_total
  parse_continue_stmt_total parse_del_stmt_total parse_yield_stmt_total parse_assert_stmt_total
  parse_type_alias_total parse_import_stmt_total parse_import_name_total parse_import_from_total
  parse_import_from_targets_total parse_import_from_as_names_total parse_import_from_as_name_total
  parse_dotted_as_names_total parse_dotted_as_name_total parse_dotted_name_total
  parse_type_params_total parse_type_param_seq_total parse_type_param_total
  parse_type_param_bound_total parse_type_param_default_total parse_type_param_starred_default_total
  parse_literal_pattern_total parse_literal_expr_total parse_complex_number_total
  parse_signed_number_total parse_signed_real_number_total parse_real_number_total
  parse_imaginary_number_total
  parse_subject_expr_total parse_guard_total parse_patterns_total parse_pattern_total parse_as_pattern_total parse_or_pattern_total parse_closed_pattern_total
  parse_capture_pattern_total parse_pattern_capture_target_total parse_wildcard_pattern_total
  parse_value_pattern_total parse_attr_total parse_name_or_attr_total parse_group_pattern_total
  parse_sequence_pattern_total parse_open_sequence_pattern_total
  parse_maybe_sequence_pattern_total parse_maybe_star_pattern_total parse_star_pattern_total
  parse_mapping_pattern_total parse_items_pattern_total parse_key_value_pattern_total parse_double_star_pattern_total
  parse_class_pattern_total parse_positional_patterns_total parse_keyword_patterns_total parse_keyword_pattern_total
  parse_with_item_total

@[step]
theorem from_node_spec (step : core.result.Result (Option (Hit tree.NodeId)) error.ParseError) :
    from_node step ⦃ r => ∀ toks pos s, HitOk toks pos s step → HitEnd toks pos r ⦄ := by
  unfold from_node
  step as ⟨cf, hcf⟩
  cases cf with
  | Continue v =>
    cases v with
    | none => step*; simp_all [HitEnd, unbranch]
    | some hit =>
      step*
      simp_all [HitEnd, HitOk, unbranch]
  | Break e => step*; simp_all [HitEnd, unbranch]

@[step]
theorem from_lookahead_spec (step : core.result.Result (Option (Hit Unit)) error.ParseError) :
    from_lookahead step ⦃ r => ∀ toks pos, HitEnd toks pos step → HitEnd toks pos r ⦄ := by
  unfold from_lookahead
  step as ⟨cf, hcf⟩
  cases cf with
  | Continue v =>
    cases v with
    | none => step*; simp_all [HitEnd, unbranch]
    | some hit =>
      step*
      simp_all [HitEnd, unbranch]
  | Break e => step*; simp_all [HitEnd, unbranch]

@[step]
theorem from_operator_spec (step : core.result.Result (Option (Hit tree.Operator)) error.ParseError) :
    from_operator step ⦃ r => ∀ toks pos, HitEnd toks pos step → HitEnd toks pos r ⦄ := by
  unfold from_operator
  step as ⟨cf, hcf⟩
  cases cf with
  | Continue v =>
    cases v with
    | none => step*; simp_all [HitEnd, unbranch]
    | some hit =>
      step*
      simp_all [HitEnd, unbranch]
  | Break e => step*; simp_all [HitEnd, unbranch]

@[step]
theorem from_nodes_spec
    (step : core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError) :
    from_nodes step ⦃ r => ∀ toks pos, HitEnd toks pos step → HitEnd toks pos r ⦄ := by
  unfold from_nodes
  step as ⟨cf, hcf⟩
  cases cf with
  | Continue v =>
    cases v with
    | none => step*; simp_all [HitEnd, unbranch]
    | some hit =>
      step*
      simp_all [HitEnd, unbranch]
  | Break e => step*; simp_all [HitEnd, unbranch]

@[step]
theorem from_comparison_spec
    (step : core.result.Result (Option (Hit (tree.CmpOperator × tree.NodeId))) error.ParseError) :
    from_comparison step ⦃ r => ∀ toks pos, HitEnd toks pos step → HitEnd toks pos r ⦄ := by
  unfold from_comparison
  step as ⟨cf, hcf⟩
  cases cf with
  | Continue v =>
    cases v with
    | none => step*; simp_all [HitEnd, unbranch]
    | some hit =>
      rcases hit with ⟨⟨co, ni⟩, e⟩
      step*
      simp_all [HitEnd, unbranch]
  | Break e => step*; simp_all [HitEnd, unbranch]

@[step]
theorem from_arguments_spec
    (step : core.result.Result
      (Option (Hit (alloc.vec.Vec tree.NodeId × alloc.vec.Vec tree.NodeId))) error.ParseError) :
    from_arguments step ⦃ r => ∀ toks pos, HitEnd toks pos step → HitEnd toks pos r ⦄ := by
  unfold from_arguments
  step as ⟨cf, hcf⟩
  cases cf with
  | Continue v =>
    cases v with
    | none => step*; simp_all [HitEnd, unbranch]
    | some hit =>
      rcases hit with ⟨⟨v1, v2⟩, e⟩
      step*
      simp_all [HitEnd, unbranch]
  | Break e => step*; simp_all [HitEnd, unbranch]

@[step]
theorem from_pair_spec
    (step : core.result.Result (Option (Hit (Option tree.NodeId × tree.NodeId))) error.ParseError) :
    from_pair step ⦃ r => ∀ toks pos, HitEnd toks pos step → HitEnd toks pos r ⦄ := by
  unfold from_pair
  step as ⟨cf, hcf⟩
  cases cf with
  | Continue v =>
    cases v with
    | none => step*; simp_all [HitEnd, unbranch]
    | some hit =>
      rcases hit with ⟨⟨v1, v2⟩, e⟩
      step*
      simp_all [HitEnd, unbranch]
  | Break e => step*; simp_all [HitEnd, unbranch]

@[step]
theorem from_pairs_spec
    (step : core.result.Result
      (Option (Hit (alloc.vec.Vec (Option tree.NodeId) × alloc.vec.Vec tree.NodeId))) error.ParseError) :
    from_pairs step ⦃ r => ∀ toks pos, HitEnd toks pos step → HitEnd toks pos r ⦄ := by
  unfold from_pairs
  step as ⟨cf, hcf⟩
  cases cf with
  | Continue v =>
    cases v with
    | none => step*; simp_all [HitEnd, unbranch]
    | some hit =>
      rcases hit with ⟨⟨v1, v2⟩, e⟩
      step*
      simp_all [HitEnd, unbranch]
  | Break e => step*; simp_all [HitEnd, unbranch]

@[step]
theorem from_parameter_spec
    (step : core.result.Result (Option (Hit NameDefaultPair)) error.ParseError) :
    from_parameter step ⦃ r => ∀ toks pos, HitEnd toks pos step → HitEnd toks pos r ⦄ := by
  unfold from_parameter
  step as ⟨cf, hcf⟩
  cases cf with
  | Continue v =>
    cases v with
    | none => step*; simp_all [HitEnd, unbranch]
    | some hit =>
      step*
      simp_all [HitEnd, unbranch]
  | Break e => step*; simp_all [HitEnd, unbranch]

@[step]
theorem from_slash_defaults_spec
    (step : core.result.Result (Option (Hit SlashWithDefault)) error.ParseError) :
    from_slash_defaults step ⦃ r => ∀ toks pos, HitEnd toks pos step → HitEnd toks pos r ⦄ := by
  unfold from_slash_defaults
  step as ⟨cf, hcf⟩
  cases cf with
  | Continue v =>
    cases v with
    | none => step*; simp_all [HitEnd, unbranch]
    | some hit =>
      step*
      simp_all [HitEnd, unbranch]
  | Break e => step*; simp_all [HitEnd, unbranch]

@[step]
theorem from_star_parameters_spec
    (step : core.result.Result (Option (Hit StarEtc)) error.ParseError) :
    from_star_parameters step ⦃ r => ∀ toks pos, HitEnd toks pos step → HitEnd toks pos r ⦄ := by
  unfold from_star_parameters
  step as ⟨cf, hcf⟩
  cases cf with
  | Continue v =>
    cases v with
    | none => step*; simp_all [HitEnd, unbranch]
    | some hit =>
      step*
      simp_all [HitEnd, unbranch]
  | Break e => step*; simp_all [HitEnd, unbranch]

attribute [step] parse_compare_op_bitwise_or_pair_total

structure Ready (toks : alloc.vec.Vec token.Token) (b : Usize) (s : Parser) (pos : Usize) :
    Prop where
  good : Good toks s
  room : Room toks
  deep : ∀ b' : Usize, b'.val < b.val → AllD toks b'
  inside : pos.val ≤ toks.val.length

@[step]
theorem dispatch.ArgumentRule.parse_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (self : dispatch.ArgumentRule) (h : Ready toks b s pos) :
    dispatch.ArgumentRule.parse self src s pos b ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  rcases h with ⟨_, _, _, _⟩
  unfold dispatch.ArgumentRule.parse
  cases self <;> dsimp only
  all_goals dispatch_arm

@[step]
theorem dispatch.CompoundRule.parse_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (self : dispatch.CompoundRule) (h : Ready toks b s pos) :
    dispatch.CompoundRule.parse self src s pos b ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  rcases h with ⟨_, _, _, _⟩
  unfold dispatch.CompoundRule.parse
  cases self <;> dsimp only
  all_goals dispatch_arm

@[step]
theorem dispatch.ComprehensionRule.parse_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (self : dispatch.ComprehensionRule) (h : Ready toks b s pos) :
    dispatch.ComprehensionRule.parse self src s pos b ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  rcases h with ⟨_, _, _, _⟩
  unfold dispatch.ComprehensionRule.parse
  cases self <;> dsimp only
  all_goals dispatch_arm

@[step]
theorem dispatch.DefinitionRule.parse_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (self : dispatch.DefinitionRule) (h : Ready toks b s pos) :
    dispatch.DefinitionRule.parse self src s pos b ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  rcases h with ⟨_, _, _, _⟩
  unfold dispatch.DefinitionRule.parse
  cases self <;> dsimp only
  all_goals dispatch_arm

@[step]
theorem dispatch.DisplayRule.parse_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (self : dispatch.DisplayRule) (h : Ready toks b s pos) :
    dispatch.DisplayRule.parse self src s pos b ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  rcases h with ⟨_, _, _, _⟩
  unfold dispatch.DisplayRule.parse
  cases self <;> dsimp only
  all_goals dispatch_arm

@[step]
theorem dispatch.ExpressionRule1.parse_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (self : dispatch.ExpressionRule1) (h : Ready toks b s pos) :
    dispatch.ExpressionRule1.parse self src s pos b ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  rcases h with ⟨_, _, _, _⟩
  unfold dispatch.ExpressionRule1.parse
  cases self <;> dsimp only
  all_goals dispatch_arm

@[step]
theorem dispatch.ExpressionRule2.parse_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (self : dispatch.ExpressionRule2) (h : Ready toks b s pos) :
    dispatch.ExpressionRule2.parse self src s pos b ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  rcases h with ⟨_, _, _, _⟩
  unfold dispatch.ExpressionRule2.parse
  cases self <;> dsimp only
  all_goals dispatch_arm

@[step]
theorem dispatch.ImportRule.parse_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (self : dispatch.ImportRule) (h : Ready toks b s pos) :
    dispatch.ImportRule.parse self src s pos b ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  rcases h with ⟨_, _, _, _⟩
  unfold dispatch.ImportRule.parse
  cases self <;> dsimp only
  all_goals dispatch_arm

@[step]
theorem dispatch.LambdaRule.parse_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (self : dispatch.LambdaRule) (h : Ready toks b s pos) :
    dispatch.LambdaRule.parse self src s pos b ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  rcases h with ⟨_, _, _, _⟩
  unfold dispatch.LambdaRule.parse
  cases self <;> dsimp only
  all_goals dispatch_arm

@[step]
theorem dispatch.ParameterRule.parse_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (self : dispatch.ParameterRule) (h : Ready toks b s pos) :
    dispatch.ParameterRule.parse self src s pos b ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  rcases h with ⟨_, _, _, _⟩
  unfold dispatch.ParameterRule.parse
  cases self <;> dsimp only
  all_goals dispatch_arm

@[step]
theorem dispatch.PatternRule1.parse_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (self : dispatch.PatternRule1) (h : Ready toks b s pos) :
    dispatch.PatternRule1.parse self src s pos b ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  rcases h with ⟨_, _, _, _⟩
  unfold dispatch.PatternRule1.parse
  cases self <;> dsimp only
  all_goals dispatch_arm

@[step]
theorem dispatch.PatternRule2.parse_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (self : dispatch.PatternRule2) (h : Ready toks b s pos) :
    dispatch.PatternRule2.parse self src s pos b ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  rcases h with ⟨_, _, _, _⟩
  unfold dispatch.PatternRule2.parse
  cases self <;> dsimp only
  all_goals dispatch_arm

@[step]
theorem dispatch.StatementRule.parse_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (self : dispatch.StatementRule) (h : Ready toks b s pos) :
    dispatch.StatementRule.parse self src s pos b ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  rcases h with ⟨_, _, _, _⟩
  unfold dispatch.StatementRule.parse
  cases self <;> dsimp only
  all_goals dispatch_arm

@[step]
theorem dispatch.StringRule.parse_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (self : dispatch.StringRule) (h : Ready toks b s pos) :
    dispatch.StringRule.parse self src s pos b ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  rcases h with ⟨_, _, _, _⟩
  unfold dispatch.StringRule.parse
  cases self <;> dsimp only
  all_goals dispatch_arm

@[step]
theorem dispatch.TargetRule.parse_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (self : dispatch.TargetRule) (h : Ready toks b s pos) :
    dispatch.TargetRule.parse self src s pos b ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  rcases h with ⟨_, _, _, _⟩
  unfold dispatch.TargetRule.parse
  cases self <;> dsimp only
  all_goals dispatch_arm

@[step]
theorem dispatch.TypeParamRule.parse_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (self : dispatch.TypeParamRule) (h : Ready toks b s pos) :
    dispatch.TypeParamRule.parse self src s pos b ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  rcases h with ⟨_, _, _, _⟩
  unfold dispatch.TypeParamRule.parse
  cases self <;> dsimp only
  all_goals dispatch_arm

@[step]
theorem dispatch.Rule.parse_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (self : dispatch.Rule) (h : Ready toks b s pos) :
    dispatch.Rule.parse self src s pos b ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄ := by
  unfold dispatch.Rule.parse
  cases self <;> dsimp only
  all_goals step*

theorem parse_rule_total (source : Slice U8) (tokens : Slice token.Token) (rule : dispatch.Rule)
    (h32 : U32.max < Usize.max) (hlen : tokens.length + 2 ≤ Usize.max) :
    parse_rule source tokens rule ⦃ _ => True ⦄ := by
  unfold parse_rule
  step with start_parser_spec tokens h32 hlen as ⟨r0, h0⟩
  step as ⟨cf, hcf⟩
  cases cf with
  | Continue v =>
    obtain ⟨hg, hr⟩ := h0 v (by simp_all [unbranch])
    have ih : ∀ b' : Usize, b'.val < MAX_DEPTH.val → AllD v.tokens b' :=
      fun b' _ => allD v.tokens hr _ b' rfl
    step with dispatch.Rule.parse_total v.tokens MAX_DEPTH source v 0#usize rule
      ⟨hg, hr, ih, by simp⟩ as ⟨r, s', g1, g2, g3⟩
    step*
  | Break e => step*

end seedbed_python.parser
