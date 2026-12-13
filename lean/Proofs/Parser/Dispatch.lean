import Proofs.Parser.Entry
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

theorem HitList.hitEnd {toks : alloc.vec.Vec token.Token} {pos : Usize}
    {r : core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError}
    (h : HitList toks pos r) : HitEnd toks pos r := by
  rcases r with (_ | o) | e
  · trivial
  · exact ⟨h.1, h.2.1⟩
  · trivial

macro "close_arm" : tactic => `(tactic| first
  | exact ⟨by assumption, by assumption, by apply_assumption; assumption⟩
  | (refine ⟨‹Good _ _›, ‹Grow _ _›, ?_⟩; apply_assumption; exact HitList.hitEnd ‹_›)
  | (refine ⟨‹Good _ _›, Grow.refl _, ?_⟩; apply_assumption <;>
    first | exact ‹Parser› | simp_all [HitOk, HitEnd]))

macro "dispatch_arm" : tactic => `(tactic| (unfold_stubs; step*; all_goals close_arm))

attribute [step] parse_file_total parse_star_expressions_total parse_star_expression_total
  parse_expression_total parse_named_expression_total parse_assignment_expression_total
  parse_disjunction_total parse_conjunction_total parse_inversion_total parse_comparison_total
  parse_bitwise_or_total parse_bitwise_xor_total parse_bitwise_and_total parse_shift_expr_total
  parse_sum_total parse_term_total parse_factor_total parse_power_total parse_await_primary_total
  parse_primary_total parse_atom_total parse_group_total parse_simple_stmt_total
  parse_raise_stmt_total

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

theorem compare_pair_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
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
      clear hcf hr0 hD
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
