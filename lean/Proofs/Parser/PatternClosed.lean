import Proofs.Parser.LiteralPatternStep
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def closedPatternRaw : RuleFn :=
  orElse pattern.parse_literal_pattern
    (orElse pattern.parse_capture_pattern
      (orElse pattern.parse_wildcard_pattern
        (orElse pattern.parse_value_pattern
          (orElse pattern.parse_group_pattern
            (orElse pattern.parse_sequence_pattern
              (orElse pattern.parse_mapping_pattern pattern.parse_class_pattern))))))

theorem parse_closed_pattern_eq :
    pattern.parse_closed_pattern = viaDescend (memoBody .ClosedPattern) := by
  funext src s pos x
  unfold pattern.parse_closed_pattern viaDescend memoBody
  rfl

theorem closed_pattern_raw_eq : pattern.closed_pattern_raw = closedPatternRaw := by
  funext src s pos x
  unfold pattern.closed_pattern_raw closedPatternRaw orElse
  rfl

theorem closed_pattern_dispatch_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    memo_dispatch src s pos x .ClosedPattern = pattern.closed_pattern_raw src s pos x := by
  unfold memo_dispatch
  rfl

theorem closed_pattern_body (st : Spec.Stubs) : (Spec.grammar st).body .closed_pattern =
    .choice ([passAlt .literal_pattern, passAlt .capture_pattern, passAlt .wildcard_pattern,
      passAlt .value_pattern, passAlt .group_pattern, passAlt .sequence_pattern,
      passAlt .mapping_pattern] ++ [passAlt .class_pattern]) := rfl

theorem closed_pattern_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .closed_pattern = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem closed_pattern_actions (st : Spec.Stubs) (toks : List Spec.Tok) (p q i : Nat) (v : Spec.Node) :
    (Spec.grammar st).action src toks .closed_pattern p q (.alt i (.seq [.val (.node v)])) = .node v := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.patternAction, Spec.passOn]

theorem closed_pattern_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize)
    (hL : RuleSpec st toks src .literal_pattern pattern.parse_literal_pattern x)
    (hCa : RuleSpec st toks src .capture_pattern pattern.parse_capture_pattern x)
    (hW : RuleSpec st toks src .wildcard_pattern pattern.parse_wildcard_pattern x)
    (hV : RuleSpec st toks src .value_pattern pattern.parse_value_pattern x)
    (hG : RuleSpec st toks src .group_pattern pattern.parse_group_pattern x)
    (hS : RuleSpec st toks src .sequence_pattern pattern.parse_sequence_pattern x)
    (hM : RuleSpec st toks src .mapping_pattern pattern.parse_mapping_pattern x)
    (hCl : RuleSpec st toks src .class_pattern pattern.parse_class_pattern x) :
    RawSpec st toks src .closed_pattern closedPatternRaw x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold closedPatternRaw
  refine raw_of_alt st toks src seeds .closed_pattern _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec st toks src seeds pos x pattern.parse_literal_pattern _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (passAlt .literal_pattern))
      (pass_alt st toks src seeds .closed_pattern .literal_pattern 0 _ pos x _
        (fun q v => closed_pattern_actions st _ pos.val q 0 v)
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hL)
    (orElse_spec st toks src seeds pos x pattern.parse_capture_pattern _ _ _ ((x.val + 1) / 2 - 1) 1 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (passAlt .capture_pattern))
      (pass_alt st toks src seeds .closed_pattern .capture_pattern 1 _ pos x _
        (fun q v => closed_pattern_actions st _ pos.val q 1 v)
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hCa)
    (orElse_spec st toks src seeds pos x pattern.parse_wildcard_pattern _ _ _ ((x.val + 1) / 2 - 1) 2 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (passAlt .wildcard_pattern))
      (pass_alt st toks src seeds .closed_pattern .wildcard_pattern 2 _ pos x _
        (fun q v => closed_pattern_actions st _ pos.val q 2 v)
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hW)
    (orElse_spec st toks src seeds pos x pattern.parse_value_pattern _ _ _ ((x.val + 1) / 2 - 1) 3 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (passAlt .value_pattern))
      (pass_alt st toks src seeds .closed_pattern .value_pattern 3 _ pos x _
        (fun q v => closed_pattern_actions st _ pos.val q 3 v)
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hV)
    (orElse_spec st toks src seeds pos x pattern.parse_group_pattern _ _ _ ((x.val + 1) / 2 - 1) 4 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (passAlt .group_pattern))
      (pass_alt st toks src seeds .closed_pattern .group_pattern 4 _ pos x _
        (fun q v => closed_pattern_actions st _ pos.val q 4 v)
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hG)
    (orElse_spec st toks src seeds pos x pattern.parse_sequence_pattern _ _ _ ((x.val + 1) / 2 - 1) 5 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (passAlt .sequence_pattern))
      (pass_alt st toks src seeds .closed_pattern .sequence_pattern 5 _ pos x _
        (fun q v => closed_pattern_actions st _ pos.val q 5 v)
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hS)
    (orElse_spec st toks src seeds pos x pattern.parse_mapping_pattern _ _ _ ((x.val + 1) / 2 - 1) 6 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (passAlt .mapping_pattern))
      (pass_alt st toks src seeds .closed_pattern .mapping_pattern 6 _ pos x _
        (fun q v => closed_pattern_actions st _ pos.val q 6 v)
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hM)
      (last_spec st toks src seeds pos x _ _ _ 7 _ (pass_alt st toks src seeds
        .closed_pattern .class_pattern 7 _ pos x _
        (fun q v => closed_pattern_actions st _ pos.val q 7 v)
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hCl)))))))))
  rw [chain_run st _ _ .closed_pattern pos.val
    [passAlt .literal_pattern, passAlt .capture_pattern, passAlt .wildcard_pattern,
      passAlt .value_pattern, passAlt .group_pattern, passAlt .sequence_pattern,
      passAlt .mapping_pattern] (passAlt .class_pattern)
    (closed_pattern_not_leftRec st) (closed_pattern_body st) n]
  rfl

theorem parse_closed_pattern_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize)
    (hL : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .literal_pattern pattern.parse_literal_pattern c)
    (hCa : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .capture_pattern pattern.parse_capture_pattern c)
    (hW : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .wildcard_pattern pattern.parse_wildcard_pattern c)
    (hV : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .value_pattern pattern.parse_value_pattern c)
    (hG : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .group_pattern pattern.parse_group_pattern c)
    (hS : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .sequence_pattern pattern.parse_sequence_pattern c)
    (hM : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .mapping_pattern pattern.parse_mapping_pattern c)
    (hCl : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .class_pattern pattern.parse_class_pattern c) :
    RuleSpec st toks src .closed_pattern pattern.parse_closed_pattern b := by
  rw [parse_closed_pattern_eq]
  exact memo_rule_step st toks src .ClosedPattern pattern.closed_pattern_raw closed_pattern_dispatch_eq b
    (fun c hc => by
      rw [closed_pattern_raw_eq]
      exact closed_pattern_raw_step st toks src c (hL c hc) (hCa c hc) (hW c hc) (hV c hc) (hG c hc)
        (hS c hc) (hM c hc) (hCl c hc))

end seedbed_python.parser
