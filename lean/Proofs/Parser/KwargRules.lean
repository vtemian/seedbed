import Proofs.Parser.NamedKeyword
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def kwargOrStarredBody : RuleFn :=
  orElse argument.named_keyword argument.parse_starred_expression

def doubleStarredFn : RuleFn :=
  prefixFn .DoubleStar (fun v => .Keyword ⟨none, v⟩) expression.parse_expression

def kwargOrDoubleStarredBody : RuleFn :=
  orElse argument.named_keyword doubleStarredFn

theorem parse_kwarg_or_starred_eq :
    argument.parse_kwarg_or_starred = viaDescend kwargOrStarredBody := by
  funext src s pos x
  unfold argument.parse_kwarg_or_starred viaDescend kwargOrStarredBody orElse
  rfl

theorem parse_kwarg_or_double_starred_eq :
    argument.parse_kwarg_or_double_starred = viaDescend kwargOrDoubleStarredBody := by
  funext src s pos x
  unfold argument.parse_kwarg_or_double_starred viaDescend kwargOrDoubleStarredBody orElse
    doubleStarredFn prefixFn
  rfl

theorem kwarg_or_starred_body :
    Spec.pythonGrammar.body .kwarg_or_starred =
      .choice ([preAlt2 .Name .Equal .expression] ++ [passAlt .starred_expression]) := rfl

theorem kwarg_or_double_starred_body :
    Spec.pythonGrammar.body .kwarg_or_double_starred =
      .choice ([preAlt2 .Name .Equal .expression] ++ [preAlt .DoubleStar .expression]) := rfl

theorem kwarg_or_starred_not_leftRec :
    Spec.pythonGrammar.leftRec .kwarg_or_starred = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem kwarg_or_double_starred_not_leftRec :
    Spec.pythonGrammar.leftRec .kwarg_or_double_starred = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem named_action_ok (toks : alloc.vec.Vec token.Token) (R : Spec.Rule) (p : Nat)
    (hR : R = .kwarg_or_starred ∨ R = .kwarg_or_double_starred) (q : Nat) (v : Spec.Node) :
    Spec.pythonGrammar.action (specSrc src) (specToks toks) R p q
      (.alt 0 (.seq [.tok p, .tok (p + 1), .val (.node v)])) =
        .node (.keyword (some (Spec.tokSpan (specToks toks) p)) v (Spec.extra (specToks toks) p q)) := by
  rcases hR with rfl | rfl <;>
    simp [grammar_action, Spec.spineAction,
      Spec.kwargOrStarredAction, Spec.kwargOrDoubleStarredAction]

theorem kwarg_or_starred_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hE : RuleSpec toks src .expression expression.parse_expression x)
    (hS : RuleSpec toks src .starred_expression argument.parse_starred_expression x) :
    RawSpec toks src .kwarg_or_starred kwargOrStarredBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold kwargOrStarredBody
  refine raw_of_alt toks src seeds .kwarg_or_starred _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec toks src seeds pos x argument.named_keyword _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono (specSrc src) (specToks toks) pos.val (preAlt2 .Name .Equal .expression))
      (named_keyword_alt toks src seeds .kwarg_or_starred 0 pos x _
        (fun q v => named_action_ok toks _ pos.val (Or.inl rfl) q v)
        hfit he hr hp (by scalar_tac) hE)
      (last_spec toks src seeds pos x _ _ _ 1 _ (pass_alt toks src seeds
        .kwarg_or_starred .starred_expression 1 _ pos x _
        (fun q v => by simp [grammar_action, Spec.spineAction,
          Spec.kwargOrStarredAction, Spec.passOn])
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hS)))
  rw [chain_run _ _ .kwarg_or_starred pos.val [preAlt2 .Name .Equal .expression] (passAlt .starred_expression)
    (kwarg_or_starred_not_leftRec) (kwarg_or_starred_body) n]
  rfl

theorem kwarg_or_double_starred_raw_step (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (hr : Room toks) (x : Usize)
    (hE : RuleSpec toks src .expression expression.parse_expression x) :
    RawSpec toks src .kwarg_or_double_starred kwargOrDoubleStarredBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold kwargOrDoubleStarredBody
  refine raw_of_alt toks src seeds .kwarg_or_double_starred _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec toks src seeds pos x argument.named_keyword _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono (specSrc src) (specToks toks) pos.val (preAlt2 .Name .Equal .expression))
      (named_keyword_alt toks src seeds .kwarg_or_double_starred 0 pos x _
        (fun q v => named_action_ok toks _ pos.val (Or.inr rfl) q v)
        hfit he hr hp (by scalar_tac) hE)
      (last_spec toks src seeds pos x _ _ _ 1 _
        (prefix_alt toks src seeds .kwarg_or_double_starred .expression 1 expression.parse_expression
          .DoubleStar _ (fun v spn => .keyword none v spn) pos x _ (Or.inr (Or.inr (Or.inr rfl)))
          (fun l id operand range v hid hv => by
            simpa using keyword_means l id operand none range v hid hv)
          (fun q v => by simp [grammar_action, Spec.spineAction,
            Spec.kwargOrDoubleStarredAction])
          hfit he hr hp (by scalar_tac) hE)))
  rw [chain_run _ _ .kwarg_or_double_starred pos.val [preAlt2 .Name .Equal .expression]
    (preAlt .DoubleStar .expression)
    (kwarg_or_double_starred_not_leftRec) (kwarg_or_double_starred_body) n]
  rfl

theorem parse_kwarg_or_starred_step (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hE : ∀ c, c.val + 1 = b.val → RuleSpec toks src .expression expression.parse_expression c)
    (hS : ∀ c, c.val + 1 = b.val →
      RuleSpec toks src .starred_expression argument.parse_starred_expression c) :
    RuleSpec toks src .kwarg_or_starred argument.parse_kwarg_or_starred b := by
  rw [parse_kwarg_or_starred_eq]
  exact desc_rule_step toks src .kwarg_or_starred _ b
    (fun c hc => kwarg_or_starred_raw_step toks src hr c (hE c hc) (hS c hc))

theorem parse_kwarg_or_double_starred_step (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hE : ∀ c, c.val + 1 = b.val → RuleSpec toks src .expression expression.parse_expression c) :
    RuleSpec toks src .kwarg_or_double_starred argument.parse_kwarg_or_double_starred b := by
  rw [parse_kwarg_or_double_starred_eq]
  exact desc_rule_step toks src .kwarg_or_double_starred _ b
    (fun c hc => kwarg_or_double_starred_raw_step toks src hr c (hE c hc))

end seedbed_python.parser
