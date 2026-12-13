import Proofs.Parser.Prefix
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def notAlt : RuleFn :=
  viaDescend (prefixFn .KwNot (fun v => .Expr (.UnaryOp .Not v)) expression.parse_inversion)

theorem parse_inversion_eq : expression.parse_inversion = viaDescend (memoBody .Inversion) := by
  funext src s pos x
  unfold expression.parse_inversion viaDescend memoBody
  rfl

theorem unary_not_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    expression.unary src s pos x .Not = notAlt src s pos x := by
  unfold expression.unary notAlt viaDescend prefixFn
  simp [expression.unary_token, expression.unary_operator]
  rfl

theorem inversion_raw_eq : expression.inversion_raw = orElse notAlt expression.parse_comparison := by
  funext src s pos x
  unfold expression.inversion_raw orElse
  rw [unary_not_eq]
  rfl

theorem inversion_dispatch_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    memo_dispatch src s pos x .Inversion = expression.inversion_raw src s pos x := by
  unfold memo_dispatch
  rfl

theorem inversion_body :
    ∀ st : Spec.Stubs, (Spec.grammar st).body .inversion =
      .choice ([preAlt .KwNot .inversion] ++ [passAlt .comparison]) := fun _ => rfl

theorem inversion_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .inversion = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem inversion_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hI : ∀ c, c.val + 1 = x.val → RuleSpec st toks src .inversion expression.parse_inversion c)
    (hC : RuleSpec st toks src .comparison expression.parse_comparison x) :
    RawSpec st toks src .inversion expression.inversion_raw x := by
  intro seeds s pos he hfit hg hp hml hm hms
  rw [inversion_raw_eq]
  by_cases hx : x.val = 0
  · exact raw_zero st toks src seeds _ _ x pos s hx hg
      (orElse_zero _ _ src s pos x (viaDescend_zero _ src s pos x hx))
  · refine raw_of_alt st toks src seeds .inversion _ x pos s _ (fun n => ?_) hg hml hm hms
      (orElse_spec st toks src seeds pos x notAlt _ _ _ ((x.val + 1) / 2 - 1) 0 _
        (cx_mono st (specSrc src) (specToks toks) pos.val (preAlt .KwNot .inversion)) ?_ (last_spec st toks src seeds pos x _ _ _ 1 _ (pass_alt st toks src seeds
          .inversion .comparison 1 _ pos x _ ?_ (SeedsFit.lower hfit (by simp [rank])) he hp (by scalar_tac) hC)))
    · rw [chain_run st _ _ .inversion pos.val [preAlt .KwNot .inversion] (passAlt .comparison)
        (inversion_not_leftRec st) (inversion_body st) n]
      rfl
    · intro s' hg' hml' hm' hms'
      refine viaDescend_pos _ src s' pos x (by scalar_tac) (fun y hy => ?_)
      exact (prefix_alt st toks src seeds .inversion .inversion 0 expression.parse_inversion .KwNot _ _ pos y _
        (Or.inr (Or.inl rfl))
        (fun l id operand range v hid hv => unary_means l id operand .Not range v hid hv)
        (fun q v => by simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.unaryRule, Spec.unary])
        hfit he hr hp (by scalar_tac) (hI y (by scalar_tac))) s' hg' hml' hm' hms'
    · intro q v
      simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.unaryRule, Spec.passOn]

theorem parse_inversion_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hI : ∀ c, c.val + 2 = b.val → RuleSpec st toks src .inversion expression.parse_inversion c)
    (hC : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .comparison expression.parse_comparison c) :
    RuleSpec st toks src .inversion expression.parse_inversion b := by
  rw [parse_inversion_eq]
  exact memo_rule_step st toks src .Inversion expression.inversion_raw inversion_dispatch_eq b
    (fun c hc => inversion_raw_step st toks src hr c (fun d hd => hI d (by scalar_tac))
      (hC c hc))

end seedbed_python.parser
