import Proofs.Parser.LiteralPatternSing
import Proofs.Parser.LiteralComplex
import Proofs.Parser.StringsStep
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem signed_alone_eq : pattern.signed_number_alone = notFollowed2Fn pattern.parse_signed_number := by
  funext src s pos x
  unfold pattern.signed_number_alone notFollowed2Fn
  rfl

def literalPatternBody : RuleFn :=
  orElseMv pattern.signed_number_alone
    (orElseMv pattern.parse_complex_number
      (orElseMv string.parse_strings
        (orElse (singletonFn .None) (orElse (singletonFn .True) (singletonFn .False)))))

theorem parse_literal_pattern_eq : pattern.parse_literal_pattern = viaDescend literalPatternBody := by
  funext src s pos x
  unfold pattern.parse_literal_pattern viaDescend literalPatternBody orElseMv orElse singletonFn
  rfl

def lpAlt1 : Spec.Peg Spec.Rule := passAlt .complex_number

def lpAlt2 : Spec.Peg Spec.Rule := passAlt .strings

theorem literal_pattern_body (st : Spec.Stubs) : (Spec.grammar st).body .literal_pattern =
    .choice ([signedAlone, lpAlt1, lpAlt2, .seq [.tok .KwNone], .seq [.tok .KwTrue]] ++
      [.seq [.tok .KwFalse]]) := rfl

theorem literal_pattern_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .literal_pattern = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem lp_actions (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p : Nat) :
    (∀ q v, (Spec.grammar st).action src toks .literal_pattern p q (.alt 0 (.seq [.val (.node v), .empty])) =
      .node (.matchValue v (Spec.extra toks p q))) ∧
    (∀ q v, (Spec.grammar st).action src toks .literal_pattern p q (.alt 1 (.seq [.val (.node v)])) =
      .node (.matchValue v (Spec.extra toks p q))) ∧
    (∀ q v, (Spec.grammar st).action src toks .literal_pattern p q (.alt 2 (.seq [.val (.node v)])) =
      .node (.matchValue v (Spec.extra toks p q))) ∧
    (∀ q j, (Spec.grammar st).action src toks .literal_pattern p q (.alt 3 (.seq [.tok j])) =
      .node (.matchSingleton .None (Spec.extra toks p q))) ∧
    (∀ q j, (Spec.grammar st).action src toks .literal_pattern p q (.alt 4 (.seq [.tok j])) =
      .node (.matchSingleton .True (Spec.extra toks p q))) ∧
    (∀ q j, (Spec.grammar st).action src toks .literal_pattern p q (.alt 5 (.seq [.tok j])) =
      .node (.matchSingleton .False (Spec.extra toks p q))) := by
  refine ⟨fun q v => ?_, fun q v => ?_, fun q v => ?_, fun q j => ?_, fun q j => ?_, fun q j => ?_⟩
  all_goals simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.literalPatternAction]

theorem literal_pattern_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hS : RuleSpec st toks src .signed_number pattern.parse_signed_number x)
    (hC : RuleSpec st toks src .complex_number pattern.parse_complex_number x)
    (hT : RuleSpec st toks src .strings string.parse_strings x) :
    RawSpec st toks src .literal_pattern literalPatternBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold literalPatternBody
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := lp_actions st (specSrc src) (specToks toks) pos.val
  refine raw_of_alt st toks src seeds .literal_pattern _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElseMv_spec st toks src seeds .literal_pattern 0 pos x _ _ _ _ ((x.val + 1) / 2 - 1)
      (fun v => .seq [.val (.node v), .empty]) hr (cx_mono st (specSrc src) (specToks toks) pos.val signedAlone) a0
      (by rw [signed_alone_eq]
          exact not_followed2_alt st toks src seeds pos x _ _ (SeedsFit.lower hfit (by decide)) he hp
            (by scalar_tac) hS)
      (orElseMv_spec st toks src seeds .literal_pattern 1 pos x _ _ _ _ ((x.val + 1) / 2 - 1)
        (fun v => .seq [.val (.node v)]) hr (cx_mono st (specSrc src) (specToks toks) pos.val lpAlt1) a1
        (ref_qv_alt st toks src seeds .complex_number _ pos x _ (by decide)
          (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hC)
        (orElseMv_spec st toks src seeds .literal_pattern 2 pos x _ _ _ _ ((x.val + 1) / 2 - 1)
          (fun v => .seq [.val (.node v)]) hr (cx_mono st (specSrc src) (specToks toks) pos.val lpAlt2) a2
          (ref_qv_alt st toks src seeds .strings _ pos x _ (by decide)
            (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hT)
          (orElse_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 3 _
            (cx_mono st (specSrc src) (specToks toks) pos.val (.seq [.tok .KwNone]))
            (sing_alt st toks src seeds .literal_pattern 3 pos x .None .KwNone .None .None _ kw_none_kind
              (by simp [Spec.isLayoutKind]) rfl rfl singleton_none hr hp a3)
            (orElse_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 4 _
              (cx_mono st (specSrc src) (specToks toks) pos.val (.seq [.tok .KwTrue]))
              (sing_alt st toks src seeds .literal_pattern 4 pos x .True .KwTrue .True .True _ kw_true_kind
                (by simp [Spec.isLayoutKind]) rfl rfl singleton_true hr hp a4)
              (last_spec st toks src seeds pos x _ _ _ 5 _
                (sing_alt st toks src seeds .literal_pattern 5 pos x .False .KwFalse .False .False _ kw_false_kind
                  (by simp [Spec.isLayoutKind]) rfl rfl singleton_false hr hp a5)))))))
  rw [chain_run st _ _ .literal_pattern pos.val
    [signedAlone, lpAlt1, lpAlt2, .seq [.tok .KwNone], .seq [.tok .KwTrue]] (.seq [.tok .KwFalse])
    (literal_pattern_not_leftRec st) (literal_pattern_body st) n]
  rfl

theorem parse_literal_pattern_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .signed_number pattern.parse_signed_number c)
    (hC : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .complex_number pattern.parse_complex_number c)
    (hT : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .strings string.parse_strings c) :
    RuleSpec st toks src .literal_pattern pattern.parse_literal_pattern b := by
  rw [parse_literal_pattern_eq]
  exact desc_rule_step st toks src .literal_pattern literalPatternBody b
    (fun c hc => literal_pattern_raw_step st toks src hr c (hS c hc) (hC c hc) (hT c hc))

end seedbed_python.parser
