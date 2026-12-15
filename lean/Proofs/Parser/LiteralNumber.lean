import Proofs.Parser.AtomProds
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def realNumberBody : RuleFn := tokElse .Number numProd noMatchFn

theorem parse_real_number_eq : pattern.parse_real_number = viaDescend realNumberBody := by
  funext src s pos x
  unfold pattern.parse_real_number viaDescend realNumberBody tokElse noMatchFn
  rfl

theorem real_number_body : Spec.pythonGrammar.body .real_number =
    .choice ([] ++ [.seq [.tok .Number]]) := rfl

theorem real_number_not_leftRec : Spec.pythonGrammar.leftRec .real_number = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem real_number_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize) : RawSpec toks src .real_number realNumberBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold realNumberBody
  have c0 := tok_else_spec toks src seeds pos x .Number
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp [Spec.isLayoutKind])
    numProd _ _ _ ((x.val + 1) / 2 - 1) 0 (ActQ (specSrc src) (specToks toks) .real_number pos.val) hr hp
    (fun nodes hit he' hk hm' => ⟨_, by
      simp [grammar_action, Spec.spineAction, Spec.numberAction,
        tokSpan_spec toks pos.val hp], hm'⟩)
    (num_prod toks) (noMatch_alt toks src seeds pos x _ _)
  refine raw_of_alt toks src seeds .real_number _ x pos s _ (fun n => ?_) hg hml hm hms c0
  rw [chain_run _ _ .real_number pos.val [] (.seq [.tok .Number]) (real_number_not_leftRec)
    (real_number_body) n]
  rfl

theorem parse_real_number_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks) :
    RuleSpec toks src .real_number pattern.parse_real_number b := by
  rw [parse_real_number_eq]
  exact desc_rule_step toks src .real_number realNumberBody b (fun c _ => real_number_raw_step toks src hr c)

def imaginaryNumberBody : RuleFn := tokElse .Number numProd noMatchFn

theorem parse_imaginary_number_eq : pattern.parse_imaginary_number = viaDescend imaginaryNumberBody := by
  funext src s pos x
  unfold pattern.parse_imaginary_number viaDescend imaginaryNumberBody tokElse noMatchFn
  rfl

theorem imaginary_number_body : Spec.pythonGrammar.body .imaginary_number =
    .choice ([] ++ [.seq [.tok .Number]]) := rfl

theorem imaginary_number_not_leftRec :
    Spec.pythonGrammar.leftRec .imaginary_number = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem imaginary_number_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize) : RawSpec toks src .imaginary_number imaginaryNumberBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold imaginaryNumberBody
  have c0 := tok_else_spec toks src seeds pos x .Number
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp [Spec.isLayoutKind])
    numProd _ _ _ ((x.val + 1) / 2 - 1) 0 (ActQ (specSrc src) (specToks toks) .imaginary_number pos.val) hr hp
    (fun nodes hit he' hk hm' => ⟨_, by
      simp [grammar_action, Spec.spineAction, Spec.numberAction,
        tokSpan_spec toks pos.val hp], hm'⟩)
    (num_prod toks) (noMatch_alt toks src seeds pos x _ _)
  refine raw_of_alt toks src seeds .imaginary_number _ x pos s _ (fun n => ?_) hg hml hm hms c0
  rw [chain_run _ _ .imaginary_number pos.val [] (.seq [.tok .Number]) (imaginary_number_not_leftRec)
    (imaginary_number_body) n]
  rfl

theorem parse_imaginary_number_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks) :
    RuleSpec toks src .imaginary_number pattern.parse_imaginary_number b := by
  rw [parse_imaginary_number_eq]
  exact desc_rule_step toks src .imaginary_number imaginaryNumberBody b
    (fun c _ => imaginary_number_raw_step toks src hr c)

end seedbed_python.parser
