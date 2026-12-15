import Proofs.Parser.PatClassAlts
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def classRaw : RuleFn := orElse classAlt0 (orElse classAlt1 (orElse classAlt2 classAlt3))

theorem parse_class_pattern_eq : pattern.parse_class_pattern = viaDescend classRaw := by
  funext src s pos x
  unfold pattern.parse_class_pattern viaDescend classRaw orElse
  simp only [class_without_arguments_eq, class_positional_eq, class_keywords_eq,
    class_positional_keywords_eq]
  rfl

def classChain (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (pos n : Nat) :
    Option (Spec.Res Spec.Value) :=
  (cx st src toks pos n classPeg0).bind (chooseNext 0 ((cx st src toks pos n classPeg1).bind
    (chooseNext 1 ((cx st src toks pos n classPeg2).bind
      (chooseNext 2 ((cx st src toks pos n classPeg3).bind (chooseNext 3 (some .fail))))))))

theorem cls_body (st : Spec.Stubs) : (Spec.grammar st).body .class_pattern =
    .choice ([classPeg0, classPeg1, classPeg2] ++ [classPeg3]) := rfl

theorem cls_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .class_pattern = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem class_alt_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .class_pattern seeds pos.val) (he : EndsEof toks) (hr : Room toks)
    (hp : pos.val < toks.val.length)
    (hT : RuleSpec st toks src .name_or_attr pattern.parse_name_or_attr x)
    (hL : ListSpec st toks src .positional_patterns pattern.parse_positional_patterns x)
    (hK : SpecG st toks src .keyword_patterns pattern.parse_keyword_patterns x) :
    AltSpec st toks src seeds pos classRaw x (classChain st (specSrc src) (specToks toks) pos.val) f
      (ActQ st (specSrc src) (specToks toks) .class_pattern pos.val) :=
  orElse_spec st toks src seeds pos x _ _ _ _ f 0 _
    (cx_mono st (specSrc src) (specToks toks) pos.val classPeg0)
    (class_without_arguments_alt st toks src seeds pos x f hf hfit he hr hp hT)
    (orElse_spec st toks src seeds pos x _ _ _ _ f 1 _
      (cx_mono st (specSrc src) (specToks toks) pos.val classPeg1)
      (class_positional_alt st toks src seeds pos x f hf hfit he hr hp hT hL)
      (orElse_spec st toks src seeds pos x _ _ _ _ f 2 _
        (cx_mono st (specSrc src) (specToks toks) pos.val classPeg2)
        (class_keywords_alt st toks src seeds pos x f hf hfit he hr hp hT hK)
        (last_spec st toks src seeds pos x _ _ _ 3 _
          (class_positional_keywords_alt st toks src seeds pos x f hf hfit he hr hp hT hL hK))))

theorem class_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hT : RuleSpec st toks src .name_or_attr pattern.parse_name_or_attr x)
    (hL : ListSpec st toks src .positional_patterns pattern.parse_positional_patterns x)
    (hK : SpecG st toks src .keyword_patterns pattern.parse_keyword_patterns x) :
    RawSpec st toks src .class_pattern classRaw x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .class_pattern classRaw x pos s
    (classChain st (specSrc src) (specToks toks) pos.val) (fun n => ?_) hg hml hm hms
    (class_alt_spec st toks src seeds pos x _ (by scalar_tac) hfit he hr hp hT hL hK)
  rw [chain_run st _ _ .class_pattern pos.val [classPeg0, classPeg1, classPeg2] classPeg3
    (cls_not_leftRec st) (cls_body st) n]
  rfl

theorem parse_class_pattern_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hT : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .name_or_attr pattern.parse_name_or_attr c)
    (hL : ∀ c, c.val + 1 = b.val →
      ListSpec st toks src .positional_patterns pattern.parse_positional_patterns c)
    (hK : ∀ c, c.val + 1 = b.val →
      SpecG st toks src .keyword_patterns pattern.parse_keyword_patterns c) :
    RuleSpec st toks src .class_pattern pattern.parse_class_pattern b := by
  rw [parse_class_pattern_eq]
  exact desc_rule_step st toks src .class_pattern classRaw b
    (fun c hc => class_raw_step st toks src hr c (hT c hc) (hL c hc) (hK c hc))

end seedbed_python.parser
