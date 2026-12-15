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

def classChain (src : List Nat) (toks : List Spec.Tok) (pos n : Nat) :
    Option (Spec.Res Spec.Value) :=
  (cx src toks pos n classPeg0).bind (chooseNext 0 ((cx src toks pos n classPeg1).bind
    (chooseNext 1 ((cx src toks pos n classPeg2).bind
      (chooseNext 2 ((cx src toks pos n classPeg3).bind (chooseNext 3 (some .fail))))))))

theorem cls_body : Spec.pythonGrammar.body .class_pattern =
    .choice ([classPeg0, classPeg1, classPeg2] ++ [classPeg3]) := rfl

theorem cls_not_leftRec :
    Spec.pythonGrammar.leftRec .class_pattern = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem class_alt_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .class_pattern seeds pos.val) (he : EndsEof toks) (hr : Room toks)
    (hp : pos.val < toks.val.length)
    (hT : RuleSpec toks src .name_or_attr pattern.parse_name_or_attr x)
    (hL : ListSpec toks src .positional_patterns pattern.parse_positional_patterns x)
    (hK : SpecG toks src .keyword_patterns pattern.parse_keyword_patterns x) :
    AltSpec toks src seeds pos classRaw x (classChain (specSrc src) (specToks toks) pos.val) f
      (ActQ (specSrc src) (specToks toks) .class_pattern pos.val) :=
  orElse_spec toks src seeds pos x _ _ _ _ f 0 _
    (cx_mono (specSrc src) (specToks toks) pos.val classPeg0)
    (class_without_arguments_alt toks src seeds pos x f hf hfit he hr hp hT)
    (orElse_spec toks src seeds pos x _ _ _ _ f 1 _
      (cx_mono (specSrc src) (specToks toks) pos.val classPeg1)
      (class_positional_alt toks src seeds pos x f hf hfit he hr hp hT hL)
      (orElse_spec toks src seeds pos x _ _ _ _ f 2 _
        (cx_mono (specSrc src) (specToks toks) pos.val classPeg2)
        (class_keywords_alt toks src seeds pos x f hf hfit he hr hp hT hK)
        (last_spec toks src seeds pos x _ _ _ 3 _
          (class_positional_keywords_alt toks src seeds pos x f hf hfit he hr hp hT hL hK))))

theorem class_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hT : RuleSpec toks src .name_or_attr pattern.parse_name_or_attr x)
    (hL : ListSpec toks src .positional_patterns pattern.parse_positional_patterns x)
    (hK : SpecG toks src .keyword_patterns pattern.parse_keyword_patterns x) :
    RawSpec toks src .class_pattern classRaw x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt toks src seeds .class_pattern classRaw x pos s
    (classChain (specSrc src) (specToks toks) pos.val) (fun n => ?_) hg hml hm hms
    (class_alt_spec toks src seeds pos x _ (by scalar_tac) hfit he hr hp hT hL hK)
  rw [chain_run _ _ .class_pattern pos.val [classPeg0, classPeg1, classPeg2] classPeg3
    (cls_not_leftRec) (cls_body) n]
  rfl

theorem parse_class_pattern_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hT : ∀ c, c.val + 1 = b.val →
      RuleSpec toks src .name_or_attr pattern.parse_name_or_attr c)
    (hL : ∀ c, c.val + 1 = b.val →
      ListSpec toks src .positional_patterns pattern.parse_positional_patterns c)
    (hK : ∀ c, c.val + 1 = b.val →
      SpecG toks src .keyword_patterns pattern.parse_keyword_patterns c) :
    RuleSpec toks src .class_pattern pattern.parse_class_pattern b := by
  rw [parse_class_pattern_eq]
  exact desc_rule_step toks src .class_pattern classRaw b
    (fun c hc => class_raw_step toks src hr c (hT c hc) (hL c hc) (hK c hc))

end seedbed_python.parser
