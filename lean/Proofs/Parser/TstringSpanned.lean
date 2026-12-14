import Proofs.Parser.FstringSpanned
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem tfmt_spanned (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q : Nat) (v : Spec.Node)
    (h : SpecAns st src toks .tstring_full_format_spec p (.matched (.node v) q)) : Spanned v := by
  obtain ⟨t, ht⟩ := spec_action_of_matched st src toks _ p q _ (by
    simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]) h
  simp only [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.tstringFullFormatSpecAction, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at ht
  split at ht
  · split at ht <;> (cases ht; trivial)
  · exact absurd ht (by simp)

end seedbed_python.parser
