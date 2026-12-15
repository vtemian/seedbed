import Proofs.Parser.FstringSpanned
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem tfmt_spanned (src : List Nat) (toks : List Spec.Tok) (p q : Nat) (v : Spec.Node)
    (h : SpecAns src toks .tstring_full_format_spec p (.matched (.node v) q)) : Spanned v := by
  obtain ⟨t, ht⟩ := spec_action_of_matched src toks _ p q _ (by
    simp [grammar_leftRec, Spec.Rule.leftRecursive]) h
  simp only [grammar_action, Spec.spineAction,
    Spec.tstringFullFormatSpecAction] at ht
  split at ht
  · split at ht <;> (cases ht; trivial)
  · exact absurd ht (by simp)

end seedbed_python.parser
