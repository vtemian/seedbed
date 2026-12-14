import Proofs.Parser.FstringFieldClose
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem spec_action_of_matched (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (R : Spec.Rule)
    (p q : Nat) (x : Spec.Value) (hl : (Spec.grammar st).leftRec R = false)
    (h : SpecAns st src toks R p (.matched x q)) :
    ∃ t, (Spec.grammar st).action src toks R p q t = x := by
  obtain ⟨n₀, hn⟩ := h
  have h1 := hn (n₀ + 1) (Nat.le_succ _)
  unfold Spec.parseRule at h1
  rw [Option.map_eq_some_iff] at h1
  obtain ⟨res, hres, hout⟩ := h1
  rw [Spec.run_succ, hl] at hres
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hres
  obtain ⟨r0, _, hr0⟩ := hres
  cases r0 with
  | ok t q' =>
    simp only [Spec.ruleRes] at hr0
    subst hr0
    simp only [Spec.Res.outcome, Spec.Outcome.matched.injEq] at hout
    obtain ⟨rfl, rfl⟩ := hout
    exact ⟨t, rfl⟩
  | fail => simp [Spec.ruleRes] at hr0; subst hr0; simp [Spec.Res.outcome] at hout
  | cutFail => simp [Spec.ruleRes] at hr0; subst hr0; simp [Spec.Res.outcome] at hout
  | error => simp [Spec.ruleRes] at hr0; subst hr0; simp [Spec.Res.outcome] at hout

theorem conv_spanned (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q : Nat) (v : Spec.Node)
    (h : SpecAns st src toks .fstring_conversion p (.matched (.node v) q)) : Spanned v := by
  obtain ⟨t, ht⟩ := spec_action_of_matched st src toks _ p q _ (by
    simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]) h
  simp only [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.fstringConversionAction, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at ht
  split at ht
  · cases ht; trivial
  · exact absurd ht (by simp)

theorem fmt_spanned (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q : Nat) (v : Spec.Node)
    (h : SpecAns st src toks .fstring_full_format_spec p (.matched (.node v) q)) : Spanned v := by
  obtain ⟨t, ht⟩ := spec_action_of_matched st src toks _ p q _ (by
    simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]) h
  simp only [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.fullFormatSpecAction, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at ht
  split at ht
  · split at ht <;> (cases ht; trivial)
  · exact absurd ht (by simp)

end seedbed_python.parser
