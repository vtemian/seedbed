import Proofs.CheckFutureText
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

theorem is_future_feature_eq (source : Slice U8) (nm : text.TextRange) :
    check.is_future_feature source nm ⦃ r =>
      r = Spec.Check.isFutureFeature (parser.specSrc source) (parser.specSpan nm) ⦄ := by
  unfold check.is_future_feature
  step*
  all_goals simp_all [Spec.Check.isFutureFeature, wordList, Spec.Check.wordBytes, Array.to_slice, Array.make]

theorem feature_name_ok_eq (source : Slice U8) (nm : text.TextRange) :
    check.feature_name_ok source nm ⦃ r =>
      r = Spec.Check.featureNameOk (parser.specSrc source) (parser.specSpan nm) ⦄ := by
  unfold check.feature_name_ok
  step with all_ascii_eq source nm.start nm.end as ⟨a, ha⟩
  unfold Spec.Check.featureNameOk
  split
  next h =>
    rw [h] at ha
    step with is_future_feature_eq as ⟨f, hf⟩
    simp [parser.specSpan, ← ha, hf]
  next h =>
    have h' : a = false := by simpa using h
    rw [h'] at ha
    simp [parser.specSpan, ← ha]

theorem is_future_module_eq (source : Slice U8) (m : Option text.TextRange) (l : U32)
    (names : List Spec.Node) (sp : Spec.Span) :
    check.is_future_module source m (some l) ⦃ r =>
      r = Spec.Check.isFutureFrom (parser.specSrc source)
        (.importFrom (m.map parser.specSpan) names l.val sp) ⦄ := by
  unfold check.is_future_module
  cases m with
  | none => simp [Spec.Check.isFutureFrom]
  | some r =>
    dsimp only
    by_cases hl : l.val = 0
    · have e : l = 0#u32 := UScalar.eq_of_val_eq (by simpa using hl)
      subst e
      split
      · step as ⟨f, hf⟩
        step with text_is_eq as ⟨b, hb⟩
        simp [Spec.Check.isFutureFrom, hb, hf, wordList, Spec.Check.wordBytes, Array.to_slice,
          Array.make]
      · contradiction
    · split
      · contradiction
      · simp [Spec.Check.isFutureFrom, hl]

end seedbed_python.checkpass
