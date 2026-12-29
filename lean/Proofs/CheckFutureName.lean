import Proofs.CheckFutureText
import Proofs.CheckFutureLetter
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

theorem is_future_feature_eq (source : Slice U8) (nm : text.TextRange) :
    check.is_future_feature source nm ⦃ r =>
      r = Spec.Check.isFutureFeature (parser.specSrc source) (parser.specSpan nm) ⦄ := by
  unfold check.is_future_feature
  step*
  all_goals simp_all [Spec.Check.isFutureFeature, wordList, Spec.Check.wordBytes, Array.to_slice, Array.make]

theorem future_name_loop_eq (source : Slice U8) (stop : Usize) (fuel : Nat)
    (acc : alloc.vec.Vec U8) (pos : Usize) (room : stop.val - pos.val ≤ fuel) :
    check.future_name_loop source stop acc pos ⦃ r =>
      r.val.map (fun b => b.val) = Spec.Check.futureTail (parser.specSrc source)
        stop.val fuel pos.val (acc.val.map (fun b => b.val)) ⦄ := by
  induction fuel generalizing acc pos with
  | zero =>
    have done : ¬ pos < stop := by scalar_tac
    unfold check.future_name_loop
    simp [done, Spec.Check.futureTail]
  | succ fuel ih =>
    unfold check.future_name_loop
    split
    next hlt =>
      have lt : pos.val < stop.val := by scalar_tac
      step with lexer.name.future_letter_eq source pos as ⟨letter, width, extra, he⟩
      simp only [Spec.Check.futureTail, lt, ↓reduceIte, ← he, List.length_map]
      split
      · have zero : width.val = 0 := by scalar_tac
        simp [zero]
      have nz : width.val ≠ 0 := by scalar_tac
      step as ⟨remaining, hr⟩
      split
      · have wide : width.val > stop.val - pos.val := by scalar_tac
        simp [wide]
      have fit : ¬ width.val > stop.val - pos.val := by scalar_tac
      split
      · have full : acc.val.length ≥ 16 := by scalar_tac
        simp [full]
      have short : ¬ acc.val.length ≥ 16 := by scalar_tac
      simp only [nz, fit, short, or_false, ↓reduceIte]
      step as ⟨v, hv⟩
      split
      · have more : extra.val ≠ 0 := by scalar_tac
        have len : v.val.length = acc.val.length + 1 := by simp [hv]
        step as ⟨v', hv'⟩
        step as ⟨p, hp⟩
        simpa [hv', hv, hp, lexer.name.futureOutput, more] using ih v' p (by scalar_tac)
      · have last : extra.val = 0 := by scalar_tac
        simp only [bind_ok]
        step as ⟨p, hp⟩
        simpa [hv, hp, lexer.name.futureOutput, last] using ih v p (by scalar_tac)
    next hge =>
      have done : ¬ pos.val < stop.val := by scalar_tac
      simp [done, Spec.Check.futureTail]

theorem future_name_eq (source : Slice U8) (nm : text.TextRange) :
    check.future_name source nm ⦃ r =>
      r.val.map (fun b => b.val) = Spec.Check.futureName (parser.specSrc source) (parser.specSpan nm) ⦄ :=
  future_name_loop_eq source nm.end _ (alloc.vec.Vec.new U8) nm.start (Nat.le_refl _)

theorem future_spelling_eq (source : Slice U8) (nm : text.TextRange) (feature : Bool) :
    check.future_spelling source nm feature ⦃ r =>
      r = Spec.Check.futureSpelling (parser.specSrc source) (parser.specSpan nm) feature ⦄ := by
  unfold check.future_spelling Spec.Check.futureSpelling
  split
  · exact is_future_feature_eq source nm
  · step as ⟨f, hf⟩
    step with text_is_eq as ⟨b, hb⟩
    simp [hb, hf, wordList, Spec.Check.wordBytes, Array.to_slice, Array.make]

theorem future_matches_eq (source : Slice U8) (nm : text.TextRange) (feature : Bool) :
    check.future_matches source nm feature ⦃ r =>
      r = Spec.Check.futureMatches (parser.specSrc source) (parser.specSpan nm) feature ⦄ := by
  unfold check.future_matches Spec.Check.futureMatches
  step with all_ascii_eq source nm.start nm.end as ⟨a, ha⟩
  simp only [parser.specSpan, ← ha]
  split
  · exact future_spelling_eq source nm feature
  · step with future_name_eq source nm as ⟨v, hv⟩
    step with future_spelling_eq as ⟨b, hb⟩
    unfold parser.specSpan at hv
    rw [← hv]
    simp [hb, parser.specSpan, parser.specSrc, alloc.vec.Vec.deref]

theorem feature_name_ok_eq (source : Slice U8) (nm : text.TextRange) :
    check.feature_name_ok source nm ⦃ r =>
      r = Spec.Check.featureNameOk (parser.specSrc source) (parser.specSpan nm) ⦄ :=
  future_matches_eq source nm true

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
      · simpa [Spec.Check.isFutureFrom] using future_matches_eq source r false
      · contradiction
    · split
      · contradiction
      · simp [Spec.Check.isFutureFrom, hl]

end seedbed_python.checkpass
