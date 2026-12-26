import Proofs.CheckBase
import Proofs.CheckConvSpec
import Proofs.Lexical.Decode
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

theorem conversion_name_ok_eq (source : Slice U8) (tok : token.Token) :
    check.conversion_name_ok source tok ⦃ b =>
      b = Spec.Check.conversionNameOk (parser.specSrc source) (parser.specTok tok) ⦄ := by
  unfold check.conversion_name_ok
  step with lexer.name.conversion_letter_eq source tok.range.start as ⟨pair, hl⟩
  obtain ⟨letter, width⟩ := pair
  simp only [parser.specTok, Spec.Check.conversionNameOk, ← hl]
  split
  next hgt =>
    have hgt' : tok.range.«end».val > tok.range.start.val := by scalar_tac
    step as ⟨i, hi⟩
    split
    next he =>
      have hw : tok.range.«end».val - tok.range.start.val = width.val := by rw [← hi, he]
      simp only [hgt', decide_true, hw, beq_self_eq_true, Bool.true_and]
      split
      next hs =>
        simp [hs]
      next hs =>
        split
        next hr =>
          simp [hr]
        next hr =>
          have ns : letter.val ≠ 115 := fun e => hs (UScalar.eq_of_val_eq e)
          have nr : letter.val ≠ 114 := fun e => hr (UScalar.eq_of_val_eq e)
          simp [ns, nr, u8_eq_iff, beq_eq_decide]
    next he =>
      have hw : tok.range.«end».val - tok.range.start.val ≠ width.val := by
        rw [← hi]
        exact fun e => he (UScalar.eq_of_val_eq e)
      simp [hw]
  next hgt =>
    have hgt' : ¬ tok.range.«end».val > tok.range.start.val := by scalar_tac
    simp [hgt']


theorem conversion_follows_eq (source : Slice U8) (tok : token.Token) (bang : check.Bang) :
    check.conversion_follows source tok bang ⦃ b =>
      b = follows (parser.specSrc source) bang.stop.val (parser.specTok tok) ⦄ := by
  unfold check.conversion_follows
  step with kind_eq_Name as ⟨b, hb⟩
  split
  next hN =>
    split
    next hs =>
      step with conversion_name_ok_eq source tok as ⟨c, hc⟩
      have hN' : tok.kind = token.TokenKind.Name := by simpa using hb.symm.trans hN
      simp [follows, parser.specTok, hN', hc, hs]
    next hs =>
      have hN' : tok.kind = token.TokenKind.Name := by simpa using hb.symm.trans hN
      have : tok.range.start.val ≠ bang.stop.val := fun e => hs (UScalar.eq_of_val_eq e)
      simp [follows, parser.specTok, hN', this]
  next hN =>
    have : ¬ tok.kind = token.TokenKind.Name := by
      intro e; apply hN; rw [hb]; simp [e]
    simp [follows, parser.specTok, this, beq_eq_decide]

def BangInv (st : Option Nat) (bang : check.Bang) : Prop :=
  match st with
  | none => bang.waiting = false
  | some s => bang.waiting = true ∧ bang.stop.val = s

theorem conversion_step_eq (source : Slice U8) (t : token.Token) (bang : check.Bang)
    (st : Option Nat) (hinv : BangInv st bang) :
    check.conversion_step source t bang ⦃ r =>
      (Spec.isSignificant (parser.specTok t) = false → r = .Ok bang) ∧
      (Spec.isSignificant (parser.specTok t) = true →
        (convStep (parser.specSrc source) st (parser.specTok t) = none →
          ∃ o, r = .Err (.InvalidSyntax o)) ∧
        (∀ st', convStep (parser.specSrc source) st (parser.specTok t) = some st' →
          ∃ b', r = .Ok b' ∧ BangInv st' b')) ⦄ := by
  unfold check.conversion_step
  step with is_significant_eq as ⟨b, hb⟩
  have hb' : b = Spec.isSignificant (parser.specTok t) := by
    rw [hb]; rfl
  split
  next hs =>
    have hsg : Spec.isSignificant (parser.specTok t) = true := hb'.symm.trans hs
    cases st with
    | some s =>
      obtain ⟨hw, hst⟩ := hinv
      simp only [hw, ↓reduceIte]
      step with conversion_follows_eq source t bang as ⟨b1, hb1⟩
      rw [hst] at hb1
      split
      next hf =>
        have hc : convStep (parser.specSrc source) (some s) (parser.specTok t) = some none := by
          simp [convStep, ← hb1, hf]
        simp only [WP.spec_ok]
        refine ⟨fun h => by simp_all, fun _ => ⟨fun h => by simp [hc] at h, fun st' h => ?_⟩⟩
        rw [hc] at h
        cases h
        exact ⟨_, rfl, rfl⟩
      next hf =>
        have hc : convStep (parser.specSrc source) (some s) (parser.specTok t) = none := by
          have : b1 = false := by simpa using hf
          simp [convStep, ← hb1, this]
        step with refuse_eq t.range.start as ⟨pe, hpe⟩
        refine ⟨fun h => by simp_all, fun _ => ⟨fun _ => ⟨t.range.start, by rw [hpe]⟩, fun st' h => ?_⟩⟩
        rw [hc] at h
        cases h
    | none =>
      have hw : bang.waiting = false := hinv
      simp only [hw, Bool.false_eq_true, ↓reduceIte]
      step with kind_eq_Exclamation as ⟨b1, hb1⟩
      split
      next hE =>
        have hk : t.kind = token.TokenKind.Exclamation := by simpa using hb1.symm.trans hE
        simp only [WP.spec_ok]
        refine ⟨by simp_all, fun _ => ⟨by simp [convStep, parser.specTok, hk], ?_⟩⟩
        intro st' h
        simp only [convStep, parser.specTok, hk, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨_, rfl, rfl, rfl⟩
      next hE =>
        have hk : ¬ t.kind = token.TokenKind.Exclamation := by
          intro e; apply hE; rw [hb1]; simp [e]
        simp only [WP.spec_ok]
        refine ⟨by simp_all, fun _ => ⟨by simp [convStep, parser.specTok, hk, beq_eq_decide], ?_⟩⟩
        intro st' h
        simp only [convStep, parser.specTok, beq_eq_decide, hk, decide_false, Bool.false_eq_true,
          ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨_, rfl, hinv⟩
  next hs =>
    simp only [WP.spec_ok]
    have : Spec.isSignificant (parser.specTok t) = false := by
      rw [← hb']; simpa using hs
    refine ⟨fun _ => ?_, fun h => by simp_all⟩
    trivial


theorem conv_loop_aux (source : Slice U8) (tokens : Slice token.Token)
    (n : Nat) :
    ∀ (index : Usize) (bang : check.Bang) (st : Option Nat), tokens.length - index.val = n →
    index.val ≤ tokens.length → BangInv st bang →
    check.check_conversions_loop source tokens bang index ⦃ r =>
      CheckResult (convBad (parser.specSrc source) st (sigDrop tokens index.val) = true) r ⦄ := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro index bang st hn hi hinv
  unfold check.check_conversions_loop
  dsimp only
  split
  next hlt =>
    step as ⟨t, ht⟩
    step with conversion_step_eq source t bang st hinv as ⟨r, h1, h2⟩
    have hd := sigDrop_cons tokens index.val t (by scalar_tac) (by rw [ht])
    rcases r with b' | e
    · step with core.result.Result.Insts.CoreOpsTry.branch_Ok.spec as ⟨cf, hcf⟩
      subst hcf
      step as ⟨index1, hindex1⟩
      by_cases hs : Spec.isSignificant (parser.specTok t) = true
      · have h2' := h2 hs
        cases hc : convStep (parser.specSrc source) st (parser.specTok t) with
        | none =>
          obtain ⟨o, ho⟩ := h2'.1 hc
          cases ho
        | some st' =>
          obtain ⟨b2, hr2, hinv2⟩ := h2'.2 st' hc
          cases hr2
          step with ih _ (by scalar_tac) index1 b' st' rfl (by scalar_tac) hinv2 as ⟨r, hr⟩
          rw [hd]
          simp only [hs, ↓reduceIte, convBad, hc, List.singleton_append]
          rw [hindex1] at hr
          exact hr
      · have hs' : Spec.isSignificant (parser.specTok t) = false := Bool.eq_false_iff.mpr hs
        have hr := h1 hs'
        cases hr
        step with ih _ (by scalar_tac) index1 bang st rfl (by scalar_tac) hinv as ⟨r, hr⟩
        rw [hd]
        simp only [hs', Bool.false_eq_true, ↓reduceIte, List.nil_append]
        rw [hindex1] at hr
        exact hr
    · step with core.result.Result.Insts.CoreOpsTry.branch_Err.spec as ⟨cf, hcf⟩
      subst hcf
      step with from_residual_err as ⟨r, hr⟩
      subst hr
      by_cases hs : Spec.isSignificant (parser.specTok t) = true
      · have h2' := h2 hs
        cases hc : convStep (parser.specSrc source) st (parser.specTok t) with
        | none =>
          apply CheckResult.err
          · rw [hd]
            simp [hs, convBad, hc]
          · obtain ⟨o, ho⟩ := h2'.1 hc
            cases ho
            exact ⟨o, rfl⟩
        | some st' =>
          obtain ⟨b2, hr2, _⟩ := h2'.2 st' hc
          cases hr2
      · have hs' : Spec.isSignificant (parser.specTok t) = false := Bool.eq_false_iff.mpr hs
        have hr := h1 hs'
        cases hr
  next hge =>
    rw [sigDrop_end tokens index.val (by scalar_tac)]
    cases st with
    | none =>
      have hw : bang.waiting = false := hinv
      simp only [hw, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact CheckResult.ok (fun h => Bool.false_ne_true h)
    | some s =>
      have hw : bang.waiting = true := hinv.1
      simp only [hw, ↓reduceIte]
      step as ⟨pe, hpe⟩
      exact CheckResult.err rfl _ ⟨_, hpe⟩


theorem check_conversions_correct (source : Slice U8) (tokens : Slice token.Token) :
    check.check_conversions source tokens ⦃ r =>
      CheckResult (Spec.conversion (parser.specSrc source) (sigToks tokens)) r ⦄ := by
  unfold check.check_conversions
  step with conv_loop_aux source tokens _ 0#usize ⟨false, 0#usize⟩ none rfl (by scalar_tac)
    (show (false : Bool) = false from rfl) as ⟨r, hr⟩
  rw [sigDrop_zero] at hr
  exact hr.congr (conv_main _ _).1

end seedbed_python.checkpass
