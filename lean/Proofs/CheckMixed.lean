import Proofs.CheckBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

def pairBad (src : List Nat) (x y : Spec.Tok) : Bool :=
  Spec.Check.isStringEnd x.kind && Spec.Check.isStringStart y.kind &&
    Spec.Check.isBytesLiteral src x != Spec.Check.isBytesLiteral src y

def pairBadOpt (src : List Nat) : Option Spec.Tok → Spec.Tok → Bool
  | none, _ => false
  | some x, y => pairBad src x y

def chainBad (src : List Nat) (prev : Option Spec.Tok) : List Spec.Tok → Bool
  | [] => false
  | y :: r => pairBadOpt src prev y || chainBad src (some y) r

def RunInv (src : List Nat) (prev : Option Spec.Tok) (run : check.Run) : Prop :=
  match prev with
  | none => run.«open» = false ∧ run.bytes = false
  | some x => run.«open» = Spec.Check.isStringEnd x.kind ∧ run.bytes = Spec.Check.isBytesLiteral src x

theorem mixedAt_cons_cons (src : List Nat) (x y : Spec.Tok) (r : List Spec.Tok) (i : Nat) :
    Spec.Check.mixedAt src (x :: y :: r) (i + 1) = Spec.Check.mixedAt src (y :: r) i := by
  simp [Spec.Check.mixedAt]

theorem mixedAt_zero (src : List Nat) (x y : Spec.Tok) (r : List Spec.Tok) :
    Spec.Check.mixedAt src (x :: y :: r) 0 = pairBad src x y := by
  simp [Spec.Check.mixedAt, pairBad]

theorem mixed_iff_chain (src : List Nat) (y : Spec.Tok) (r : List Spec.Tok) :
    (∃ i, i < (y :: r).length ∧ Spec.Check.mixedAt src (y :: r) i = true) ↔
      chainBad src (some y) r = true := by
  induction r generalizing y with
  | nil =>
    simp [chainBad, Spec.Check.mixedAt]
  | cons z r ih =>
    rw [chainBad, pairBadOpt]
    constructor
    · rintro ⟨i, hi, h⟩
      cases i with
      | zero =>
        rw [mixedAt_zero] at h
        simp [h]
      | succ i =>
        rw [mixedAt_cons_cons] at h
        have := (ih z).mp ⟨i, by simp at hi ⊢; scalar_tac, h⟩
        simp [this]
    · intro h
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact ⟨0, by simp, by rw [mixedAt_zero]; exact h⟩
      · obtain ⟨i, hi, hm⟩ := (ih z).mpr h
        exact ⟨i + 1, by simp at hi ⊢; scalar_tac, by rw [mixedAt_cons_cons]; exact hm⟩

theorem mixedBytes_iff (src : List Nat) (L : List Spec.Tok) :
    Spec.mixedBytes src L ↔ chainBad src none L = true := by
  cases L with
  | nil => simp [Spec.mixedBytes, chainBad]
  | cons y r =>
    rw [chainBad, pairBadOpt, Bool.false_or]
    exact mixed_iff_chain src y r


theorem mixed_step_eq (source : Slice U8) (t : token.Token) (run : check.Run)
    (prev : Option Spec.Tok) (hinv : RunInv (parser.specSrc source) prev run) :
    check.mixed_step source t run ⦃ r =>
      (Spec.isSignificant (parser.specTok t) = false → r = .Ok run) ∧
      (Spec.isSignificant (parser.specTok t) = true →
        (pairBadOpt (parser.specSrc source) prev (parser.specTok t) = true →
          ∃ o, r = .Err (.InvalidSyntax o)) ∧
        (pairBadOpt (parser.specSrc source) prev (parser.specTok t) = false →
          ∃ run', r = .Ok run' ∧
            RunInv (parser.specSrc source) (some (parser.specTok t)) run')) ⦄ := by
  unfold check.mixed_step
  step with is_significant_eq as ⟨b, hb⟩
  have hb' : b = Spec.isSignificant (parser.specTok t) := by
    rw [hb]; rfl
  split
  next hs =>
    step with is_bytes_literal_eq source t as ⟨bytes, hbytes⟩
    cases prev with
    | none =>
      obtain ⟨ho, hby⟩ := hinv
      simp only [ho, Bool.false_eq_true, ↓reduceIte]
      step with is_string_end_eq t.kind as ⟨b1, hb1⟩
      refine ⟨by simp_all, fun _ => ⟨by simp [pairBadOpt], fun _ => ⟨_, rfl, ?_⟩⟩⟩
      simp [RunInv, hb1, hbytes, parser.specTok]
    | some x =>
      obtain ⟨ho, hby⟩ := hinv
      rw [ho]
      have hsg : Spec.isSignificant (parser.specTok t) = true := hb'.symm.trans hs
      split
      next hE =>
        step with is_string_start_eq t.kind as ⟨b1, hb1⟩
        split
        next hS =>
          split
          next hne =>
            step with refuse_eq t.range.start as ⟨pe, hpe⟩
            simp_all [pairBadOpt, pairBad, parser.specTok]
          next hne =>
            step with is_string_end_eq t.kind as ⟨b2, hb2⟩
            simp_all [pairBadOpt, pairBad, RunInv, parser.specTok]
        next hS =>
          step with is_string_end_eq t.kind as ⟨b2, hb2⟩
          simp_all [pairBadOpt, pairBad, RunInv, parser.specTok]
      next hE =>
        step with is_string_end_eq t.kind as ⟨b2, hb2⟩
        simp_all [pairBadOpt, pairBad, RunInv, parser.specTok]
  next hs =>
    simp only [WP.spec_ok]
    simp_all


theorem mixed_loop_aux (source : Slice U8) (tokens : Slice token.Token) (n : Nat) :
    ∀ (index : Usize) (run : check.Run) (prev : Option Spec.Tok), tokens.length - index.val = n →
    index.val ≤ tokens.length → RunInv (parser.specSrc source) prev run →
    check.check_mixed_bytes_loop source tokens run index ⦃ r =>
      CheckResult (chainBad (parser.specSrc source) prev (sigDrop tokens index.val) = true) r ⦄ := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro index run prev hn hi hinv
  unfold check.check_mixed_bytes_loop
  dsimp only
  split
  next hlt =>
    step as ⟨t, ht⟩
    step with mixed_step_eq source t run prev hinv as ⟨r, h1, h2⟩
    have hd := sigDrop_cons tokens index.val t (by scalar_tac) (by rw [ht])
    rcases r with run' | e
    · step with core.result.Result.Insts.CoreOpsTry.branch_Ok.spec as ⟨cf, hcf⟩
      subst hcf
      step as ⟨index1, hindex1⟩
      by_cases hs : Spec.isSignificant (parser.specTok t) = true
      · have h2' := h2 hs
        by_cases pb : pairBadOpt (parser.specSrc source) prev (parser.specTok t) = true
        · obtain ⟨o, ho⟩ := h2'.1 pb
          cases ho
        · have pb' : pairBadOpt (parser.specSrc source) prev (parser.specTok t) = false := Bool.eq_false_iff.mpr pb
          obtain ⟨run2, hr2, hinv2⟩ := h2'.2 pb'
          cases hr2
          step with ih _ (by scalar_tac) index1 run' (some (parser.specTok t)) rfl (by scalar_tac) hinv2
            as ⟨r, hr⟩
          rw [hd]
          simp only [hs, ↓reduceIte, chainBad, pb', Bool.false_or, List.singleton_append]
          rw [hindex1] at hr
          exact hr
      · have hs' : Spec.isSignificant (parser.specTok t) = false := Bool.eq_false_iff.mpr hs
        have hr := h1 hs'
        cases hr
        step with ih _ (by scalar_tac) index1 run prev rfl (by scalar_tac) hinv as ⟨r, hr⟩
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
        by_cases pb : pairBadOpt (parser.specSrc source) prev (parser.specTok t) = true
        · apply CheckResult.err
          · rw [hd]
            simp [hs, chainBad, pb]
          · obtain ⟨o, ho⟩ := h2'.1 pb
            cases ho
            exact ⟨o, rfl⟩
        · have pb' : pairBadOpt (parser.specSrc source) prev (parser.specTok t) = false := Bool.eq_false_iff.mpr pb
          obtain ⟨run2, hr2, _⟩ := h2'.2 pb'
          cases hr2
      · have hs' : Spec.isSignificant (parser.specTok t) = false := Bool.eq_false_iff.mpr hs
        have hr := h1 hs'
        cases hr
  next hge =>
    rw [sigDrop_end tokens index.val (by scalar_tac)]
    simp only [WP.spec_ok]
    exact CheckResult.ok (fun h => Bool.false_ne_true h)

theorem mixed_loop_eq (source : Slice U8) (tokens : Slice token.Token) (index : Usize)
    (run : check.Run) (prev : Option Spec.Tok) (hi : index.val ≤ tokens.length)
    (hinv : RunInv (parser.specSrc source) prev run) :
    check.check_mixed_bytes_loop source tokens run index ⦃ r =>
      CheckResult (chainBad (parser.specSrc source) prev (sigDrop tokens index.val) = true) r ⦄ :=
  mixed_loop_aux source tokens _ index run prev rfl hi hinv

theorem check_mixed_bytes_correct (source : Slice U8) (tokens : Slice token.Token) :
    check.check_mixed_bytes source tokens ⦃ r =>
      CheckResult (Spec.mixedBytes (parser.specSrc source) (sigToks tokens)) r ⦄ := by
  unfold check.check_mixed_bytes
  step with mixed_loop_eq source tokens 0#usize ⟨false, false⟩ none (by scalar_tac) ⟨rfl, rfl⟩ as ⟨r, hr⟩
  rw [sigDrop_zero] at hr
  exact hr.congr (mixedBytes_iff _ _).symm

end seedbed_python.checkpass
