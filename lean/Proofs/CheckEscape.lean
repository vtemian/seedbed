import Proofs.CheckEscapeToken
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

theorem nonsig_inert (src : List Nat) (st : List Bool) (t : Spec.Tok)
    (h : Spec.isSignificant t = false) :
    tokBad src st t = false ∧ Spec.Check.stackStep src st t = st := by
  unfold Spec.isSignificant at h
  have hk : t.kind = .Comment ∨ t.kind = .NonLogicalNewline ∨ t.kind = .ByteOrderMark := by
    cases hh : t.kind <;> simp_all
  rcases hk with hk | hk | hk <;> simp [tokBad, Spec.Check.stackStep, hk]

theorem esc_loop_aux (source : Slice U8) (tokens : Slice token.Token) (n : Nat) :
    ∀ (index : Usize) (nest : check.Nest) (st : List Bool), tokens.length - index.val = n →
    index.val ≤ tokens.length → NestAbs nest st → nest.raws.val.length ≤ index.val →
    check.check_escapes_loop source tokens nest index ⦃ r =>
      CheckResult (escBad (parser.specSrc source) st (sigDrop tokens index.val) = true) r ⦄ := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro index nest st hn hi hinv hraws
  unfold check.check_escapes_loop
  dsimp only
  split
  next hlt =>
    step as ⟨t, ht⟩
    have hlen : nest.raws.val.length < Usize.max := by scalar_tac
    step with escape_token_eq source t nest st hinv hlen as ⟨r, nest1, hpost⟩
    have hd := sigDrop_cons tokens index.val t (by scalar_tac) (by rw [ht])
    obtain ⟨hbad, hgood⟩ := hpost
    rcases r with u | e
    · step with core.result.Result.Insts.CoreOpsTry.branch_Ok.spec as ⟨cf, hcf⟩
      subst hcf
      step as ⟨index1, hindex1⟩
      by_cases hb : tokBad (parser.specSrc source) st (parser.specTok t) = true
      · obtain ⟨o, ho⟩ := hbad hb
        cases ho
      · have hb' : tokBad (parser.specSrc source) st (parser.specTok t) = false :=
          Bool.eq_false_iff.mpr hb
        obtain ⟨_, hinv1, hraws1⟩ := hgood hb'
        step with ih _ (by scalar_tac) index1 nest1 _ rfl (by scalar_tac) hinv1 (by scalar_tac)
          as ⟨r, hr⟩
        rw [hd]
        rw [hindex1] at hr
        by_cases hs : Spec.isSignificant (parser.specTok t) = true
        · simp only [hs, ↓reduceIte, List.singleton_append, escBad, hb', Bool.false_or]
          exact hr
        · have hs' : Spec.isSignificant (parser.specTok t) = false := Bool.eq_false_iff.mpr hs
          obtain ⟨_, hst⟩ := nonsig_inert (parser.specSrc source) st _ hs'
          rw [hst] at hr
          simp only [hs', Bool.false_eq_true, ↓reduceIte, List.nil_append]
          exact hr
    · step with core.result.Result.Insts.CoreOpsTry.branch_Err.spec as ⟨cf, hcf⟩
      subst hcf
      step with from_residual_err as ⟨r, hr⟩
      subst hr
      by_cases hb : tokBad (parser.specSrc source) st (parser.specTok t) = true
      · obtain ⟨o, ho⟩ := hbad hb
        have hsig : Spec.isSignificant (parser.specTok t) = true := by
          by_contra hs
          have hs' : Spec.isSignificant (parser.specTok t) = false := Bool.eq_false_iff.mpr hs
          rw [(nonsig_inert (parser.specSrc source) st _ hs').1] at hb
          exact absurd hb (by simp)
        apply CheckResult.err
        · rw [hd]
          simp [hsig, escBad, hb]
        · cases ho
          exact ⟨o, rfl⟩
      · have hb' : tokBad (parser.specSrc source) st (parser.specTok t) = false :=
          Bool.eq_false_iff.mpr hb
        have := (hgood hb').1
        cases this
  next hge =>
    rw [sigDrop_end tokens index.val (by scalar_tac)]
    simp only [WP.spec_ok]
    exact CheckResult.ok (fun h => Bool.false_ne_true h)

theorem check_escapes_correct (source : Slice U8) (tokens : Slice token.Token) :
    check.check_escapes source tokens ⦃ r =>
      CheckResult (Spec.escape (parser.specSrc source) (sigToks tokens)) r ⦄ := by
  unfold check.check_escapes
  step with esc_loop_aux source tokens _ 0#usize ⟨alloc.vec.Vec.new Bool, 0#usize⟩ [] rfl
    (by scalar_tac) ⟨by simp, by simp⟩ (by simp) as ⟨r, hr⟩
  rw [sigDrop_zero] at hr
  exact hr.congr (escape_iff _ _).symm

end seedbed_python.checkpass
