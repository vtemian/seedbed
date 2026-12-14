import Proofs.Parser.LambdaMaybeThen
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem pair_hit (toks : alloc.vec.Vec token.Token) (s2 : Parser) (pos e i1 : Usize)
    (follow : lambda.Follow) (pair : NameDefaultPair) (hi1 : i1.val = followEnd follow e.val)
    (hpe : pos.val ≤ e.val) (hel : e.val < toks.val.length) (hsol : SolidEnd toks e.val)
    (hkk : (toks.val[e.val]'hel).kind = followKind follow)
    (hb : PairBound s2.arena.nodes.val.length pair) :
    HitOkG toks pos s2 (.Ok (some ⟨pair, i1⟩)) ∧ SolidG toks (.Ok (some ⟨pair, i1⟩)) := by
  refine ⟨⟨?_, ?_, hb⟩, ?_⟩
  · simp only [hi1]; cases follow <;> simp [followEnd] <;> scalar_tac
  · simp only [hi1]; cases follow <;> simp [followEnd] <;> scalar_tac
  · unfold SolidG
    simp only [hi1]
    cases follow
    · refine ⟨by simp [followEnd], by simp [followEnd]; scalar_tac, ?_⟩
      simp only [followEnd, Nat.add_sub_cancel]
      have hkk' : (toks.val[e.val]'hel).kind = .Comma := hkk
      simp [hkk', Spec.isLayoutKind]
    · exact hsol

theorem maybe_then_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (R : Spec.Rule) (i : Nat) (follow : lambda.Follow) (pos y : Usize) (f : Nat)
    (hf : f ≤ y.val / 2) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hfit1 : SeedsFit .lambda_param seeds pos.val)
    (hfit2 : ∀ e : Nat, pos.val ≤ e → SeedsFit .default seeds e)
    (hact : ∀ q a d e, (Spec.grammar st).action (specSrc src) (specToks toks) R pos.val q
      (.alt i (.seq [.val (.node a), d, followTail follow e])) = .param a (Spec.optNode d))
    (hP : RuleSpec st toks src .lambda_param lambda.parse_lambda_param y)
    (hD : RuleSpec st toks src .default parameter.parse_default y) :
    AltSpecG st toks src seeds pos (maybeThen follow) y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (maybeAlt follow)) f
      (fun nodes t hit => ActQG st (specSrc src) (specToks toks) R pos.val nodes (.alt i t) hit) := by
  intro s hg hml hm hms
  rw [maybe_first_eq]
  unfold maybeThen
  step with hP seeds s pos he hfit1 hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  step as ⟨cf1, hcf1⟩
  cases cf1 with
  | Break residual =>
    cases residual with
    | Ok y' => exact nomatch y'
    | Err err =>
      simp only [unbranch] at hcf1
      subst hcf1
      step*
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      exact ⟨g1, g2, trivial, trivial, trivial, ke_err st toks src _ _ _ _ hf _ _ _ _ g6⟩
  | Continue val1 =>
    simp only [unbranch] at hcf1
    subst hcf1
    cases val1 with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit NameDefaultPair))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lc_none st toks src _ _ _ _ g6⟩
    | some param =>
      simp only []
      obtain ⟨v1, hsa1, hmv1⟩ := g6
      obtain ⟨h31, h32, h33⟩ := g3
      have hlt1 : param.«end».val < toks.val.length := solidEnd_lt he g4
      step with hD seeds s1 param.«end» he (hfit2 _ h31) g1 hlt1 (by rw [g2.1]; exact hml) g5 g7
        as ⟨r2, s2, h2⟩
      obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h2
      have ht2 : s2.tokens = toks := c1.1
      have hlen : s1.arena.nodes.val.length ≤ s2.arena.nodes.val.length := by
        have := c2.2.1.length_le
        simpa [viewOf, treeView] using this
      step as ⟨cf2, hcf2⟩
      cases cf2 with
      | Break residual =>
        cases residual with
        | Ok y' => exact nomatch y'
        | Err err =>
          simp only [unbranch] at hcf2
          subst hcf2
          step*
          obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
          refine ⟨c1, g2.trans c2, trivial, trivial, trivial, ?_⟩
          refine agreeG_bind (run_mono_fn st _ _ _ _) (ev_run hsa1) ?_
          rw [maybe_second_eq st src toks follow _ v1]
          exact opk_err st toks src _ _ _ _ hf _ _ (fun n => by simp [optKR]) _ c6
      | Continue val2 =>
        simp only [unbranch] at hcf2
        subst hcf2
        cases val2 with
        | none =>
          simp only []
          step with maybe_tail_spec s2 param.value none param.«end» follow (by scalar_tac)
            as ⟨r3, s3, hs3, hyes, hno⟩
          subst hs3
          by_cases hk : ∃ h : param.«end».val < s3.tokens.val.length,
              (s3.tokens.val[param.«end».val]).kind = followKind follow
          · obtain ⟨hlt2, hkk2⟩ := hk
            obtain ⟨i1, hi1, hr3⟩ := hyes hlt2 hkk2
            subst hr3
            have hk' := kindAt_of_at toks s3 param.«end».val (followKind follow) ht2 hlt2 hkk2
            have hkk3 : (toks.val[param.«end».val]'hlt1).kind = followKind follow := by
              simpa [ht2] using hkk2
            obtain ⟨hh1, hh2⟩ := pair_hit toks s3 pos param.«end» i1 follow ⟨param.value, none⟩ hi1 h31 hlt1 g4
              hkk3 ⟨Nat.lt_of_lt_of_le h33 hlen, fun k hk => by simp at hk⟩
            refine ⟨c1, g2.trans c2, hh1, hh2, ⟨c5, c7⟩,
              .seq [.val (.node v1), .opt none, followTail follow param.«end».val], ?_,
              .param v1 none, ?_, v1, none, rfl, hmv1.grow c2.2, trivial⟩
            · simp only []
              rw [hi1]
              exact eventually_bind (ev_run hsa1) (by
                rw [maybe_second_eq st src toks follow _ v1]
                exact eventually_bind (ev_run c6) (eventually_const (fun n => by
                  simp [optKR, resOf, SQ_follow, hk'])))
            · exact hact _ _ _ _
          · have hk' := kindAt_of_not_at toks s3 param.«end».val (followKind follow) ht2 hk
            have hr3 := hno hk
            subst hr3
            refine ⟨c1, g2.trans c2, trivial, trivial, ⟨c5, c7⟩, ?_⟩
            exact eventually_bind (ev_run hsa1) (by
              rw [maybe_second_eq st src toks follow _ v1]
              exact eventually_bind (ev_run c6) (eventually_const (fun n => by
                simp [optKR, resOf, SQ_follow, hk'])))
        | some value =>
          simp only []
          obtain ⟨v2, hsa2, hmv2⟩ := c6
          obtain ⟨d1, d2, d3⟩ := c3
          have hlt3 : value.«end».val < toks.val.length := solidEnd_lt he c4
          step with maybe_tail_spec s2 param.value (some value.value) value.«end» follow (by scalar_tac)
            as ⟨r3, s3, hs3, hyes, hno⟩
          subst hs3
          by_cases hk : ∃ h : value.«end».val < s3.tokens.val.length,
              (s3.tokens.val[value.«end».val]).kind = followKind follow
          · obtain ⟨hlt2, hkk2⟩ := hk
            obtain ⟨i1, hi1, hr3⟩ := hyes hlt2 hkk2
            subst hr3
            have hk' := kindAt_of_at toks s3 value.«end».val (followKind follow) ht2 hlt2 hkk2
            have hkk3 : (toks.val[value.«end».val]'hlt3).kind = followKind follow := by
              simpa [ht2] using hkk2
            obtain ⟨hh1, hh2⟩ := pair_hit toks s3 pos value.«end» i1 follow ⟨param.value, some value.value⟩ hi1
              (by scalar_tac) hlt3 c4 hkk3
              ⟨Nat.lt_of_lt_of_le h33 hlen, fun k hk => by
                have hk'' : value.value = k := by simpa using hk
                subst hk''
                exact d3⟩
            refine ⟨c1, g2.trans c2, hh1, hh2, ⟨c5, c7⟩,
              .seq [.val (.node v1), .opt (some (.val (.node v2))), followTail follow value.«end».val], ?_,
              .param v1 (some v2), ?_, v1, some v2, rfl, hmv1.grow c2.2, hmv2⟩
            · simp only []
              rw [hi1]
              exact eventually_bind (ev_run hsa1) (by
                rw [maybe_second_eq st src toks follow _ v1]
                exact eventually_bind (ev_run hsa2) (eventually_const (fun n => by
                  simp [optKR, resOf, SQ_follow, hk'])))
            · exact hact _ _ _ _
          · have hk' := kindAt_of_not_at toks s3 value.«end».val (followKind follow) ht2 hk
            have hr3 := hno hk
            subst hr3
            refine ⟨c1, g2.trans c2, trivial, trivial, ⟨c5, c7⟩, ?_⟩
            exact eventually_bind (ev_run hsa1) (by
              rw [maybe_second_eq st src toks follow _ v1]
              exact eventually_bind (ev_run hsa2) (eventually_const (fun n => by
                simp [optKR, resOf, SQ_follow, hk'])))

end seedbed_python.parser
