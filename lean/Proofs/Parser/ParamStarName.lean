import Proofs.Parser.LambdaStarName
import Proofs.Parser.ParamStarBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def defStarNameAlt (rVar : Spec.Rule) : Spec.Peg Spec.Rule :=
  .seq [.tok .Star, .ref rVar, .star (.ref .param_maybe_default), .opt (.ref .kwds)]

theorem def_star_name_alt (ann : parameter.Annotation) (rVar : Spec.Rule) (fVar : RuleFn)
    (hv : ∀ src s i b, parameter.parse_vararg src s i b ann = fVar src s i b) (idx : Nat)
    (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2)
    (he : EndsEof toks)
    (hfit : SeedsFit .star_etc seeds pos.val)
    (hact : ∀ q e a b k, (Spec.grammar st).action (specSrc src) (specToks toks) .star_etc pos.val q
      (.alt idx (.seq [.tok e, .val (.node a), .list b, k])) =
        .starEtc (some a) (Spec.pairsOf b) (Spec.optNode k))
    (hN : RuleSpec st toks src rVar fVar y)
    (hM : SpecG st toks src .param_maybe_default parameter.parse_param_maybe_default y)
    (hK : RuleSpec st toks src .kwds parameter.parse_kwds y) :
    AltSpecG st toks src seeds pos (fun a b c d => parameter.star_with_name a b c d ann) y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (defStarNameAlt rVar)) f
      (fun nodes t hit => ActQG st (specSrc src) (specToks toks) .star_etc pos.val nodes
        (.alt idx t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  beta_reduce
  unfold parameter.star_with_name
  step with at_kind_spec s pos .Star (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .Star ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i, hi⟩
    have hi' : i.val = pos.val + 1 := hi
    simp only [hv]
    have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (defStarNameAlt rVar)) = fun n =>
        (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (pos.val + 1)
          rVar).bind
          (kont st (specSrc src) (specToks toks) n
            [.star (.ref .param_maybe_default), .opt (.ref .kwds)] [.tok pos.val]) := by
      funext n
      show SQ st _ _ n _ [] pos.val = _
      rw [SQ_tok]
      simp only [hk', ↓reduceIte]
      rw [SQ_ref]
      rfl
    rw [hF]
    step with hN seeds s i he (SeedsFit.later hfit (by rw [hi']; scalar_tac)) hg
      (by rw [hi']; exact hnext) hml hm hms as ⟨r1, s1, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
    rw [hi'] at g6
    step as ⟨cf, hcf⟩
    cases cf with
    | Break residual =>
      cases residual with
      | Ok y' => exact nomatch y'
      | Err err =>
        simp only [unbranch] at hcf
        subst hcf
        step*
        obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
        exact ⟨g1, g2, trivial, trivial, trivial, ke_err st toks src _ _ _ _ hf _ _ _ _ g6⟩
    | Continue val =>
      simp only [unbranch] at hcf
      subst hcf
      cases val with
      | none =>
        simp only []
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit StarEtc))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lc_none st toks src _ _ _ _ g6⟩
      | some vararg =>
        simp only []
        obtain ⟨v1, hsa1, hmv1⟩ := g6
        obtain ⟨h31, h32, h33⟩ := g3
        have hvl : vararg.«end».val < toks.val.length := solidEnd_lt he g4
        have hsec : (fun n => kont st (specSrc src) (specToks toks) n
            [.star (.ref .param_maybe_default), .opt (.ref .kwds)] [.tok pos.val]
            (resOf (.matched (.node v1) vararg.«end».val))) = fun n =>
            SQ st (specSrc src) (specToks toks) n
              [.star (.ref .param_maybe_default), .opt (.ref .kwds)]
              ([.tok pos.val] ++ [.val (.node v1)]) vararg.«end».val := by
          funext n
          rfl
        unfold parameter.repeat_param_maybe_default
        step with repeat_wd_loop_stepK defPairKit .param_maybe_default parameter.parse_param_maybe_default parameter.repeat_param_maybe_default_loop def_maybe_loop_eq st toks src seeds hr he y f vararg.«end» hf
          (fun e he' => fit_ge hfit (by decide) (by scalar_tac)) hM
          (toks.val.length - vararg.«end».val + 1) s1 ⟨alloc.vec.Vec.new NameDefaultPair, vararg.«end»⟩ []
          (by simp only []; scalar_tac) (Nat.le_refl _) hvl
          (by unfold NdSeqLK; simp [alloc.vec.Vec.new]; scalar_tac) g1 (by rw [g2.1]; exact hml) g5 g7
          as ⟨r2, s2, d1, d2, d3⟩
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
            refine ⟨d1, g2.trans d2, trivial, trivial, trivial, ?_⟩
            refine agreeG_bind (run_mono_fn st _ _ _ _) (ev_run hsa1) ?_
            rw [hsec]
            cases err with
            | InvalidSyntax o => exact ev_star_err st src toks _ _ _ _ d3
            | TooDeep o => exact none_star_here st src toks _ _ _ _ _ d3
            | TooLarge => exact d3
        | Continue q1 =>
          simp only [unbranch] at hcf1
          subst hcf1
          obtain ⟨e1, e2, e3, e4, e5, idsB, accB, e6, e7, e8, e9, e10⟩ := d3
          simp only [] at e1 e2 e3 e6 e8 e9 e10
          have hnewB : (alloc.vec.Vec.new NameDefaultPair).val = [] := rfl
          rw [hnewB, List.nil_append] at e6
          simp only [List.nil_append] at e10
          have hq1lt : q1.«end».val < toks.val.length := by
            rcases e3 with h | h
            · rw [h]; exact hvl
            · exact solidEnd_lt he h
          step with def_optional_kwds_spec st toks src seeds y f hf he q1.«end» hq1lt
            (fit_ge hfit (by decide) (by scalar_tac)) hK s2 d1 (by rw [d2.1, g2.1]; exact hml) e4 e5
            as ⟨r3, s3, k1, k2, k3⟩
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
              refine ⟨k1, (g2.trans d2).trans k2, trivial, trivial, trivial, ?_⟩
              refine agreeG_bind (run_mono_fn st _ _ _ _) (ev_run hsa1) ?_
              rw [hsec]
              cases err with
              | InvalidSyntax o => exact ev_star_ok st src toks _ _ _ _ _ _ _ e10 (k3 _)
              | TooDeep o => exact none_star_after st src toks _ _ _ _ _ _ _ e10 (k3 _)
              | TooLarge => exact k3
          | Continue val2 =>
            simp only [unbranch] at hcf2
            subst hcf2
            obtain ⟨ko, ee⟩ := val2
            simp only []
            obtain ⟨m1, m2, m3, m4, m5, m6, T, hrel, hev⟩ := k3
            have hse : ∀ o, action.star_etc (some vararg.value) q1.items o =
                ok ⟨some vararg.value, q1.items, o⟩ := fun _ => rfl
            simp only [hse, bind_ok]
            step as ⟨r4, hr4⟩
            subst hr4
            have hl1 : s1.arena.nodes.val.length ≤ s3.arena.nodes.val.length := by
              have := (d2.trans k2).2.1.length_le
              simpa [viewOf, treeView] using this
            have hlenv : (viewOf s3).nodes.length = s3.arena.nodes.val.length := by simp [viewOf, treeView]
            have hmB : MeansPairs (viewOf s3) idsB (Spec.pairsOf accB) := e7.means.grow k2.2
            have hsolE : SolidEnd toks ee.val := by
              rcases m3 with h | h
              · rw [h]
                rcases e3 with h' | h'
                · rw [h']; exact g4
                · exact h'
              · exact h
            have hQ : AgreeG (fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n []
                (pos.val + 1) rVar).bind
                (kont st (specSrc src) (specToks toks) n
                  [.star (.ref .param_maybe_default), .opt (.ref .kwds)] [.tok pos.val]))
                f (fun t hit => ActQG st (specSrc src) (specToks toks) .star_etc pos.val (viewOf s3)
                  (.alt idx t) hit) (viewOf s3).Big
                (.Ok (some (⟨⟨some vararg.value, q1.items, ko⟩, ee⟩ : Hit StarEtc))) := by
              refine ⟨.seq ([.tok pos.val] ++ [.val (.node v1)] ++ [.list accB] ++ [T]), ?_,
                .starEtc (some v1) (Spec.pairsOf accB) (Spec.optNode T), hact _ _ _ _ _,
                some v1, Spec.pairsOf accB, Spec.optNode T, rfl, hmv1.grow (d2.trans k2).2, ?_,
                hrel.optNode⟩
              · exact eventually_bind (ev_run hsa1) (by
                  rw [hsec]
                  exact ev_star_ok st src toks _ _ _ _ _ _ _ e10 (hev _))
              · show MeansPairs _ q1.items.val _
                rw [e6]; exact hmB
            refine ⟨k1, (g2.trans d2).trans k2, ⟨?_, m2, ?_⟩, hsolE, ⟨m4, m5⟩, hQ⟩
            · have := e2; scalar_tac
            · refine ⟨⟨⟨fun k hk => ?_, fun pr hpr => ?_⟩, fun k hk => by simpa [hlenv] using m6 k hk⟩, ?_⟩
              · have : vararg.value = k := by simpa using hk
                subst this
                exact Nat.lt_of_lt_of_le h33 hl1
              · have hpr' : pr ∈ idsB := by simpa [e6] using hpr
                simpa [hlenv] using hmB.bound pr hpr'
              · have := e1.1
                unfold starSz
                simp only []
                scalar_tac
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val .Star ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit StarEtc))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      show SQ st _ _ n _ [] pos.val = _
      rw [SQ_tok]
      simp [hk'])⟩

end seedbed_python.parser
