import Proofs.Parser.ParamSharedEnd
import Proofs.Parser.ParamSharedSlash
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def dp_paramChain (src : Slice U8) (toks : alloc.vec.Vec token.Token) (pos : Usize) (n : Nat) :=
  let run := cx (specSrc src) (specToks toks) pos.val n
  (run dp_paramsAlt0).bind (chooseNext 0
    ((run dp_paramsAlt1).bind (chooseNext 1
      ((run dp_paramsAlt2).bind (chooseNext 2
        ((run dp_paramsAlt3).bind (chooseNext 3
          ((run dp_paramsAlt4).bind (chooseNext 4 (some .fail))))))))))

section
variable (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (hr : Room toks) (pos x : Usize) (f : Nat) (hf : f ≤ (x.val - 1) / 2)
    (he : EndsEof toks) (hp : pos.val < toks.val.length) (hfit : SeedsFit .parameters seeds pos.val)

private theorem full_after (s s' : Parser) (h : Grow s s')
    (hg : Good toks s') (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val)
    (hms : MemoSolid toks s'.memo.val)
    (hfull : AltSpec toks src seeds pos parameter.parameters_full x (dp_paramChain src toks pos) f
      (ActQ (specSrc src) (specToks toks) .parameters pos.val)) :
    parameter.parameters_full src s' pos x ⦃ r s'' =>
      AltPost toks src seeds pos (dp_paramChain src toks pos) f
        (ActQ (specSrc src) (specToks toks) .parameters pos.val) s r s'' ⦄ := by
  refine WP.spec_mono (hfull s' hg (h.1.trans hml) hm hms) ?_
  rintro ⟨r, s''⟩ ⟨g, w, rest⟩
  exact ⟨g, h.trans w, rest⟩

include hr hf he hp hfit

private theorem shared_success (hS : SpecG toks src .star_etc parameter.parse_star_etc x)
    (s s' : Parser) (hg : Good toks s') (grow : Grow s s') (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val)
    (hms : MemoSolid toks s'.memo.val) (p : Sequence) (q : parameter.PairSequence)
    (hs : SolidEnd toks q.«end».val) (hlt : pos.val < q.«end».val)
    (hsz : p.items.val.length + q.items.val.length + pos.val ≤ q.«end».val)
    (xs ys : List (Spec.PTree Spec.Value))
    (hnd : IterAns (StepN src toks .param_no_default) toks.val.length [] pos.val
      (.ok (.list xs) p.«end».val))
    (hwd : IterAns (StepN src toks .param_with_default) toks.val.length [] p.«end».val
      (.ok (.list ys) q.«end».val))
    (hpl : MeansAll (viewOf s') p.items.val (Spec.nodesOf xs))
    (hpr : MeansPairs (viewOf s') q.items.val (Spec.pairsOf ys))
    (ha : Spec.kindAt (specToks toks) p.«end».val ≠ some .Slash)
    (hb : Spec.kindAt (specToks toks) q.«end».val ≠ some .Slash)
    (h0 : xs = [] → p.«end».val = pos.val) (h1 : ys = [] → q.«end».val = p.«end».val) :
    parameter.shared_end src s' pos x (p, q) ⦃ r s'' =>
      AltPost toks src seeds pos (dp_paramChain src toks pos) f
        (ActQ (specSrc src) (specToks toks) .parameters pos.val) s r s'' ⦄ := by
  have a0 := dp_shared_alt0_fail src toks hnd ha
  have a1 := dp_shared_alt1_fail src toks hnd hwd hb
  have hlen := grow.1.trans hml
  cases xs with
  | cons a rest =>
    step with dp_shared_end_two toks src seeds hr pos x f (by scalar_tac) he hp hfit hS
      s' hg hlen hm hms p q hs hlt hsz a rest ys hnd hwd hpl hpr as ⟨r, s'', post, hn⟩
    obtain ⟨g, w, ho, so, mc, ag⟩ := post
    refine ⟨g, grow.trans w, ho, so, mc, ?_⟩
    unfold dp_paramChain
    exact agree_next (cx_mono _ _ _ _) a0 (agree_next (cx_mono _ _ _ _) a1 (agree_first ag hn))
  | nil =>
    have e := h0 rfl
    have a2 : Eventually (fun n => cx (specSrc src) (specToks toks) pos.val n dp_paramsAlt2) .fail :=
      ev_plus_empty src toks .param_no_default [.star (.ref .param_with_default), .opt (.ref .star_etc)]
        [] _ _ hnd
    cases ys with
    | nil => exact absurd ((h1 rfl).trans e) (Nat.ne_of_gt hlt)
    | cons a rest =>
      rw [e] at hwd
      step with dp_shared_end_three toks src seeds hr pos x f (by scalar_tac) he hp hfit hS
        s' hg hlen hm hms p q hs hlt hsz a rest hwd hpl hpr as ⟨r, s'', post, hn⟩
      obtain ⟨g, w, ho, so, mc, ag⟩ := post
      refine ⟨g, grow.trans w, ho, so, mc, ?_⟩
      unfold dp_paramChain
      exact agree_next (cx_mono _ _ _ _) a0 (agree_next (cx_mono _ _ _ _) a1
        (agree_next (cx_mono _ _ _ _) a2 (agree_first ag hn)))

theorem dp_shared_spec
    (hN : ∀ y : Usize, y.val + 1 = x.val → RuleSpec toks src .param_no_default parameter.parse_param_no_default y)
    (hW : ∀ y : Usize, y.val + 1 = x.val → SpecG toks src .param_with_default parameter.parse_param_with_default y)
    (hS : SpecG toks src .star_etc parameter.parse_star_etc x)
    (hfull : AltSpec toks src seeds pos parameter.parameters_full x (dp_paramChain src toks pos) f
      (ActQ (specSrc src) (specToks toks) .parameters pos.val)) :
    AltSpec toks src seeds pos parameter.parameters_body x (dp_paramChain src toks pos) f
      (ActQ (specSrc src) (specToks toks) .parameters pos.val) := by
  intro s hg hml hm hms
  unfold parameter.parameters_body
  split
  · exact hfull s hg hml hm hms
  step as ⟨y, hy⟩
  have hyx : y.val + 1 = x.val := by scalar_tac
  have hf' : f ≤ y.val / 2 := by scalar_tac
  have hfitN : ∀ e : Nat, pos.val ≤ e → SeedsFit .param_no_default seeds e :=
    fun e h => fit_ge hfit (by decide) h
  unfold parameter.repeat_param_no_default
  step with repeat_nd_loop_stepK .param_no_default parameter.parse_param_no_default
    parameter.repeat_param_no_default_loop def_nd_loop_eq toks src seeds hr he y f pos hf' hfitN (hN y hyx)
    (toks.val.length - pos.val + 1) s ⟨alloc.vec.Vec.new tree.NodeId, pos⟩ []
    (by simp only []; scalar_tac) (Nat.le_refl _) hp
    (by unfold SeqL; simp [alloc.vec.Vec.new]; scalar_tac) hg hml hm hms as ⟨r1, s1, g1, g2, g3⟩
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y' => exact nomatch y'
    | Err e =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      subst_vars
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      unfold dp_paramChain
      refine agree_first ?_ (by simp [resErr])
      cases e with
      | InvalidSyntax o => exact dp_shared_alt0_error src toks g3
      | TooDeep o => exact dp_shared_alt0_none src toks g3
      | TooLarge => exact g3
  | Continue p =>
    simp only [unbranch] at hcf
    subst hcf
    obtain ⟨c1, c2, c3, c4, c5, ids, xs, c6, c7, c8, _, c10⟩ := g3
    simp only [List.nil_append] at c1 c2 c3 c6 c8 c10
    step with at_kind_spec s1 p.«end» .Slash
      (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b, hb⟩
    split
    · exact full_after toks src seeds pos x f s s1 g2 g1 hml c4 c5 hfull
    rename_i hn
    have ha := kindAt_of_not_at _ s1 p.«end».val .Slash g1.1 (fun h => hn (hb.mpr h))
    have ev := dp_shared_alt0_fail src toks c10 ha
    have hp' : p.«end».val < toks.val.length := c3.elim (fun h => h.symm ▸ hp) (solidEnd_lt he)
    have hfitW : ∀ e : Nat, p.«end».val ≤ e → SeedsFit .param_with_default seeds e :=
      fun e h => fit_ge hfit (by decide) (c2.trans h)
    unfold parameter.repeat_param_with_default
    step with repeat_wd_loop_stepK defPairKit .param_with_default parameter.parse_param_with_default
      parameter.repeat_param_with_default_loop def_wd_loop_eq toks src seeds hr he y f p.«end» hf' hfitW (hW y hyx)
      (toks.val.length - p.«end».val + 1) s1 ⟨alloc.vec.Vec.new NameDefaultPair, p.«end»⟩ []
      (by simp only []; scalar_tac) (Nat.le_refl _) hp'
      (by unfold NdSeqLK; simp [alloc.vec.Vec.new]; scalar_tac) g1 (g2.1.trans hml) c4 c5 as ⟨r2, s2, k1, k2, k3⟩
    step as ⟨cf1, hcf1⟩
    cases cf1 with
    | Break residual =>
      cases residual with
      | Ok y' => exact nomatch y'
      | Err e =>
        simp only [unbranch] at hcf1
        subst hcf1
        step*
        subst_vars
        refine ⟨k1, g2.trans k2, trivial, trivial, trivial, ?_⟩
        unfold dp_paramChain
        refine agree_next (cx_mono _ _ _ _) ev (agree_first ?_ (by simp [resErr]))
        cases e with
        | InvalidSyntax o => exact dp_shared_alt1_error src toks c10 k3
        | TooDeep o => exact dp_shared_alt1_none src toks c10 k3
        | TooLarge => exact k3
    | Continue q =>
      simp only [unbranch] at hcf1
      subst hcf1
      obtain ⟨d1, d2, d3, d4, d5, pairs, ys, d6, d7, d8, _, d10⟩ := k3
      simp only [List.nil_append] at d1 d2 d3 d6 d8 d10
      have fallback := full_after toks src seeds pos x f s s2 (g2.trans k2) k1 hml d4 d5 hfull
      simp only []
      split
      · exact fallback
      rename_i hne
      step with at_kind_spec s2 q.«end» .Slash
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b', hb'⟩
      split
      · exact fallback
      rename_i hn'
      have ha' := kindAt_of_not_at _ s2 q.«end».val .Slash k1.1 (fun h => hn' (hb'.mpr h))
      have hlt : pos.val < q.«end».val := by scalar_tac
      have hsol : SolidEnd toks q.«end».val := by
        rcases d3 with h | h
        · rw [h]
          exact c3.resolve_left (by scalar_tac)
        · exact h
      refine shared_success toks src seeds hr pos x f hf he hp hfit hS s s2 k1 (g2.trans k2)
        hml d4 d5 p q hsol hlt ?_ xs ys c10 d10 ?_ ?_ ha ha' c8 d8
      · have := c1.1
        have := d1.1
        scalar_tac
      · rw [c6]
        exact c7.meansAll.grow k2.2
      · rw [d6]
        exact d7.means

end
end seedbed_python.parser
