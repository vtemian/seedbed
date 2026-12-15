import Proofs.Parser.ParamParamsAlt3
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def dp_paramsAlt2 : Spec.Peg Spec.Rule :=
  .seq [.plus (.ref .param_no_default), .star (.ref .param_with_default),
    .opt (.ref .star_etc)]

theorem dp_params_alt2 (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (hr : Room toks) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (he : EndsEof toks)
    (hp : pos.val < toks.val.length) (hfit : SeedsFit .parameters seeds pos.val)
    (hN : RuleSpec st toks src .param_no_default parameter.parse_param_no_default x)
    (hW : SpecG st toks src .param_with_default parameter.parse_param_with_default x)
    (hS : SpecG st toks src .star_etc parameter.parse_star_etc x) :
    AltSpec st toks src seeds pos parameter.plain_parameters x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n dp_paramsAlt2) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .parameters pos.val nodes
        (.alt 2 t) hit) := by
  intro s hg hml hm hms
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n dp_paramsAlt2) = fun n =>
      SQ st (specSrc src) (specToks toks) n
        [.plus (.ref .param_no_default), .star (.ref .param_with_default),
          .opt (.ref .star_etc)] [] pos.val := rfl
  rw [hF]
  have hfitN : ∀ e : Nat, pos.val ≤ e → SeedsFit .param_no_default seeds e :=
    fun e h => fit_ge hfit (by decide) h
  have hfitW : ∀ e : Nat, pos.val ≤ e → SeedsFit .param_with_default seeds e :=
    fun e h => fit_ge hfit (by decide) h
  have hfitS : ∀ e : Nat, pos.val ≤ e → SeedsFit .star_etc seeds e :=
    fun e h => fit_ge hfit (by decide) h
  unfold parameter.plain_parameters parameter.repeat_param_no_default
  step with repeat_nd_loop_stepK .param_no_default parameter.parse_param_no_default parameter.repeat_param_no_default_loop def_nd_loop_eq st toks src seeds hr he x f pos hf hfitN hN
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
      cases e with
      | InvalidSyntax o => exact ev_plus_err st src toks _ _ _ _ g3
      | TooDeep o => exact none_plus_here st src toks _ _ _ _ _ g3
      | TooLarge => exact g3
  | Continue q =>
    simp only [unbranch] at hcf
    subst hcf
    obtain ⟨c1, c2, c3, c4, c5, ids, acc', c6, c7, c8, c9, c10⟩ := g3
    simp only [] at c1 c2 c3 c6 c8 c9 c10
    have hnew : (alloc.vec.Vec.new tree.NodeId).val = [] := rfl
    rw [hnew, List.nil_append] at c6
    simp only [List.nil_append] at c10
    by_cases hend : q.«end» = pos
    · simp only [hend, ↓reduceIte]
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      have hacc : acc' = [] := by
        by_contra hne
        have := c9 hne
        rw [hend] at this
        exact absurd this (Nat.lt_irrefl _)
      subst hacc
      exact ⟨g1, g2, trivial, trivial, ⟨c4, c5⟩, ev_plus_empty st src toks _ _ _ _ _ (by simpa using c10)⟩
    · simp only [hend, ↓reduceIte]
      obtain ⟨b', rest, hacc⟩ : ∃ b' rest, acc' = b' :: rest := by
        cases acc' with
        | nil => exact absurd (by have := c8 rfl; scalar_tac) hend
        | cons a rest => exact ⟨a, rest, rfl⟩
      subst hacc
      have hsol : SolidEnd toks q.«end».val := by
        rcases c3 with h | h
        · exact absurd (by scalar_tac) hend
        · exact h
      have hqlt : q.«end».val < toks.val.length := solidEnd_lt he hsol
      have hposq : pos.val < q.«end».val := c9 (by simp)
      step with dp_parameters_tail_spec st toks src seeds hr he x f hf q.«end» hqlt
        (fun e h => hfitW e (by scalar_tac)) (fun e h => hfitS e (by scalar_tac)) hW hS s1 g1 (by rw [g2.1]; exact hml) c4 c5 as ⟨r2, s2, k1, k2, k3⟩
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
          cases e with
          | InvalidSyntax o => exact ev_plus_ok st src toks _ _ _ _ _ _ _ _ c10 (k3 _)
          | TooDeep o => exact none_plus_after st src toks _ _ _ _ _ _ _ _ c10 (k3 _)
          | TooLarge => exact k3
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        obtain ⟨m1, m2, m3, m4, m5, m6, accB, d, hmp, hd, hev⟩ := k3
        have hsolE : SolidEnd toks val1.«end».val := by
          rcases m3 with h | h
          · rw [h]; exact hsol
          · exact h
        have hpl : MeansAll (viewOf s2) q.items.val (Spec.nodesOf (b' :: rest)) := by
          rw [c6]; exact c7.meansAll.grow k2.2
        have hlt : pos.val < val1.«end».val := by scalar_tac
        simp only []
        step with dp_params_finish st toks src s2 ⟨alloc.vec.Vec.new tree.NodeId, none,
            q.items, val1.names_with_default, val1.star_etc⟩ pos val1.«end» k1 hr hp hlt m2 hsolE
          (by simp [partsSz, slashOptSz, alloc.vec.Vec.new]; have := c1.1; scalar_tac) 2
          (.seq [.list (b' :: rest), .list accB, d]) [] [] (Spec.nodesOf (b' :: rest)) []
          (Spec.pairsOf accB) d
          ((dp_params_action st _ _ _ _).2.2.1 _ _ _) (MeansAll.nil _) ⟨MeansAll.nil _, MeansPairs.nil _⟩
          hpl hmp hd as ⟨r3, s3, n1, n2, n3, n4⟩
        refine ⟨n1, (g2.trans k2).trans n2, ?_⟩
        rcases n4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hq⟩
        · exact ⟨trivial, trivial, trivial, hbig⟩
        · refine ⟨⟨by scalar_tac, m2, hid⟩, ⟨by scalar_tac, by scalar_tac, hsolE.2.2⟩,
            ⟨by rw [n3]; exact MemoCorrect.grow m4 n2.2, by rw [n3]; exact m5⟩,
            .seq [.list (b' :: rest), .list accB, d], ?_, hq⟩
          have h := ev_plus_ok st src toks _ _ [] _ _ _ _ (.ok (.seq ([] ++ [.list (b' :: rest)] ++ [.list accB] ++ [d])) val1.«end».val) c10 (hev _)
          simp only [List.nil_append, List.cons_append] at h
          exact h

end seedbed_python.parser
