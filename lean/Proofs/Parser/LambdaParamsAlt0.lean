import Proofs.Parser.LambdaParamsSolid
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def paramsAlt0 : Spec.Peg Spec.Rule :=
  .seq [.ref .lambda_slash_no_default, .star (.ref .lambda_param_no_default),
    .star (.ref .lambda_param_with_default), .opt (.ref .lambda_star_etc)]

theorem params_alt0 (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (hr : Room toks) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (he : EndsEof toks)
    (hp : pos.val < toks.val.length) (hfit : SeedsFit .lambda_parameters seeds pos.val)
    (hS0 : ListSpec st toks src .lambda_slash_no_default lambda.parse_lambda_slash_no_default x)
    (hN : RuleSpec st toks src .lambda_param_no_default lambda.parse_lambda_param_no_default x)
    (hW : SpecG st toks src .lambda_param_with_default lambda.parse_lambda_param_with_default x)
    (hS : SpecG st toks src .lambda_star_etc lambda.parse_lambda_star_etc x) :
    AltSpec st toks src seeds pos lambda.slash_no_default_parameters x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n paramsAlt0) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .lambda_parameters pos.val nodes
        (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n paramsAlt0) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val
        .lambda_slash_no_default).bind
        (kont st (specSrc src) (specToks toks) n
          [.star (.ref .lambda_param_no_default), .star (.ref .lambda_param_with_default),
            .opt (.ref .lambda_star_etc)] []) := by
    funext n
    show SQ st _ _ n _ [] pos.val = _
    rw [SQ_ref]
  rw [hF]
  unfold lambda.slash_no_default_parameters lambda.repeat_param_no_default
  step with WP.spec_and (hS0 seeds s pos he (SeedsFit.lower hfit (by simp [rank])) hg hp hml hm hms)
    (parse_lambda_slash_no_default_solid toks src s pos x hg hr (by scalar_tac)) as ⟨r1, s1, h1, hsol⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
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
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      cases err with
      | InvalidSyntax o =>
        exact eventually_bind (ev_run g6) (eventually_const (fun n => by simp [kont, resOf]))
      | TooDeep o =>
        show (Spec.run _ _ _ f [] _ _).bind _ = none
        rw [run_none_of_parseRule (parseRule_none_le st _ _ hf g6)]
        rfl
      | TooLarge => exact g6
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩,
        eventually_bind (ev_run g6) (eventually_const (fun n => by simp [kont, resOf]))⟩
    | some slash =>
      simp only []
      obtain ⟨vs, hsa, hmv⟩ := g6
      obtain ⟨h31, h32, h33, h34⟩ := g3
      have hsolS : SolidEnd toks slash.«end».val := hsol slash rfl
      have hqlt : slash.«end».val < toks.val.length := solidEnd_lt he hsolS
      have hpl : pos.val ≤ (specToks toks).length := by simp [specToks]; scalar_tac
      have hposq : pos.val < slash.«end».val :=
        specAns_adv st _ _ .lambda_slash_no_default pos.val _ _ rfl hpl hsa
      have hsz : slash.value.val.length + pos.val ≤ slash.«end».val := by
        rcases h33 with h | h
        · exact h
        · scalar_tac
      have hfitN : ∀ e : Nat, slash.«end».val ≤ e → SeedsFit .lambda_param_no_default seeds e :=
        fun e h => fit_ge hfit (by simp [rank]) (by scalar_tac)
      step with repeat_nd_loop_step st toks src seeds hr he x f slash.«end» hf hfitN hN
        (toks.val.length - slash.«end».val + 1) s1 ⟨alloc.vec.Vec.new tree.NodeId, slash.«end»⟩ []
        (by simp only []; scalar_tac) (Nat.le_refl _) hqlt
        (by unfold SeqL; simp [alloc.vec.Vec.new]; scalar_tac) g1 (by rw [g2.1]; exact hml) g5 g7
        as ⟨r2, s2, l1, l2, l3⟩
      step as ⟨cf2, hcf2⟩
      cases cf2 with
      | Break residual =>
        cases residual with
        | Ok y' => exact nomatch y'
        | Err e =>
          simp only [unbranch] at hcf2
          subst hcf2
          step*
          obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
          refine ⟨l1, g2.trans l2, trivial, trivial, trivial, ?_⟩
          refine agree_bind (run_mono_fn st _ _ _ _) (ev_run hsa) ?_
          cases e with
          | InvalidSyntax o => exact ev_star_err st src toks _ _ _ _ l3
          | TooDeep o => exact none_star_here st src toks _ _ _ _ _ l3
          | TooLarge => exact l3
      | Continue q =>
        simp only [unbranch] at hcf2
        subst hcf2
        obtain ⟨c1, c2, c3, c4, c5, ids, acc', c6, c7, c8, c9, c10⟩ := l3
        simp only [] at c1 c2 c3 c6 c8 c9 c10
        have hnew : (alloc.vec.Vec.new tree.NodeId).val = [] := rfl
        rw [hnew, List.nil_append] at c6
        simp only [List.nil_append] at c10
        have hsolq : SolidEnd toks q.«end».val := by
          rcases c3 with h | h
          · rw [h]; exact hsolS
          · exact h
        have hqlt2 : q.«end».val < toks.val.length := solidEnd_lt he hsolq
        step with parameters_tail_spec st toks src seeds hr he x f hf q.«end» hqlt2
          (fun e h => fit_ge hfit (by simp [rank]) (by scalar_tac))
          (fun e h => fit_ge hfit (by simp [rank]) (by scalar_tac)) hW hS s2 l1
          (by rw [l2.1, g2.1]; exact hml) c4 c5 as ⟨r3, s3, k1, k2, k3⟩
        step as ⟨cf1, hcf1⟩
        cases cf1 with
        | Break residual =>
          cases residual with
          | Ok y' => exact nomatch y'
          | Err e =>
            simp only [unbranch] at hcf1
            subst hcf1
            step*
            obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
            refine ⟨k1, (g2.trans l2).trans k2, trivial, trivial, trivial, ?_⟩
            refine agree_bind (run_mono_fn st _ _ _ _) (ev_run hsa) ?_
            cases e with
            | InvalidSyntax o => exact ev_star_ok st src toks _ _ _ _ _ _ _ c10 (k3 _)
            | TooDeep o => exact none_star_after st src toks _ _ _ _ _ _ _ c10 (k3 _)
            | TooLarge => exact k3
        | Continue val1 =>
          simp only [unbranch] at hcf1
          subst hcf1
          obtain ⟨m1, m2, m3, m4, m5, m6, accB, d, hmp, hd, hev⟩ := k3
          have hsolE : SolidEnd toks val1.«end».val := by
            rcases m3 with h | h
            · rw [h]; exact hsolq
            · exact h
          have hlt : pos.val < val1.«end».val := by scalar_tac
          have hgr : Grow s1 s3 := l2.trans k2
          simp only []
          step with params_finish st toks src s3 ⟨slash.value, none,
              q.items, val1.names_with_default, val1.star_etc⟩ pos val1.«end» k1 hr hp hlt m2 hsolE
            (by simp [partsSz, slashOptSz]; have := c1.1; scalar_tac) 0
            (.seq [.val (.nodes vs), .list acc', .list accB, d]) vs [] (Spec.nodesOf acc') []
            (Spec.pairsOf accB) d
            ((params_action st _ _ _ _).1 _ _ _ _) (hmv.grow hgr.2) ⟨MeansAll.nil _, MeansPairs.nil _⟩
            (by rw [c6]; exact c7.meansAll.grow k2.2) hmp hd as ⟨r4, s4, n1, n2, n3, n4⟩
          refine ⟨n1, ((g2.trans l2).trans k2).trans n2, ?_⟩
          rcases n4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hq⟩
          · exact ⟨trivial, trivial, trivial, hbig⟩
          · refine ⟨⟨by scalar_tac, m2, hid⟩, ⟨by scalar_tac, by scalar_tac, hsolE.2.2⟩,
              ⟨by rw [n3]; exact MemoCorrect.grow m4 n2.2, by rw [n3]; exact m5⟩,
              .seq [.val (.nodes vs), .list acc', .list accB, d], ?_, hq⟩
            refine eventually_bind (ev_run hsa) ?_
            show Eventually (fun n => SQ st _ _ n _ ([] ++ [.val (.nodes vs)]) _) _
            have h := ev_star_ok st src toks _ _ ([] ++ [Spec.PTree.val (.nodes vs)]) _ _ _
              (.ok (.seq ([] ++ [.val (.nodes vs)] ++ [.list acc'] ++ [.list accB] ++ [d])) val1.«end».val)
              c10 (hev _)
            simp only [List.nil_append, List.cons_append] at h ⊢
            exact h

end seedbed_python.parser
