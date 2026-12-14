import Proofs.Parser.LambdaParamsAlt2
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def paramsAlt1 : Spec.Peg Spec.Rule :=
  .seq [.ref .lambda_slash_with_default, .star (.ref .lambda_param_with_default),
    .opt (.ref .lambda_star_etc)]

theorem params_alt1 (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (hr : Room toks) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (he : EndsEof toks)
    (hp : pos.val < toks.val.length) (hfit : SeedsFit .lambda_parameters seeds pos.val)
    (hD : SpecG st toks src .lambda_slash_with_default lambda.parse_lambda_slash_with_default x)
    (hW : SpecG st toks src .lambda_param_with_default lambda.parse_lambda_param_with_default x)
    (hS : SpecG st toks src .lambda_star_etc lambda.parse_lambda_star_etc x) :
    AltSpec st toks src seeds pos lambda.slash_with_default_parameters x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n paramsAlt1) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .lambda_parameters pos.val nodes
        (.alt 1 t) hit) := by
  intro s hg hml hm hms
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n paramsAlt1) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val
        .lambda_slash_with_default).bind
        (kont st (specSrc src) (specToks toks) n
          [.star (.ref .lambda_param_with_default), .opt (.ref .lambda_star_etc)] []) := by
    funext n
    show SQ st _ _ n _ [] pos.val = _
    rw [SQ_ref]
  rw [hF]
  unfold lambda.slash_with_default_parameters
  step with hD seeds s pos he (SeedsFit.lower hfit (by simp [rank])) hg hp hml hm hms as ⟨r1, s1, h1⟩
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
      obtain ⟨v, hsa, ps, prs, rfl, hm1, hm2⟩ := g6
      obtain ⟨h31, h32, h33⟩ := g3
      have hqlt : slash.«end».val < toks.val.length := solidEnd_lt he g4
      have hpl : pos.val ≤ (specToks toks).length := by simp [specToks]; scalar_tac
      have hposq : pos.val < slash.«end».val :=
        specAns_adv st _ _ .lambda_slash_with_default pos.val _ _ rfl hpl hsa
      have hsz : slashSz slash.value + pos.val ≤ slash.«end».val := h33.2
      step with parameters_tail_spec st toks src seeds hr he x f hf slash.«end» hqlt
        (fun e h => fit_ge hfit (by simp [rank]) (by scalar_tac))
        (fun e h => fit_ge hfit (by simp [rank]) (by scalar_tac)) hW hS s1 g1
        (by rw [g2.1]; exact hml) g5 g7 as ⟨r2, s2, k1, k2, k3⟩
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
          refine ⟨k1, g2.trans k2, trivial, trivial, trivial, ?_⟩
          refine agree_bind (run_mono_fn st _ _ _ _) (ev_run hsa) ?_
          cases e with
          | InvalidSyntax o => exact k3 _
          | TooDeep o => exact k3 _
          | TooLarge => exact k3
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        obtain ⟨m1, m2, m3, m4, m5, m6, accB, d, hmp, hd, hev⟩ := k3
        have hsolE : SolidEnd toks val1.«end».val := by
          rcases m3 with h | h
          · rw [h]; exact g4
          · exact h
        have hlt : pos.val < val1.«end».val := by scalar_tac
        simp only []
        step with params_finish st toks src s2 ⟨alloc.vec.Vec.new tree.NodeId, some slash.value,
            alloc.vec.Vec.new tree.NodeId, val1.names_with_default, val1.star_etc⟩ pos val1.«end» k1 hr hp hlt
          m2 hsolE
          (by simp [partsSz, slashOptSz, alloc.vec.Vec.new]; scalar_tac) 1
          (.seq [.val (.slashDefaults ps prs), .list accB, d]) [] ps [] prs (Spec.pairsOf accB) d
          ((params_action st _ _ _ _).2.1 _ _ _ _) (MeansAll.nil _) ⟨hm1.grow k2.2, hm2.grow k2.2⟩
          (MeansAll.nil _) hmp hd as ⟨r3, s3, n1, n2, n3, n4⟩
        refine ⟨n1, (g2.trans k2).trans n2, ?_⟩
        rcases n4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hq⟩
        · exact ⟨trivial, trivial, trivial, hbig⟩
        · refine ⟨⟨by scalar_tac, m2, hid⟩, ⟨by scalar_tac, by scalar_tac, hsolE.2.2⟩,
            ⟨by rw [n3]; exact MemoCorrect.grow m4 n2.2, by rw [n3]; exact m5⟩,
            .seq [.val (.slashDefaults ps prs), .list accB, d], ?_, hq⟩
          have hT := hev ([] ++ [Spec.PTree.val (.slashDefaults ps prs)])
          refine eventually_bind (ev_run hsa) ?_
          show Eventually (fun n => SQ st _ _ n _ ([] ++ [.val (.slashDefaults ps prs)]) _) _
          simp only [List.nil_append, List.cons_append] at hT ⊢
          exact hT

end seedbed_python.parser
