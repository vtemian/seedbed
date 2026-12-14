import Proofs.Parser.LambdaDefTailNone
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem lambdef_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .lambdef seeds pos.val)
    (he : EndsEof toks) (hp : pos.val < toks.val.length) (hr : Room toks)
    (hP : RuleSpec st toks src .lambda_params lambda.parse_lambda_params x)
    (hE : RuleSpec st toks src .expression expression.parse_expression x) :
    AltSpec st toks src seeds pos lambdefBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n lambdefAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .lambdef pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold lambdefBody
  step with at_kind_spec s pos .KwLambda (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .KwLambda ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i, hi⟩
    have hi' : i.val = pos.val + 1 := hi
    have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n lambdefAlt) = fun n =>
        SQ st (specSrc src) (specToks toks) n [.opt (.ref .lambda_params), .tok .Colon, .ref .expression]
          [.tok pos.val] (pos.val + 1) := by
      funext n
      show SQ st _ _ n _ [] pos.val = _
      rw [SQ_tok]
      simp only [hk', ↓reduceIte, List.nil_append]
    rw [hF]
    step with hP seeds s i he (SeedsFit.later hfit (by rw [hi]; scalar_tac)) hg (by rw [hi]; exact hnext)
      hml hm hms as ⟨r1, s1, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
    rw [hi'] at g6
    step as ⟨cf1, hcf1⟩
    cases cf1 with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err err =>
        simp only [unbranch] at hcf1
        subst hcf1
        step*
        obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
        exact ⟨g1, g2, trivial, trivial, trivial, lco_errN st toks src _ _ _ _ hf _ _ _ _ g6⟩
    | Continue val1 =>
      simp only [unbranch] at hcf1
      subst hcf1
      cases val1 with
      | none =>
        simp only [bind_ok]
        have hml1 : s1.memo.val.length = toks.val.length := by rw [g2.1]; exact hml
        step with lambdef_tail_none st toks src seeds pos x i f hf hfit he hr hp hi' hE s1 g1 hml1 g5 g7
          as ⟨r2, s2, tt⟩
        obtain ⟨t1, t2, t3, t4, t5, t6⟩ := tt
        refine ⟨t1, g2.trans t2, t3, t4, t5, ?_⟩
        have hev := ev_run g6
        refine lift_opt_none st _ _ .lambda_params _ [.tok pos.val] (pos.val + 1) f hev ?_
        unfold LamF LamQ at t6
        rw [hi'] at t6
        exact t6
      | some hit =>
        simp only [bind_ok]
        obtain ⟨av, hsa, hmv⟩ := g6
        have hml1 : s1.memo.val.length = toks.val.length := by rw [g2.1]; exact hml
        have hlen : pos.val + 1 ≤ hit.«end».val := by
          have := g3.1
          scalar_tac
        step with lambdef_tail_some st toks src seeds pos x i hit.«end» hit.value av f hf hfit he hr hp hlen hE
          s1 g1 hml1 g5 g7 hmv as ⟨r2, s2, tt⟩
        obtain ⟨t1, t2, t3, t4, t5, t6⟩ := tt
        refine ⟨t1, g2.trans t2, t3, t4, t5, ?_⟩
        refine lift_opt_some st _ _ .lambda_params _ [.tok pos.val] (pos.val + 1) hit.«end».val
          (.val (.node av)) f (ev_run hsa) ?_
        unfold LamF LamQ at t6
        exact t6
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val .KwLambda ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx, lambdefAlt, Spec.exec, Spec.execSeq, hk'])⟩

theorem lambdef_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize) (hr : Room toks)
    (hP : RuleSpec st toks src .lambda_params lambda.parse_lambda_params x)
    (hE : RuleSpec st toks src .expression expression.parse_expression x) :
    RawSpec st toks src .lambdef lambdefBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .lambdef _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (lambdef_alt st toks src seeds pos x _ (by scalar_tac) hfit he hp hr hP hE))
  rw [chain_run st _ _ .lambdef pos.val [] lambdefAlt (lambdef_not_leftRec st) (lambdef_body st) n]
  rfl

theorem parse_lambdef_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hP : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .lambda_params lambda.parse_lambda_params c)
    (hE : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .expression expression.parse_expression c) :
    RuleSpec st toks src .lambdef expression.parse_lambdef b := by
  rw [parse_lambdef_eq]
  exact desc_rule_step st toks src .lambdef lambdefBody b
    (fun c hc => lambdef_raw_step st toks src c hr (hP c hc) (hE c hc))

end seedbed_python.parser
