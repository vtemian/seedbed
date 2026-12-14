import Proofs.Parser.LambdaDefTailSpec
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem lambdef_tail_none (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x i : Usize) (f : Nat)
    (hf : f ≤ x.val / 2) (hfit : SeedsFit .lambdef seeds pos.val) (he : EndsEof toks) (hr : Room toks)
    (hp : pos.val < toks.val.length) (hi : i.val = pos.val + 1)
    (hE : RuleSpec st toks src .expression expression.parse_expression x)
    (s1 : Parser) (hg : Good toks s1) (hml : s1.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val)
    (hms : MemoSolid toks s1.memo.val) :
    lambdefTail src s1 none i pos i x ⦃ r s' =>
      AltPost st toks src seeds pos (LamF st toks src pos i none) f (LamQ st toks src pos) s1 r s' ⦄ := by
  have ht := hg.1
  unfold lambdefTail
  step with at_kind_spec s1 i .Colon (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s1 i.val .Colon ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i1, hi1⟩
    step with hE seeds s1 i1 he (SeedsFit.later hfit (by scalar_tac)) hg (by rw [hi1]; exact hnext) hml hm hms
      as ⟨r2, s2, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
    rw [hi1] at g6
    have hAA := agree_of_agrees (agrees_fuel_le st _ _ .expression _ _ hf _ g6) (Q := fun _ _ => True)
      (fun _ _ _ => trivial)
    step as ⟨cf, hcf⟩
    cases cf with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e =>
        simp only [unbranch] at hcf
        subst hcf
        step*
        subst_vars
        refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
        cases e <;> exact lift_tok st _ _ _ _ _ _ _ hk' (exit_ref st _ _ _ _ _ _ hAA (by simp [resErr]))
    | Continue val =>
      simp only [unbranch] at hcf
      subst hcf
      cases val with
      | none =>
        simp only []
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩,
          lift_tok st _ _ _ _ _ _ _ hk' (exit_ref st _ _ _ _ _ _ hAA (by simp))⟩
      | some body =>
        simp only []
        obtain ⟨bv, hsa, hmv⟩ := g6
        have hev := ev_run hsa
        obtain ⟨g31, g32, g33⟩ := g3
        step with empty_arguments_means toks s2 i g1 hr (by rw [← ht]; exact hlt) as ⟨r3, s3, e1, e2, e3, e4⟩
        step as ⟨cf3, hcf3⟩
        cases cf3 with
        | Break residual =>
          cases residual with
          | Ok y => exact nomatch y
          | Err e =>
            simp only [unbranch] at hcf3
            subst hcf3
            step*
            subst_vars
            obtain ⟨hh, hbig⟩ | ⟨id, hid, _⟩ := e4
            · cases hh
              exact ⟨e1, g2.trans e2, trivial, trivial, trivial, hbig⟩
            · exact absurd hid (by simp)
        | Continue val3 =>
          simp only [unbranch] at hcf3
          subst hcf3
          simp only []
          rcases e4 with ⟨hh, hbig⟩ | ⟨id, hid, hlt', hmean⟩
          · cases hh
          · cases hid
            step with finish_range toks s3 (.Expr (.Lambda val3 body.value)) pos body.«end» e1 hr
              (by scalar_tac) g32 as ⟨r4, s4, f1, f2, f3, f4⟩
            have hgr : Grow s2 s3 := e2
            rcases f4 with ⟨rfl, hlen⟩ | ⟨id', rfl, hid', hpl, hel, hn⟩
            · exact ⟨f1, (g2.trans e2).trans f2, trivial, trivial, trivial, hlen⟩
            · obtain ⟨hs0, hs1, hs2⟩ := g4
              refine ⟨f1, (g2.trans e2).trans f2, ⟨by scalar_tac, g32, by rw [viewOf_nodes hn]; simp [hid']⟩,
                ⟨hs0, hs1, hs2⟩,
                ⟨by rw [f3, e3]; exact MemoCorrect.grow g5 (e2.trans f2).2, by rw [f3, e3]; exact g7⟩,
                .seq [.tok pos.val, optArg none, .tok i.val, .val (.node bv)],
                lift_tok_ev st _ _ _ _ _ _ hk' (lift_ref_ev st _ _ _ _ _ _ _ _ hev
                  (eventually_const (fun n => by simp [SQ_nil]))),
                ⟨.lambda (.arguments [] [] none [] [] none []
                    (Spec.extra (specToks toks) (pos.val + 1) (pos.val + 1))) bv
                  (Spec.extra (specToks toks) pos.val body.«end».val),
                  lambdef_action_none st _ _ _ _ _ _, ?_⟩⟩
              rw [extra_range toks pos.val body.«end».val hpl hel hs0 hs2, hn]
              have hmean' : Means (viewOf s3) val3
                  (.arguments [] [] none [] [] none [] (Spec.extra (specToks toks) (pos.val + 1) (pos.val + 1))) := by
                rw [← hi]
                exact hmean
              exact lambda_means (viewOf s3) id' val3 body.value _ _ bv hid' hmean' (hmv.grow e2.2)
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [LamF, SQ_tok, kindAt_of_not_at toks s1 i.val .Colon ht (fun h => hb (hbb.mpr h))])⟩

end seedbed_python.parser
