import Proofs.Parser.DefinitionFunctionTail
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem fn_params_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .function_def_raw seeds pos.val) (he : EndsEof toks)
    (hP : RuleSpec st toks src .params parameter.parse_params x)
    (hE : RuleSpec st toks src .expression expression.parse_expression x)
    (hF : RuleSpec st toks src .func_type_comment definition.parse_func_type_comment x)
    (hB : ListSpec st toks src .block compound.parse_block x)
    (s s1 : Parser) (head : definition.FunctionHead) (decs : Slice tree.NodeId) (i : Usize)
    (isA : Bool) (k : Nat) (tv dv : List Spec.Node) (acc0 : List (Spec.PTree Spec.Value))
    (hpos : pos.val < head.next.val) (hstart : head.start.val = pos.val)
    (hA : head.is_async = isA) (hti : i.val < toks.val.length)
    (htr : head.name = (toks.val[i.val]'hti).range)
    (hg1 : Good toks s1) (hgr : Grow s s1) (hml : s1.memo.val.length = toks.val.length)
    (hmem : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val)
    (hms : MemoSolid toks s1.memo.val)
    (hmt : MeansAll (viewOf s1) head.type_params.val tv) (hmd : MeansAll (viewOf s1) decs.val dv)
    (hact : ∀ lp rp ps av, Spec.paramsOf (specToks toks) lp ps = some av →
      FnAct st (specSrc src) (specToks toks) pos.val k isA (Spec.tokSpan (specToks toks) i.val)
        tv av (acc0 ++ [.tok lp, ps, .tok rp])) :
    definition.function_parameters src s1 x decs head ⦃ r s' =>
      AltPostS st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n fnParamItems acc0 head.next.val) f
        (FunQ st (specSrc src) (specToks toks) pos.val k dv) s r s' ⦄ := by
  have ht1 := hg1.1
  unfold definition.function_parameters
  step with at_kind_spec s1 head.next .Lpar
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b, hb⟩
  split
  · rename_i hbt
    obtain ⟨hlt, hkk⟩ := hb.mp hbt
    have hk := kindAt_of_at toks s1 head.next.val .Lpar ht1 hlt hkk
    have hnx := next_lt_at he ht1 hlt hkk (by simp)
    step as ⟨j, hj⟩
    step with hP seeds s1 j he (SeedsFit.later hfit (by scalar_tac)) hg1 (by scalar_tac) hml hmem hms
      as ⟨r1, s2, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
    rw [hj] at g6
    step as ⟨cf, hcf⟩
    cases cf with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e =>
        simp only [unbranch] at hcf
        subst hcf
        step*
        obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
        exact ⟨g1, hgr.trans g2, trivial, trivial, trivial,
          lift_tok st _ _ _ _ _ _ _ hk (olr_err st toks src _ _ _ _ hf _ _ _ _ g6)⟩
    | Continue val =>
      simp only [unbranch] at hcf
      subst hcf
      cases val with
      | none =>
        simp only [bind_ok]
        step with at_kind_spec s2 j .Rpar
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
        split
        · rename_i hb1t
          obtain ⟨hlt1, hkk1⟩ := hb1.mp hb1t
          have hk1 := kindAt_of_at toks s2 j.val .Rpar g1.1 hlt1 hkk1
          have hk1' : Spec.kindAt (specToks toks) (head.next.val + 1) = some .Rpar := by rw [← hj]; exact hk1
          have hnx1 := next_lt_at he g1.1 hlt1 hkk1 (by simp)
          step as ⟨i1, hi1⟩
          have hps : Spec.paramsOf (specToks toks) head.next.val (.opt none) =
              some (.arguments [] [] none [] [] none []
                (Spec.extra (specToks toks) (head.next.val + 1) (head.next.val + 1))) := rfl
          refine WP.spec_mono (fn_tail_spec st toks src seeds hr pos x f hf hfit he hE hF hB s s2
            { head with next := i1, params := none, empty_at := j } decs i isA k
            (.arguments [] [] none [] [] none [] (Spec.extra (specToks toks) (head.next.val + 1)
              (head.next.val + 1))) tv dv
            (((acc0 ++ [.tok head.next.val]) ++ [.opt none]) ++ [.tok (head.next.val + 1)])
            (by scalar_tac) hstart hA hti htr (by scalar_tac) g1 (hgr.trans g2)
            (by rw [g2.1]; exact hml) g5 g7 (fun a h => by cases h)
            (fun _ => by simp [hj]) (hmt.grow g2.2) (hmd.grow g2.2)
            (fun q c rt ft bs rv hrt => by
              simpa using hact head.next.val (head.next.val + 1) (.opt none) _ hps q c rt ft bs rv hrt)) ?_
          rintro ⟨r2, s3⟩ ⟨t1, t2, t3, t4, t5, t6⟩
          have hi1' : i1.val = head.next.val + 1 + 1 := by scalar_tac
          simp only [hi1'] at t6
          exact ⟨t1, t2, t3, t4, t5, lift_tok st _ _ _ _ _ _ _ hk
            (lift_optref_miss st _ _ _ _ _ _ _ (ev_run g6)
              (lift_tok st _ _ _ _ _ _ _ hk1' t6))⟩
        · rename_i hb1t
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
          have hn1 := kindAt_of_not_at toks s2 j.val .Rpar g1.1 (fun h => hb1t (hb1.mpr h))
          have hn1' : Spec.kindAt (specToks toks) (head.next.val + 1) ≠ some .Rpar := by rw [← hj]; exact hn1
          exact ⟨g1, hgr.trans g2, trivial, trivial, ⟨g5, g7⟩, lift_tok st _ _ _ _ _ _ _ hk
            (lift_optref_miss st _ _ _ _ _ _ _ (ev_run g6) (ev_tok_no st _ _ .Rpar _ _ _ hn1'))⟩
      | some hit =>
        simp only [bind_ok]
        obtain ⟨v, hsa, hmv⟩ := g6
        obtain ⟨g31, g32, g33⟩ := g3
        step with at_kind_spec s2 hit.«end» .Rpar
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
        split
        · rename_i hb1t
          obtain ⟨hlt1, hkk1⟩ := hb1.mp hb1t
          have hk1 := kindAt_of_at toks s2 hit.«end».val .Rpar g1.1 hlt1 hkk1
          have hnx1 := next_lt_at he g1.1 hlt1 hkk1 (by simp)
          step as ⟨i1, hi1⟩
          have hps : Spec.paramsOf (specToks toks) head.next.val (.opt (some (.val (.node v)))) = some v := rfl
          refine WP.spec_mono (fn_tail_spec st toks src seeds hr pos x f hf hfit he hE hF hB s s2
            { head with next := i1, params := some hit.value, empty_at := j } decs i isA k v tv dv
            (((acc0 ++ [.tok head.next.val]) ++ [.opt (some (.val (.node v)))]) ++ [.tok hit.«end».val])
            (by scalar_tac) hstart hA hti htr (by scalar_tac) g1 (hgr.trans g2)
            (by rw [g2.1]; exact hml) g5 g7
            (fun a h => by
              have : hit.value = a := by simpa using h
              rw [← this]; exact hmv)
            (fun h => by cases h) (hmt.grow g2.2) (hmd.grow g2.2)
            (fun q c rt ft bs rv hrt => by
              simpa using hact head.next.val hit.«end».val (.opt (some (.val (.node v)))) _ hps q c rt ft bs rv hrt)) ?_
          rintro ⟨r2, s3⟩ ⟨t1, t2, t3, t4, t5, t6⟩
          have hi1' : i1.val = hit.«end».val + 1 := by scalar_tac
          simp only [hi1'] at t6
          exact ⟨t1, t2, t3, t4, t5, lift_tok st _ _ _ _ _ _ _ hk
            (lift_optref_hit st _ _ _ _ _ _ _ _ _ (ev_run hsa)
              (lift_tok st _ _ _ _ _ _ _ hk1 t6))⟩
        · rename_i hb1t
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
          have hn1 := kindAt_of_not_at toks s2 hit.«end».val .Rpar g1.1 (fun h => hb1t (hb1.mpr h))
          exact ⟨g1, hgr.trans g2, trivial, trivial, ⟨g5, g7⟩, lift_tok st _ _ _ _ _ _ _ hk
            (lift_optref_hit st _ _ _ _ _ _ _ _ _ (ev_run hsa) (ev_tok_no st _ _ .Rpar _ _ _ hn1))⟩
  · rename_i hbt
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    have hk' := kindAt_of_not_at toks s1 head.next.val .Lpar ht1 (fun h => hbt (hb.mpr h))
    exact ⟨hg1, hgr, trivial, trivial, ⟨hmem, hms⟩, ev_tok_no st _ _ .Lpar _ _ _ hk'⟩

end seedbed_python.parser
