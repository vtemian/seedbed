import Proofs.Parser.DefinitionFunctionBlock
import Proofs.Parser.CompClauses
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def fnColon (source : Slice U8) (state1 : Parser) (colon x : Usize)
    (head : definition.FunctionHead) (returns : Option tree.NodeId) (decorators : Slice tree.NodeId) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let b ← parser.«at» state1 colon token.TokenKind.Colon
  if b
  then
    let j ← colon + 1#usize
    let (r1, state2) ← definition.parse_func_type_comment source state1 j x
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let body_start ←
        match val1 with
        | none => ok j
        | some hit => ok hit.«end»
      fnBlock source state2 body_start x head returns decorators
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r2, state2)
  else
    let r1 ← no_match tree.NodeId
    ok (r1, state1)

theorem fn_colon_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .function_def_raw seeds pos.val) (he : EndsEof toks)
    (hF : RuleSpec st toks src .func_type_comment definition.parse_func_type_comment x)
    (hB : ListSpec st toks src .block compound.parse_block x)
    (s s1 : Parser) (head : definition.FunctionHead) (returns : Option tree.NodeId)
    (decs : Slice tree.NodeId) (colon i : Usize) (isA : Bool) (k : Nat) (av : Spec.Node)
    (rv : Option Spec.Node) (tv dv : List Spec.Node) (accT : List (Spec.PTree Spec.Value))
    (rt : Spec.PTree Spec.Value) (hrt : Spec.returnsOf rt = some rv)
    (hpos : pos.val ≤ colon.val) (hstart : head.start.val = pos.val)
    (hA : head.is_async = isA) (hti : i.val < toks.val.length)
    (htr : head.name = (toks.val[i.val]'hti).range) (hel : head.empty_at.val < toks.val.length)
    (hg1 : Good toks s1) (hgr : Grow s s1) (hml : s1.memo.val.length = toks.val.length)
    (hmem : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val)
    (hms : MemoSolid toks s1.memo.val)
    (hav1 : ∀ a, head.params = some a → Means (viewOf s1) a av)
    (hav2 : head.params = none → av = .arguments [] [] none [] [] none []
      (Spec.extra (specToks toks) head.empty_at.val head.empty_at.val))
    (hret : OptMeans (viewOf s1) returns rv)
    (hmt : MeansAll (viewOf s1) head.type_params.val tv) (hmd : MeansAll (viewOf s1) decs.val dv)
    (hact : FnAct st (specSrc src) (specToks toks) pos.val k isA (Spec.tokSpan (specToks toks) i.val)
      tv av accT) :
    fnColon src s1 colon x head returns decs ⦃ r s' =>
      AltPostS st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n
          [.tok .Colon, .opt (.ref .func_type_comment), .ref .block] (accT ++ [rt]) colon.val) f
        (FunQ st (specSrc src) (specToks toks) pos.val k dv) s r s' ⦄ := by
  have ht1 := hg1.1
  unfold fnColon
  step with at_kind_spec s1 colon .Colon
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b, hb⟩
  split
  · rename_i hbt
    obtain ⟨hlt, hkk⟩ := hb.mp hbt
    have hk := kindAt_of_at toks s1 colon.val .Colon ht1 hlt hkk
    have hnx := next_lt_at he ht1 hlt hkk (by simp)
    step as ⟨j, hj⟩
    step with hF seeds s1 j he (SeedsFit.later hfit (by scalar_tac)) hg1 (by scalar_tac) hml hmem hms
      as ⟨r1, s2, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
    rw [hj] at g6
    step as ⟨cf1, hcf1⟩
    cases cf1 with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e =>
        simp only [unbranch] at hcf1
        subst hcf1
        step*
        obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
        exact ⟨g1, hgr.trans g2, trivial, trivial, trivial,
          lift_tok st _ _ _ _ _ _ _ hk (olr_err st toks src _ _ _ _ hf _ _ _ _ g6)⟩
    | Continue val1 =>
      simp only [unbranch] at hcf1
      subst hcf1
      cases val1 with
      | none =>
        simp only [bind_ok]
        refine WP.spec_mono (fn_block_spec st toks src seeds hr pos x f hf hfit he hB s s2 head returns decs j i
          isA k av rv tv dv (((accT ++ [rt]) ++ [.tok colon.val]) ++ [.opt none]) (by scalar_tac)
          (by scalar_tac) hstart hA hti htr hel g1 (hgr.trans g2) (by rw [g2.1]; exact hml) g5 g7
          (fun a h => (hav1 a h).grow g2.2) hav2 (hret.grow g2.2) (hmt.grow g2.2) (hmd.grow g2.2)
          (fun q bs' => by simpa using hact q colon.val rt (.opt none) bs' rv hrt)) ?_
        rintro ⟨r2, s3⟩ ⟨t1, t2, t3, t4, t5, t6⟩
        rw [hj] at t6
        exact ⟨t1, t2, t3, t4, t5, lift_tok st _ _ _ _ _ _ _ hk
          (lift_optref_miss st _ _ _ _ _ _ _ (ev_run g6) t6)⟩
      | some hit =>
        simp only [bind_ok]
        obtain ⟨v, hsa, hmv⟩ := g6
        obtain ⟨g31, g32, g33⟩ := g3
        have hlt2 := notEof_lt he (notEof_of_solid g4)
        refine WP.spec_mono (fn_block_spec st toks src seeds hr pos x f hf hfit he hB s s2 head returns decs
          hit.«end» i isA k av rv tv dv
          (((accT ++ [rt]) ++ [.tok colon.val]) ++ [.opt (some (.val (.node v)))]) hlt2
          (by scalar_tac) hstart hA hti htr hel g1 (hgr.trans g2) (by rw [g2.1]; exact hml) g5 g7
          (fun a h => (hav1 a h).grow g2.2) hav2 (hret.grow g2.2) (hmt.grow g2.2) (hmd.grow g2.2)
          (fun q bs' => by simpa using hact q colon.val rt (.opt (some (.val (.node v)))) bs' rv hrt)) ?_
        rintro ⟨r2, s3⟩ ⟨t1, t2, t3, t4, t5, t6⟩
        exact ⟨t1, t2, t3, t4, t5, lift_tok st _ _ _ _ _ _ _ hk
          (lift_optref_hit st _ _ _ _ _ _ _ _ _ (ev_run hsa) t6)⟩
  · rename_i hbt
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    have hk' := kindAt_of_not_at toks s1 colon.val .Colon ht1 (fun h => hbt (hb.mpr h))
    exact ⟨hg1, hgr, trivial, trivial, ⟨hmem, hms⟩, ev_tok_no st _ _ .Colon _ _ colon.val hk'⟩

end seedbed_python.parser
