import Proofs.Parser.DefinitionFunctionParams
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def fnFromDef (source : Slice U8) (state : Parser) (pos x def_ : Usize) (is_async : Bool)
    (decorators : Slice tree.NodeId) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let b ← parser.«at» state def_ token.TokenKind.KwDef
  if b
  then
    let i ← def_ + 1#usize
    let b1 ← parser.«at» state i token.TokenKind.Name
    if b1
    then
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice token.Token) state.tokens i
      let i1 ← def_ + 2#usize
      let (r, state1) ← type_param.parse_type_params source state i1 x
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (type_params, lpar) ←
          match val with
          | none => ok (alloc.vec.Vec.new tree.NodeId, i1)
          | some hit => ok (hit.value, hit.«end»)
        definition.function_parameters source state1 x decorators
          { start := pos, next := lpar, is_async, «name» := t.range, type_params, params := none,
            empty_at := lpar }
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
        ok (r1, state1)
    else
      let r ← no_match tree.NodeId
      ok (r, state)
  else
    let r ← no_match tree.NodeId
    ok (r, state)

theorem fn_from_def_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (pos x def_ : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .function_def_raw seeds pos.val) (he : EndsEof toks)
    (hL : ListSpec st toks src .type_params type_param.parse_type_params x)
    (hP : RuleSpec st toks src .params parameter.parse_params x)
    (hE : RuleSpec st toks src .expression expression.parse_expression x)
    (hF : RuleSpec st toks src .func_type_comment definition.parse_func_type_comment x)
    (hB : ListSpec st toks src .block compound.parse_block x)
    (s : Parser) (decs : Slice tree.NodeId) (isA : Bool) (k : Nat) (dv : List Spec.Node)
    (accD : List (Spec.PTree Spec.Value))
    (hpos : pos.val ≤ def_.val) (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hmem : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) (hmd : MeansAll (viewOf s) decs.val dv)
    (hfn : ∀ tv optT lp rp ps av, Spec.orelseOf optT = some tv →
      Spec.paramsOf (specToks toks) lp ps = some av →
      FnAct st (specSrc src) (specToks toks) pos.val k isA (Spec.tokSpan (specToks toks) (def_.val + 1)) tv av
        ((accD ++ [.tok def_.val, .tok (def_.val + 1), optT]) ++ [.tok lp, ps, .tok rp])) :
    fnFromDef src s pos x def_ isA decs ⦃ r s' =>
      AltPostS st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n (.tok .KwDef :: .tok .Name :: fnRest) accD def_.val)
        f (FunQ st (specSrc src) (specToks toks) pos.val k dv) s r s' ⦄ := by
  have ht := hg.1
  unfold fnFromDef
  step with at_kind_spec s def_ .KwDef
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b, hb⟩
  split
  · rename_i hbt
    obtain ⟨hlt, hkk⟩ := hb.mp hbt
    have hk0 := kindAt_of_at toks s def_.val .KwDef ht hlt hkk
    step as ⟨i, hi⟩
    step with at_kind_spec s i .Name
      (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
    split
    · rename_i hb1t
      obtain ⟨hlt1, hkk1⟩ := hb1.mp hb1t
      have hk1 := kindAt_of_at toks s i.val .Name ht hlt1 hkk1
      have hk1' : Spec.kindAt (specToks toks) (def_.val + 1) = some .Name := by rw [← hi]; exact hk1
      have hnext := next_lt_at he ht hlt1 hkk1 (by simp)
      have hti : i.val < toks.val.length := by rw [← ht]; exact hlt1
      step as ⟨t, htv⟩
      step as ⟨i1, hi1⟩
      have hi1' : i1.val = def_.val + 2 := by scalar_tac
      have htr : t.range = (toks.val[i.val]'hti).range := by
        subst ht; simp [htv]
      step with hL seeds s i1 he (SeedsFit.later hfit (by rw [hi1']; scalar_tac)) hg
        (by rw [hi1']; scalar_tac) hml hmem hms as ⟨r1, s1, h1⟩
      obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
      rw [hi1'] at g6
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
          exact ⟨g1, g2, trivial, trivial, trivial,
            lift_tok st _ _ _ _ _ _ _ hk0 (lift_tok st _ _ _ _ _ _ _ hk1'
              (olc_err st toks src _ _ _ _ hf _ _ _ _ g6))⟩
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        cases val1 with
        | none =>
          simp only [bind_ok]
          have hT : Spec.orelseOf (.opt none) = some [] := rfl
          refine WP.spec_mono (fn_params_spec st toks src seeds hr pos x f hf hfit he hP hE hF hB s s1
            { start := pos, next := i1, is_async := isA, «name» := t.range,
              type_params := alloc.vec.Vec.new tree.NodeId, params := none, empty_at := i1 }
            decs i isA k [] dv (((accD ++ [.tok def_.val]) ++ [.tok (def_.val + 1)]) ++ [.opt none])
            (by scalar_tac) rfl rfl hti htr g1 g2 (by rw [g2.1]; exact hml) g5 g7
            (by simpa [alloc.vec.Vec.new] using MeansAll.nil _) (hmd.grow g2.2)
            (fun lp rp ps av hP' => by
              rw [hi]; simpa using hfn [] (.opt none) lp rp ps av hT hP')) ?_
          rintro ⟨r2, s2⟩ ⟨t1, t2, t3, t4, t5, t6⟩
          rw [hi1'] at t6
          exact ⟨t1, t2, t3, t4, t5, lift_tok st _ _ _ _ _ _ _ hk0 (lift_tok st _ _ _ _ _ _ _ hk1'
            (lift_optref_miss st _ _ _ _ _ _ _ (ev_run g6) t6))⟩
        | some hit =>
          simp only [bind_ok]
          obtain ⟨vs, hsa, hmv⟩ := g6
          obtain ⟨g31, g32, g33, g34⟩ := g3
          have hT : Spec.orelseOf (.opt (some (.val (.nodes vs)))) = some vs := rfl
          refine WP.spec_mono (fn_params_spec st toks src seeds hr pos x f hf hfit he hP hE hF hB s s1
            { start := pos, next := hit.«end», is_async := isA, «name» := t.range,
              type_params := hit.value, params := none, empty_at := hit.«end» }
            decs i isA k vs dv
            (((accD ++ [.tok def_.val]) ++ [.tok (def_.val + 1)]) ++ [.opt (some (.val (.nodes vs)))])
            (by scalar_tac) rfl rfl hti htr g1 g2 (by rw [g2.1]; exact hml) g5 g7 hmv (hmd.grow g2.2)
            (fun lp rp ps av hP' => by
              rw [hi]; simpa using hfn vs (.opt (some (.val (.nodes vs)))) lp rp ps av hT hP')) ?_
          rintro ⟨r2, s2⟩ ⟨t1, t2, t3, t4, t5, t6⟩
          exact ⟨t1, t2, t3, t4, t5, lift_tok st _ _ _ _ _ _ _ hk0 (lift_tok st _ _ _ _ _ _ _ hk1'
            (lift_optref_hit st _ _ _ _ _ _ _ _ _ (ev_run hsa) t6))⟩
    · rename_i hb1t
      have hk1 := kindAt_of_not_at toks s i.val .Name ht (fun h => hb1t (hb1.mpr h))
      have hk1' : Spec.kindAt (specToks toks) (def_.val + 1) ≠ some .Name := by rw [← hi]; exact hk1
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hmem, hms⟩, eventually_const (fun n => by simp [SQ_tok, hk0, hk1'])⟩
  · rename_i hbt
    have hk0 := kindAt_of_not_at toks s def_.val .KwDef ht (fun h => hbt (hb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hmem, hms⟩, eventually_const (fun n => by
      simp [SQ_tok, hk0])⟩

end seedbed_python.parser
