import Proofs.Parser.KwargsAlt0
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def kwOnly1 : PairFnT ArgsT := fun src s pos x => argument.keywords_only src s pos x .OrStarred

def kwOnly2 : PairFnT ArgsT := fun src s pos x => argument.keywords_only src s pos x .OrDoubleStarred

def kwargsBody : PairFnT ArgsT :=
  orElseG argument.starred_then_double_starred (orElseG kwOnly1 kwOnly2)

def lvl2 : PairFnT ArgsT := fun src state1 pos val => do
  let (r2, state2) ← argument.keywords_only src state1 pos val argument.KeywordItem.OrStarred
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | core.ops.control_flow.ControlFlow.Continue val2 =>
    match val2 with
    | none => argument.keywords_only src state2 pos val argument.KeywordItem.OrDoubleStarred
    | some _ => ok (core.result.Result.Ok val2, state2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit ArgsT)) (core.convert.FromSame error.ParseError) residual
    ok (r3, state2)

theorem kwargs_level2_eq : orElseG kwOnly1 kwOnly2 = lvl2 := by
  funext src s pos x
  unfold orElseG kwOnly1 kwOnly2 lvl2
  refine congrArg (fun k => Std.bind (argument.keywords_only src s pos x argument.KeywordItem.OrStarred) k) ?_
  funext p
  obtain ⟨r, s1⟩ := p
  dsimp only [uncurry]
  refine congrArg (fun k => Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) k) ?_
  funext cf
  cases cf with
  | Break residual => rfl
  | Continue val => cases val <;> rfl

def lvl1 : PairFnT ArgsT := fun src state pos val => do
    let (r1, state1) ← argument.starred_then_double_starred src state pos val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      match val1 with
      | none => lvl2 src state1 pos val
      | some _ => ok (core.result.Result.Ok val1, state1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit ArgsT)) (core.convert.FromSame error.ParseError) residual
      ok (r2, state1)

theorem kwargs_level1_eq : orElseG argument.starred_then_double_starred lvl2 = lvl1 := by
  funext src s pos x
  unfold orElseG lvl1
  refine congrArg (fun k => Std.bind (argument.starred_then_double_starred src s pos x) k) ?_
  funext p
  obtain ⟨r, s1⟩ := p
  dsimp only [uncurry]
  refine congrArg (fun k => Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) k) ?_
  funext cf
  cases cf with
  | Break residual => rfl
  | Continue val => cases val <;> rfl

theorem kwargs_level0_eq : argument.parse_kwargs = viaDescendG lvl1 := by
  funext src s pos x
  unfold argument.parse_kwargs viaDescendG lvl1 lvl2
  rfl

theorem parse_kwargs_eq : argument.parse_kwargs = viaDescendG kwargsBody := by
  unfold kwargsBody
  rw [kwargs_level2_eq, kwargs_level1_eq, kwargs_level0_eq]

theorem kwargs_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize)
    (hS1 : RuleSpec st toks src .kwarg_or_starred argument.parse_kwarg_or_starred x)
    (hS2 : RuleSpec st toks src .kwarg_or_double_starred argument.parse_kwarg_or_double_starred x)
    (hr : Room toks) :
    RawSpecG st toks src .kwargs kwargsBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altG st toks src seeds .kwargs _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElseG_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val kwargsAlt0)
      (kwargs_alt0 st toks src seeds hr x _ (by scalar_tac) pos he hfit hp hS1 hS2)
      (orElseG_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 1 _
        (cx_mono st (specSrc src) (specToks toks) pos.val kwargsAlt1)
        (kw_only_alt st toks src seeds hr .OrStarred argument.parse_kwarg_or_starred .kwarg_or_starred x _
          (by scalar_tac) pos he (SeedsFit.lower hfit (by simp [rank])) hp rfl keyword_item_starred hS1
          (fun m p q v h => kwarg_or_starred_shape st _ _ m p q v h) 1
          (fun q a => (kwargs_action st (specToks toks) pos.val q).2.1 a))
        (last_specG st toks src seeds pos x _ _ _ 2 _
          (kw_only_alt st toks src seeds hr .OrDoubleStarred argument.parse_kwarg_or_double_starred
            .kwarg_or_double_starred x _ (by scalar_tac) pos he (SeedsFit.lower hfit (by simp [rank])) hp rfl
            keyword_item_double hS2
            (fun m p q v h => by
              obtain ⟨h1, h2⟩ := kwarg_or_double_starred_shape st _ _ m p q v h
              exact Or.inr ⟨h1, h2⟩) 2
            (fun q a => (kwargs_action st (specToks toks) pos.val q).2.2 a)))))
  rw [chain_run st _ _ .kwargs pos.val [kwargsAlt0, kwargsAlt1] kwargsAlt2 (kwargs_not_leftRec st)
    (kwargs_body st) n]
  rfl

theorem parse_kwargs_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hS1 : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .kwarg_or_starred argument.parse_kwarg_or_starred c)
    (hS2 : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .kwarg_or_double_starred argument.parse_kwarg_or_double_starred c) :
    SpecG st toks src .kwargs argument.parse_kwargs b := by
  rw [parse_kwargs_eq]
  exact desc_g_step st toks src .kwargs kwargsBody b
    (fun c hc => kwargs_raw_step st toks src c (hS1 c hc) (hS2 c hc) hr)

end seedbed_python.parser
