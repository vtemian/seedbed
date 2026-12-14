import Proofs.Parser.LambdaStarNoName
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def starKwds : PairFnT StarEtc := fun source state pos budget => do
  let (r3, state3) ← lambda.parse_lambda_kwds source state pos budget
  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
  match cf3 with
  | core.ops.control_flow.ControlFlow.Continue val3 =>
    match val3 with
    | none =>
      let r4 ← no_match StarEtc
      ok (r4, state3)
    | some kwds =>
      let se ← action.star_etc none (alloc.vec.Vec.new NameDefaultPair) (some kwds.value)
      let r4 ← matched se kwds.«end»
      ok (r4, state3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r4 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit StarEtc)) (core.convert.FromSame error.ParseError) residual
    ok (r4, state3)

theorem star_kwds_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (he : EndsEof toks)
    (hp : pos.val < toks.val.length)
    (hfit : SeedsFit .lambda_star_etc seeds pos.val)
    (hact : ∀ q v, (Spec.grammar st).action (specSrc src) (specToks toks) .lambda_star_etc pos.val q
      (.alt 2 (.seq [.val (.node v)])) = .starEtc none [] (some v))
    (hK : RuleSpec st toks src .lambda_kwds lambda.parse_lambda_kwds y) :
    AltSpecG st toks src seeds pos starKwds y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (passAlt .lambda_kwds)) f
      (fun nodes t hit => ActQG st (specSrc src) (specToks toks) .lambda_star_etc pos.val nodes
        (.alt 2 t) hit) := by
  intro s hg hml hm hms
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (passAlt .lambda_kwds)) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val .lambda_kwds).bind
        (tailRes (fun tr => .seq [tr])) := funext (fun n => passX st _ _ pos.val n .lambda_kwds)
  rw [hF]
  unfold starKwds
  step with hK seeds s pos he (SeedsFit.lower hfit (by simp [rank])) hg hp hml hm hms as ⟨r1, s1, h1⟩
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
      exact ⟨g1, g2, trivial, trivial, trivial,
        opk_err st toks src _ _ _ _ hf _ (fun _ => tailRes (fun tr => .seq [tr])) (fun n => rfl) _ g6⟩
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit StarEtc))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩,
        eventually_bind (ev_run g6) (eventually_const (fun n => by simp [tailRes, resOf]))⟩
    | some kwds =>
      simp only []
      obtain ⟨v, hsa, hmv⟩ := g6
      obtain ⟨h31, h32, h33⟩ := g3
      have hse : action.star_etc none (alloc.vec.Vec.new NameDefaultPair) (some kwds.value) =
          ok ⟨none, alloc.vec.Vec.new NameDefaultPair, some kwds.value⟩ := rfl
      rw [hse]
      simp only [bind_ok]
      step as ⟨r4, hr4⟩
      subst hr4
      refine ⟨g1, g2, ⟨h31, h32, ⟨⟨⟨fun k hk => by simp at hk, fun pr hpr => by
          simp [alloc.vec.Vec.new] at hpr⟩, fun k hk => ?_⟩, ?_⟩⟩, g4, ⟨g5, g7⟩,
        .seq [.val (.node v)], eventually_bind (ev_run hsa)
          (eventually_const (fun n => by simp [tailRes, resOf])),
        .starEtc none [] (some v), hact _ _, none, [], some v, rfl, trivial, MeansPairs.nil _, hmv⟩
      · have : kwds.value = k := by simpa using hk
        subst this
        exact h33
      · unfold starSz
        simp [alloc.vec.Vec.new]
        scalar_tac

def starLvl2 : PairFnT StarEtc := fun src state1 pos val => do
  let (r2, state2) ← starWithoutName src state1 pos val
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | core.ops.control_flow.ControlFlow.Continue val2 =>
    match val2 with
    | none => starKwds src state2 pos val
    | some _ => ok (core.result.Result.Ok val2, state2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit StarEtc)) (core.convert.FromSame error.ParseError) residual
    ok (r3, state2)

theorem star_level2_eq : orElseG starWithoutName starKwds = starLvl2 := by
  funext src s pos x
  unfold orElseG starLvl2
  refine congrArg (fun k => Std.bind (starWithoutName src s pos x) k) ?_
  funext p
  obtain ⟨r, s1⟩ := p
  dsimp only [uncurry]
  refine congrArg (fun k => Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) k) ?_
  funext cf
  cases cf with
  | Break residual => rfl
  | Continue val => cases val <;> rfl

def starLvl1 : PairFnT StarEtc := fun src state pos val => do
  let (r1, state1) ← starWithName src state pos val
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none => starLvl2 src state1 pos val
    | some _ => ok (core.result.Result.Ok val1, state1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit StarEtc)) (core.convert.FromSame error.ParseError) residual
    ok (r2, state1)

theorem star_level1_eq : orElseG starWithName starLvl2 = starLvl1 := by
  funext src s pos x
  unfold orElseG starLvl1
  refine congrArg (fun k => Std.bind (starWithName src s pos x) k) ?_
  funext p
  obtain ⟨r, s1⟩ := p
  dsimp only [uncurry]
  refine congrArg (fun k => Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) k) ?_
  funext cf
  cases cf with
  | Break residual => rfl
  | Continue val => cases val <;> rfl

def starEtcBody : PairFnT StarEtc := orElseG starWithName (orElseG starWithoutName starKwds)

theorem parse_lambda_star_etc_eq : lambda.parse_lambda_star_etc = viaDescendG starEtcBody := by
  unfold starEtcBody
  rw [star_level2_eq, star_level1_eq]
  funext src s pos x
  unfold lambda.parse_lambda_star_etc viaDescendG starLvl1 starLvl2 starKwds
  simp only [star_with_name_eq, star_without_name_eq]
  rfl

theorem lambda_star_etc_body (st : Spec.Stubs) :
    (Spec.grammar st).body .lambda_star_etc =
      .choice ([starNameAlt, starCommaAlt] ++ [passAlt .lambda_kwds]) := rfl

theorem lambda_star_etc_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .lambda_star_etc = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem lambda_star_etc_action (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q : Nat) :
    (∀ e a b k, (Spec.grammar st).action src toks .lambda_star_etc p q
      (.alt 0 (.seq [.tok e, .val (.node a), .list b, k])) =
        .starEtc (some a) (Spec.pairsOf b) (Spec.optNode k)) ∧
    (∀ e1 e2 b k, (Spec.grammar st).action src toks .lambda_star_etc p q
      (.alt 1 (.seq [.tok e1, .tok e2, .list b, k])) =
        .starEtc none (Spec.pairsOf b) (Spec.optNode k)) ∧
    (∀ v, (Spec.grammar st).action src toks .lambda_star_etc p q (.alt 2 (.seq [.val (.node v)])) =
        .starEtc none [] (some v)) := by
  refine ⟨fun e a b k => ?_, fun e1 e2 b k => ?_, fun v => ?_⟩ <;>
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
      Spec.lambdaStarEtcAction]

theorem lambda_star_etc_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (hr : Room toks) (x : Usize)
    (hN : RuleSpec st toks src .lambda_param_no_default lambda.parse_lambda_param_no_default x)
    (hM : SpecG st toks src .lambda_param_maybe_default lambda.parse_lambda_param_maybe_default x)
    (hK : RuleSpec st toks src .lambda_kwds lambda.parse_lambda_kwds x) :
    RawSpecG st toks src .lambda_star_etc starEtcBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold starEtcBody
  refine raw_of_altG st toks src seeds .lambda_star_etc _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElseG_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val starNameAlt)
      (star_name_alt st toks src seeds hr pos x _ (by scalar_tac) he hfit
        (fun q e a b k => (lambda_star_etc_action st _ _ pos.val q).1 e a b k) hN hM hK)
      (orElseG_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 1 _
        (cx_mono st (specSrc src) (specToks toks) pos.val starCommaAlt)
        (star_comma_alt st toks src seeds hr pos x _ (by scalar_tac) he hfit
          (fun q e1 e2 b k => (lambda_star_etc_action st _ _ pos.val q).2.1 e1 e2 b k) hM hK)
        (last_specG st toks src seeds pos x _ _ _ 2 _
          (star_kwds_alt st toks src seeds pos x _ (by scalar_tac) he hp hfit
            (fun q v => (lambda_star_etc_action st _ _ pos.val q).2.2 v) hK))))
  rw [chain_run st _ _ .lambda_star_etc pos.val [starNameAlt, starCommaAlt] (passAlt .lambda_kwds)
    (lambda_star_etc_not_leftRec st) (lambda_star_etc_body st) n]
  rfl

theorem parse_lambda_star_etc_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hN : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .lambda_param_no_default lambda.parse_lambda_param_no_default c)
    (hM : ∀ c, c.val + 1 = b.val →
      SpecG st toks src .lambda_param_maybe_default lambda.parse_lambda_param_maybe_default c)
    (hK : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .lambda_kwds lambda.parse_lambda_kwds c) :
    SpecG st toks src .lambda_star_etc lambda.parse_lambda_star_etc b := by
  rw [parse_lambda_star_etc_eq]
  exact desc_g_step st toks src .lambda_star_etc starEtcBody b
    (fun c hc => lambda_star_etc_raw_step st toks src hr c (hN c hc) (hM c hc) (hK c hc))

end seedbed_python.parser
