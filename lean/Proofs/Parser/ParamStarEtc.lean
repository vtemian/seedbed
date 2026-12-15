import Proofs.Parser.ParamStarNoName
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def defStarKwds : PairFnT StarEtc := fun source state pos budget => do
  let (r3, state3) ← parameter.parse_kwds source state pos budget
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

theorem def_star_kwds_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (he : EndsEof toks)
    (hp : pos.val < toks.val.length)
    (hfit : SeedsFit .star_etc seeds pos.val)
    (hact : ∀ q v, (Spec.grammar st).action (specSrc src) (specToks toks) .star_etc pos.val q
      (.alt 3 (.seq [.val (.node v)])) = .starEtc none [] (some v))
    (hK : RuleSpec st toks src .kwds parameter.parse_kwds y) :
    AltSpecG st toks src seeds pos defStarKwds y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (passAlt .kwds)) f
      (fun nodes t hit => ActQG st (specSrc src) (specToks toks) .star_etc pos.val nodes
        (.alt 3 t) hit) := by
  intro s hg hml hm hms
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (passAlt .kwds)) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val .kwds).bind
        (tailRes (fun tr => .seq [tr])) := funext (fun n => passX st _ _ pos.val n .kwds)
  rw [hF]
  unfold defStarKwds
  step with hK seeds s pos he (SeedsFit.lower hfit (by decide)) hg hp hml hm hms as ⟨r1, s1, h1⟩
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

def orLvl (A B : PairFnT StarEtc) : PairFnT StarEtc := fun src state pos val => do
  let (r1, state1) ← A src state pos val
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none => B src state1 pos val
    | some _ => ok (core.result.Result.Ok val1, state1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit StarEtc)) (core.convert.FromSame error.ParseError) residual
    ok (r2, state1)

theorem orElseG_eq_orLvl (A B : PairFnT StarEtc) : orElseG A B = orLvl A B := by
  funext src s pos x
  unfold orElseG orLvl
  refine congrArg (fun k => Std.bind (A src s pos x) k) ?_
  funext p
  obtain ⟨r, s1⟩ := p
  dsimp only [uncurry]
  refine congrArg (fun k => Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) k) ?_
  funext cf
  cases cf with
  | Break residual => rfl
  | Continue val => cases val <;> rfl

def defStarEtcBody : PairFnT StarEtc :=
  orElseG (fun a b c d => parameter.star_with_name a b c d .Plain)
    (orElseG (fun a b c d => parameter.star_with_name a b c d .Star)
      (orElseG parameter.star_without_name defStarKwds))

theorem parse_star_etc_eq : parameter.parse_star_etc = viaDescendG defStarEtcBody := by
  unfold defStarEtcBody
  simp only [orElseG_eq_orLvl]
  funext src s pos x
  unfold parameter.parse_star_etc viaDescendG orLvl defStarKwds
  rfl

theorem star_etc_body (st : Spec.Stubs) :
    (Spec.grammar st).body .star_etc =
      .choice ([defStarNameAlt .param_no_default, defStarNameAlt .param_no_default_star_annotation,
        defStarCommaAlt] ++ [passAlt .kwds]) := rfl

theorem star_etc_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .star_etc = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem star_etc_action (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q : Nat) :
    (∀ i, i < 2 → ∀ e a b k, (Spec.grammar st).action src toks .star_etc p q
      (.alt i (.seq [.tok e, .val (.node a), .list b, k])) =
        .starEtc (some a) (Spec.pairsOf b) (Spec.optNode k)) ∧
    (∀ e1 e2 b k, (Spec.grammar st).action src toks .star_etc p q
      (.alt 2 (.seq [.tok e1, .tok e2, .list b, k])) =
        .starEtc none (Spec.pairsOf b) (Spec.optNode k)) ∧
    (∀ v, (Spec.grammar st).action src toks .star_etc p q (.alt 3 (.seq [.val (.node v)])) =
        .starEtc none [] (some v)) := by
  refine ⟨fun i hi e a b k => ?_, fun e1 e2 b k => ?_, fun v => ?_⟩
  · match i, hi with
    | 0, _ =>
      simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.starEtcAction]
    | 1, _ =>
      simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.starEtcAction]
  · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.starEtcAction]
  · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.starEtcAction]

theorem star_etc_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (hr : Room toks) (x : Usize)
    (hN : RuleSpec st toks src .param_no_default parameter.parse_param_no_default x)
    (hS : RuleSpec st toks src .param_no_default_star_annotation
      parameter.parse_param_no_default_star_annotation x)
    (hM : SpecG st toks src .param_maybe_default parameter.parse_param_maybe_default x)
    (hK : RuleSpec st toks src .kwds parameter.parse_kwds x) :
    RawSpecG st toks src .star_etc defStarEtcBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold defStarEtcBody
  refine raw_of_altG st toks src seeds .star_etc _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElseG_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (defStarNameAlt .param_no_default))
      (def_star_name_alt .Plain .param_no_default parameter.parse_param_no_default (fun _ _ _ _ => rfl) 0
        st toks src seeds hr pos x _ (by scalar_tac) he hfit
        (fun q e a b k => (star_etc_action st _ _ pos.val q).1 0 (by decide) e a b k) hN hM hK)
      (orElseG_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 1 _
        (cx_mono st (specSrc src) (specToks toks) pos.val (defStarNameAlt .param_no_default_star_annotation))
        (def_star_name_alt .Star .param_no_default_star_annotation
          parameter.parse_param_no_default_star_annotation (fun _ _ _ _ => rfl) 1
          st toks src seeds hr pos x _ (by scalar_tac) he hfit
          (fun q e a b k => (star_etc_action st _ _ pos.val q).1 1 (by decide) e a b k) hS hM hK)
        (orElseG_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 2 _
          (cx_mono st (specSrc src) (specToks toks) pos.val defStarCommaAlt)
          (def_star_comma_alt st toks src seeds hr pos x _ (by scalar_tac) he hfit
            (fun q e1 e2 b k => (star_etc_action st _ _ pos.val q).2.1 e1 e2 b k) hM hK)
          (last_specG st toks src seeds pos x _ _ _ 3 _
            (def_star_kwds_alt st toks src seeds pos x _ (by scalar_tac) he hp hfit
              (fun q v => (star_etc_action st _ _ pos.val q).2.2 v) hK)))))
  rw [chain_run st _ _ .star_etc pos.val [defStarNameAlt .param_no_default,
    defStarNameAlt .param_no_default_star_annotation, defStarCommaAlt] (passAlt .kwds)
    (star_etc_not_leftRec st) (star_etc_body st) n]
  rfl

theorem parse_star_etc_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hN : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .param_no_default parameter.parse_param_no_default c)
    (hS : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .param_no_default_star_annotation
        parameter.parse_param_no_default_star_annotation c)
    (hM : ∀ c, c.val + 1 = b.val →
      SpecG st toks src .param_maybe_default parameter.parse_param_maybe_default c)
    (hK : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .kwds parameter.parse_kwds c) :
    SpecG st toks src .star_etc parameter.parse_star_etc b := by
  rw [parse_star_etc_eq]
  exact desc_g_step st toks src .star_etc defStarEtcBody b
    (fun c hc => star_etc_raw_step st toks src hr c (hN c hc) (hS c hc) (hM c hc) (hK c hc))

end seedbed_python.parser
