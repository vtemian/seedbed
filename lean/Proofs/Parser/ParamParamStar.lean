import Proofs.Parser.ParamParam
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def defParamStarBody : RuleFn := fun src s pos x => do
  let b ← parser.«at» s pos token.TokenKind.Name
  if b
  then
    let i ← pos + 1#usize
    let (r1, state1) ← parameter.parse_star_annotation src s i x
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      match val1 with
      | none =>
        let r2 ← no_match tree.NodeId
        ok (r2, state1)
      | some annotation =>
        action.add_annotated_arg state1 pos (some annotation.value) annotation.«end»
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r2, state1)
  else
    let r1 ← no_match tree.NodeId
    ok (r1, s)

theorem parse_param_star_annotation_eq :
    parameter.parse_param_star_annotation = viaDescend defParamStarBody := by
  funext src s pos x
  unfold parameter.parse_param_star_annotation viaDescend defParamStarBody
  rfl

def paramStarAlt : Spec.Peg Spec.Rule := .seq [.tok .Name, .ref .star_annotation]

theorem param_star_body : Spec.pythonGrammar.body .param_star_annotation =
    .choice ([] ++ [paramStarAlt]) := rfl

theorem param_star_not_leftRec :
    Spec.pythonGrammar.leftRec .param_star_annotation = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem param_star_action (toks : List Spec.Tok) (p q t : Nat) (a : Spec.Node) :
    Spec.pythonGrammar.action src toks .param_star_annotation p q (.alt 0 (.seq [.tok t, .val (.node a)])) =
      .node (.arg (some a) (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.spineAction,
    Spec.paramStarAnnotationAction]

theorem param_star_alt (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .param_star_annotation seeds pos.val)
    (he : EndsEof toks) (hp : pos.val < toks.val.length) (hr : Room toks)
    (hA : RuleSpec toks src .star_annotation parameter.parse_star_annotation x) :
    AltSpec toks src seeds pos defParamStarBody x
      (fun n => cx (specSrc src) (specToks toks) pos.val n paramStarAlt) f
      (fun nodes t hit => ActQ (specSrc src) (specToks toks) .param_star_annotation pos.val nodes
        (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold defParamStarBody
  step with at_kind_spec s pos .Name (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .Name ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i, hi⟩
    have hi' : i.val = pos.val + 1 := hi
    have hF : (fun n => cx (specSrc src) (specToks toks) pos.val n paramStarAlt) = fun n =>
        SQ (specSrc src) (specToks toks) n [.ref .star_annotation] [.tok pos.val] (pos.val + 1) := by
      funext n
      show SQ _ _ n _ [] pos.val = _
      rw [SQ_tok]
      simp only [hk', ↓reduceIte, List.nil_append]
    rw [hF]
    step with hA seeds s i he (SeedsFit.later hfit (by rw [hi]; scalar_tac)) hg (by rw [hi]; exact hnext)
      hml hm hms as ⟨r1, s1, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
    rw [hi'] at g6
    have hAA := agree_of_agrees (agrees_fuel_le _ _ .star_annotation _ _ hf _ g6) (Q := fun _ _ => True)
      (fun _ _ _ => trivial)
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
        exact ⟨g1, g2, trivial, trivial, trivial, exit_ref _ _ [] _ _ f hAA (by simp)⟩
    | Continue val1 =>
      simp only [unbranch] at hcf1
      subst hcf1
      cases val1 with
      | none =>
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, exit_ref _ _ [] _ _ f hAA (by simp)⟩
      | some hit =>
        obtain ⟨av, hsa, hmv⟩ := g6
        obtain ⟨g31, g32, g33⟩ := g3
        step with add_annotated_arg_spec toks s1 pos hit.«end» (some hit.value) g1 hr (by scalar_tac) g32
          as ⟨r2, s2, f1, f2, f3, f4⟩
        rcases f4 with ⟨rfl, hlen'⟩ | ⟨id, nm, rfl, hid, hpl, hel, hn⟩
        · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hlen'⟩
        · obtain ⟨hs0, hs1, hs2⟩ := g4
          refine ⟨f1, g2.trans f2, ⟨by scalar_tac, g32, by rw [viewOf_nodes hn]; simp [hid]⟩,
            ⟨hs0, hs1, hs2⟩,
            ⟨by rw [f3]; exact MemoCorrect.grow g5 f2.2, by rw [f3]; exact g7⟩, ?_⟩
          refine lift_ref _ _ .star_annotation [] [.tok pos.val] (pos.val + 1) hit.«end».val
            (.val (.node av)) f (ev_run hsa) ?_
          refine ⟨.seq [.tok pos.val, .val (.node av)], eventually_const (fun n => rfl),
            .arg (some av) (Spec.extra (specToks toks) pos.val hit.«end».val), ?_, ?_⟩
          · exact param_star_action _ _ _ _ _
          · rw [extra_range toks pos.val hit.«end».val hp hs1 hs0 hs2, hn]
            exact arg_means_ann (viewOf s1) id hit.value nm _ av hid hmv
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val .Name ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx, paramStarAlt, Spec.exec, Spec.execSeq, hk'])⟩

theorem param_star_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize) (hr : Room toks)
    (hA : RuleSpec toks src .star_annotation parameter.parse_star_annotation x) :
    RawSpec toks src .param_star_annotation defParamStarBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt toks src seeds .param_star_annotation _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec toks src seeds pos x _ _ _ 0 _
      (param_star_alt toks src seeds pos x _ (by scalar_tac) hfit he hp hr hA))
  rw [chain_run _ _ .param_star_annotation pos.val [] paramStarAlt (param_star_not_leftRec)
    (param_star_body) n]
  rfl

theorem parse_param_star_annotation_step (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hA : ∀ c, c.val + 1 = b.val →
      RuleSpec toks src .star_annotation parameter.parse_star_annotation c) :
    RuleSpec toks src .param_star_annotation parameter.parse_param_star_annotation b := by
  rw [parse_param_star_annotation_eq]
  exact desc_rule_step toks src .param_star_annotation defParamStarBody b
    (fun c hc => param_star_raw_step toks src c hr (hA c hc))

end seedbed_python.parser
