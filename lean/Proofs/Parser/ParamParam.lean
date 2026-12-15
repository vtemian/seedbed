import Proofs.Parser.ParamArg
import Proofs.Parser.ParamAnnotation
import Proofs.Parser.LambdaDefBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def defParamBody : RuleFn := fun src s pos x => do
  let b ← parser.«at» s pos token.TokenKind.Name
  if b
  then
    let i ← pos + 1#usize
    let (r1, state1) ← parameter.parse_annotation src s i x
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (annotation, «end») ←
        match val1 with
        | none => ok (none, i)
        | some hit => ok (some hit.value, hit.«end»)
      action.add_annotated_arg state1 pos annotation «end»
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r2, state1)
  else
    let r1 ← no_match tree.NodeId
    ok (r1, s)

theorem parse_param_eq : parameter.parse_param = viaDescend defParamBody := by
  funext src s pos x
  unfold parameter.parse_param viaDescend defParamBody
  rfl

def paramAlt : Spec.Peg Spec.Rule := .seq [.tok .Name, .opt (.ref .annotation)]

theorem param_body (st : Spec.Stubs) : (Spec.grammar st).body .param =
    .choice ([] ++ [paramAlt]) := rfl

theorem param_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .param = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem param_action_none (st : Spec.Stubs) (toks : List Spec.Tok) (p q t : Nat) :
    (Spec.grammar st).action src toks .param p q (.alt 0 (.seq [.tok t, .opt none])) =
      .node (.arg none (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.paramAction]

theorem param_action_some (st : Spec.Stubs) (toks : List Spec.Tok) (p q t : Nat) (a : Spec.Node) :
    (Spec.grammar st).action src toks .param p q (.alt 0 (.seq [.tok t, .opt (some (.val (.node a)))])) =
      .node (.arg (some a) (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.paramAction]

theorem param_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .param seeds pos.val)
    (he : EndsEof toks) (hp : pos.val < toks.val.length) (hr : Room toks)
    (hA : RuleSpec st toks src .annotation parameter.parse_annotation x) :
    AltSpec st toks src seeds pos defParamBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n paramAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .param pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold defParamBody
  step with at_kind_spec s pos .Name (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .Name ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk (by simp)
    have hkt : (toks.val[pos.val]'(by rw [← ht]; exact hlt)).kind = .Name := by
      subst ht; exact hkk
    step as ⟨i, hi⟩
    have hi' : i.val = pos.val + 1 := hi
    have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n paramAlt) = fun n =>
        SQ st (specSrc src) (specToks toks) n [.opt (.ref .annotation)] [.tok pos.val] (pos.val + 1) := by
      funext n
      show SQ st _ _ n _ [] pos.val = _
      rw [SQ_tok]
      simp only [hk', ↓reduceIte, List.nil_append]
    rw [hF]
    step with hA seeds s i he (SeedsFit.later hfit (by rw [hi]; scalar_tac)) hg (by rw [hi]; exact hnext)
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
        step with add_annotated_arg_spec toks s1 pos i none g1 hr (by scalar_tac) (by scalar_tac)
          as ⟨r2, s2, f1, f2, f3, f4⟩
        rcases f4 with ⟨rfl, hlen⟩ | ⟨id, nm, rfl, hid, hpl, hel, hn⟩
        · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hlen⟩
        · have hpe : i.val - 1 = pos.val := by scalar_tac
          have hsol : Spec.isLayoutKind (toks.val[i.val - 1]).kind = false := by
            simp only [hpe, hkt, Spec.isLayoutKind]
          refine ⟨f1, g2.trans f2, ⟨by scalar_tac, by scalar_tac, by rw [viewOf_nodes hn]; simp [hid]⟩,
            ⟨by scalar_tac, by scalar_tac, hsol⟩,
            ⟨by rw [f3]; exact MemoCorrect.grow g5 f2.2, by rw [f3]; exact g7⟩, ?_⟩
          refine lift_opt_none st _ _ .annotation _ [.tok pos.val] (pos.val + 1) f (ev_run g6) ?_
          refine ⟨.seq [.tok pos.val, .opt none], eventually_const (fun n => by
              show SQ _ _ _ n [] _ _ = some (.ok _ i.val)
              rw [hi']; rfl),
            .arg none (Spec.extra (specToks toks) pos.val i.val), ?_, ?_⟩
          · exact param_action_none st _ _ _ _
          · rw [extra_range toks pos.val i.val hp (by scalar_tac) (by scalar_tac) hsol, hn]
            exact arg_means (viewOf s1) id nm _ hid
      | some hit =>
        simp only [bind_ok]
        obtain ⟨av, hsa, hmv⟩ := g6
        have hlen : pos.val + 1 ≤ hit.«end».val := by
          have := g3.1
          scalar_tac
        obtain ⟨g31, g32, g33⟩ := g3
        step with add_annotated_arg_spec toks s1 pos hit.«end» (some hit.value) g1 hr (by scalar_tac) g32
          as ⟨r2, s2, f1, f2, f3, f4⟩
        rcases f4 with ⟨rfl, hlen'⟩ | ⟨id, nm, rfl, hid, hpl, hel, hn⟩
        · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hlen'⟩
        · obtain ⟨hs0, hs1, hs2⟩ := g4
          refine ⟨f1, g2.trans f2, ⟨by scalar_tac, g32, by rw [viewOf_nodes hn]; simp [hid]⟩,
            ⟨hs0, hs1, hs2⟩,
            ⟨by rw [f3]; exact MemoCorrect.grow g5 f2.2, by rw [f3]; exact g7⟩, ?_⟩
          refine lift_opt_some st _ _ .annotation _ [.tok pos.val] (pos.val + 1) hit.«end».val
            (.val (.node av)) f (ev_run hsa) ?_
          refine ⟨.seq [.tok pos.val, .opt (some (.val (.node av)))], eventually_const (fun n => rfl),
            .arg (some av) (Spec.extra (specToks toks) pos.val hit.«end».val), ?_, ?_⟩
          · exact param_action_some st _ _ _ _ _
          · rw [extra_range toks pos.val hit.«end».val hp hs1 hs0 hs2, hn]
            exact arg_means_ann (viewOf s1) id hit.value nm _ av hid hmv
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val .Name ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx, paramAlt, Spec.exec, Spec.execSeq, hk'])⟩

theorem param_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize) (hr : Room toks)
    (hA : RuleSpec st toks src .annotation parameter.parse_annotation x) :
    RawSpec st toks src .param defParamBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .param _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (param_alt st toks src seeds pos x _ (by scalar_tac) hfit he hp hr hA))
  rw [chain_run st _ _ .param pos.val [] paramAlt (param_not_leftRec st) (param_body st) n]
  rfl

theorem parse_param_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hA : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .annotation parameter.parse_annotation c) :
    RuleSpec st toks src .param parameter.parse_param b := by
  rw [parse_param_eq]
  exact desc_rule_step st toks src .param defParamBody b
    (fun c hc => param_raw_step st toks src c hr (hA c hc))

end seedbed_python.parser
