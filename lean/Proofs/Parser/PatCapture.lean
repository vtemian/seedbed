import Proofs.Parser.PatWildcard
import Proofs.Parser.PatternAs
import Proofs.Parser.ListCallee
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem match_as_cap_means (l : View) (id : tree.NodeId) (nm range : text.TextRange)
    (hid : id.val = l.nodes.length) :
    Means (l.push ⟨.Pattern (.MatchAs none (some nm)), range⟩) id
      (.matchAs none (some (specSpan nm)) (specSpan range)) :=
  ⟨1, by simp [meaning, View.push, hid, Option.mapM]⟩

def captureBody : RuleFn := fun source state pos val => do
  let (r1, state1) ← pattern.parse_pattern_capture_target source state pos val
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none =>
      let r2 ← no_match tree.NodeId
      ok (r2, state1)
    | some target =>
      let nm ← action.node_range state1 pos target.«end»
      action.finish state1 (tree.NodeKind.Pattern (tree.Pattern.MatchAs none (some nm))) pos
        target.«end»
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r2, state1)

theorem parse_capture_pattern_eq : pattern.parse_capture_pattern = viaDescend captureBody := by
  funext src s pos x
  unfold pattern.parse_capture_pattern viaDescend captureBody
  rfl

section
variable (st : Spec.Stubs)

theorem cap_body : (Spec.grammar st).body .capture_pattern = .choice ([] ++ [passAlt .pattern_capture_target]) :=
  rfl

theorem cap_leftRec : (Spec.grammar st).leftRec .capture_pattern = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem cap_action (src : List Nat) (toks : List Spec.Tok) (p q : Nat) (c : Spec.ExprContext) (nm : Spec.Span) :
    (Spec.grammar st).action src toks .capture_pattern p q (.alt 0 (.seq [.val (.node (.name c nm))])) =
      .node (.matchAs none (some nm) (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.capturePatternAction]

end

theorem capture_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .capture_pattern seeds pos.val)
    (he : EndsEof toks) (hr : Room toks) (hp : pos.val < toks.val.length)
    (hT : RuleSpec st toks src .pattern_capture_target pattern.parse_pattern_capture_target x) :
    AltSpec st toks src seeds pos captureBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (passAlt .pattern_capture_target)) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .capture_pattern pos.val nodes
        (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (passAlt .pattern_capture_target)) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val .pattern_capture_target).bind
        (kont st (specSrc src) (specToks toks) n [] []) := by
    funext n
    show SQ st _ _ n [.ref .pattern_capture_target] [] pos.val = _
    rw [SQ_ref]
  rw [hF]
  unfold captureBody
  step with hT seeds s pos he (SeedsFit.lower hfit (by decide)) hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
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
      exact ⟨g1, g2, trivial, trivial, trivial, pe_err st toks src _ _ _ _ hf _ _ _ _ g6⟩
  | Continue val1 =>
    simp only [unbranch] at hcf1
    subst hcf1
    cases val1 with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lc_none st toks src _ _ _ _ g6⟩
    | some target =>
      simp only []
      obtain ⟨v1, hsa1, hmv1⟩ := g6
      obtain ⟨h31, h32, h33⟩ := g3
      obtain ⟨hend, hv⟩ := pt_inv st _ _ pos.val target.«end».val v1 hsa1
      step with node_range_exact s1 pos target.«end» (by rw [g1.1]; exact hp) hend as ⟨nm, hnm⟩
      step with finish_range toks s1 (.Pattern (.MatchAs none (some nm))) pos target.«end»
        g1 hr (by scalar_tac) h32 as ⟨r4, s4, f1, f2, f3, f4⟩
      rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
      · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hlen⟩
      · obtain ⟨hs0, hs1, hs2⟩ := g4
        have hrng : (s1.tokens.val[pos.val]'(by rw [g1.1]; exact hp)).range = (toks.val[pos.val]).range := by
          simp only [g1.1]
        have hnm' : specSpan nm = Spec.tokSpan (specToks toks) pos.val := by
          rw [tokSpan_spec toks pos.val hp, hnm, hrng]
        refine ⟨f1, g2.trans f2, ⟨by scalar_tac, h32, by rw [viewOf_nodes hn]; simp [hid]⟩,
          ⟨hs0, hs1, hs2⟩, ⟨by rw [f3]; exact MemoCorrect.grow g5 f2.2, by rw [f3]; exact g7⟩,
          .seq [.val (.node v1)],
          eventually_bind (ev_run hsa1) (eventually_const (fun n => by simp [kont, resOf, SQ_nil])),
          .matchAs none (some (Spec.tokSpan (specToks toks) pos.val))
            (Spec.extra (specToks toks) pos.val target.«end».val), ?_, ?_⟩
        · rw [hv]
          exact cap_action st _ _ _ _ _ _
        · rw [extra_range toks pos.val target.«end».val hp hel hs0 hs2, hn, ← hnm']
          exact match_as_cap_means (viewOf s1) id nm _ hid

theorem capture_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hT : RuleSpec st toks src .pattern_capture_target pattern.parse_pattern_capture_target x) :
    RawSpec st toks src .capture_pattern captureBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .capture_pattern _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (capture_alt st toks src seeds pos x _ (by scalar_tac) hfit he hr hp hT))
  rw [chain_run st _ _ .capture_pattern pos.val [] (passAlt .pattern_capture_target) (cap_leftRec st)
    (cap_body st) n]
  rfl

theorem parse_capture_pattern_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hT : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .pattern_capture_target pattern.parse_pattern_capture_target c) :
    RuleSpec st toks src .capture_pattern pattern.parse_capture_pattern b := by
  rw [parse_capture_pattern_eq]
  exact desc_rule_step st toks src .capture_pattern captureBody b
    (fun c hc => capture_raw_step st toks src hr c (hT c hc))

end seedbed_python.parser
