import Proofs.Parser.PatCapture
import Proofs.Parser.LiteralPatternMv
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def valueBody : RuleFn := fun source state pos val => do
  let (r1, state1) ← pattern.parse_attr source state pos val
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none =>
      let r2 ← no_match tree.NodeId
      ok (r2, state1)
    | some attr =>
      let b ← pattern.followed_by_pattern_stop state1 attr.«end»
      if b then
        let r2 ← no_match tree.NodeId
        ok (r2, state1)
      else
        action.finish state1 (tree.NodeKind.Pattern (tree.Pattern.MatchValue attr.value)) pos
          attr.«end»
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r2, state1)

theorem parse_value_pattern_eq : pattern.parse_value_pattern = viaDescend valueBody := by
  funext src s pos x
  unfold pattern.parse_value_pattern viaDescend valueBody
  rfl

section
variable (st : Spec.Stubs)

theorem value_body : (Spec.grammar st).body .value_pattern = .choice ([] ++ [valueAlt]) := rfl

theorem value_leftRec : (Spec.grammar st).leftRec .value_pattern = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem value_action (src : List Nat) (toks : List Spec.Tok) (p q : Nat) (a : Spec.Node) :
    (Spec.grammar st).action src toks .value_pattern p q (.alt 0 (.seq [.val (.node a), .empty])) =
      .node (.matchValue a (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.valuePatternAction]

variable (src : List Nat) (toks : List Spec.Tok)

theorem sq_stop (n : Nat) (acc : List (Spec.PTree Spec.Value)) (q : Nat) :
    SQ st src toks n [stopPeg] acc q =
      if StopAt toks q then some .fail else some (.ok (.seq (acc ++ [.empty])) q) := by
  simp only [SQ, Spec.execSeq, exec_stop]
  by_cases h : StopAt toks q
  · simp [h]
  · simp [h]

end

theorem value_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .value_pattern seeds pos.val)
    (he : EndsEof toks) (hr : Room toks) (hp : pos.val < toks.val.length)
    (hA : RuleSpec st toks src .attr pattern.parse_attr x) :
    AltSpec st toks src seeds pos valueBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n valueAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .value_pattern pos.val nodes
        (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n valueAlt) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val .attr).bind
        (kont st (specSrc src) (specToks toks) n [stopPeg] []) := by
    funext n
    show SQ st _ _ n [.ref .attr, stopPeg] [] pos.val = _
    rw [SQ_ref]
  rw [hF]
  unfold valueBody
  step with hA seeds s pos he (SeedsFit.lower hfit (by decide)) hg hp hml hm hms as ⟨r1, s1, h1⟩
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
    | some attr =>
      simp only []
      obtain ⟨v1, hsa1, hmv1⟩ := g6
      obtain ⟨h31, h32, h33⟩ := g3
      have hlt : pos.val < attr.«end».val :=
        specAns_adv st _ _ .attr _ attr.«end».val _ (by decide)
          (by rw [specToks_length]; exact Nat.le_of_lt hp) hsa1
      step with stop_spec toks s1 attr.«end» g1 as ⟨b, hb⟩
      split
      · rename_i hbt
        have hstop := hb.mp hbt
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩,
          eventually_bind (ev_run hsa1) (eventually_const (fun n => by
            simp [kont, resOf, sq_stop, hstop]))⟩
      · rename_i hbt
        have hstop : ¬ StopAt (specToks toks) attr.«end».val := fun h => hbt (hb.mpr h)
        step with finish_range toks s1 (.Pattern (.MatchValue attr.value)) pos attr.«end»
          g1 hr hlt h32 as ⟨r4, s4, f1, f2, f3, f4⟩
        rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
        · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hlen⟩
        · obtain ⟨hs0, hs1, hs2⟩ := g4
          refine ⟨f1, g2.trans f2, ⟨by scalar_tac, h32, by rw [viewOf_nodes hn]; simp [hid]⟩,
            ⟨hs0, hs1, hs2⟩, ⟨by rw [f3]; exact MemoCorrect.grow g5 f2.2, by rw [f3]; exact g7⟩,
            .seq [.val (.node v1), .empty],
            eventually_bind (ev_run hsa1) (eventually_const (fun n => by
              simp [kont, resOf, sq_stop, hstop])),
            .matchValue v1 (Spec.extra (specToks toks) pos.val attr.«end».val), ?_, ?_⟩
          · exact value_action st _ _ _ _ _
          · rw [extra_range toks pos.val attr.«end».val hp hel hs0 hs2, hn]
            exact match_value_means (viewOf s1) id attr.value _ v1 hid hmv1

theorem value_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize) (hA : RuleSpec st toks src .attr pattern.parse_attr x) :
    RawSpec st toks src .value_pattern valueBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .value_pattern _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (value_alt st toks src seeds pos x _ (by scalar_tac) hfit he hr hp hA))
  rw [chain_run st _ _ .value_pattern pos.val [] valueAlt (value_leftRec st) (value_body st) n]
  rfl

theorem parse_value_pattern_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hA : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .attr pattern.parse_attr c) :
    RuleSpec st toks src .value_pattern pattern.parse_value_pattern b := by
  rw [parse_value_pattern_eq]
  exact desc_rule_step st toks src .value_pattern valueBody b
    (fun c hc => value_raw_step st toks src hr c (hA c hc))

end seedbed_python.parser
