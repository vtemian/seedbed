import Proofs.Parser.SubjectExprStep
import Proofs.Parser.PatternsSolid
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def patternsTail (state1 : Parser) (body : alloc.vec.Vec tree.NodeId) (pos after : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let s := alloc.vec.Vec.deref body
  let (r1, state2) ← action.add_list state1 s
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    action.finish state2 (tree.NodeKind.Pattern (tree.Pattern.MatchSequence val1)) pos after
  | core.ops.control_flow.ControlFlow.Break residual => do
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r2, state2)

def patternsSeqBody : RuleFn := fun source state pos val => do
  let (r, state1) ← pattern.parse_open_sequence_pattern source state pos val
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val' =>
    match val' with
    | none => do
      let r1 ← no_match tree.NodeId
      ok (r1, state1)
    | some hit => patternsTail state1 hit.value pos hit.«end»
  | core.ops.control_flow.ControlFlow.Break residual => do
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r1, state1)

def patternsBody : RuleFn := orElse patternsSeqBody pattern.parse_pattern

theorem patterns_sequence_eq : pattern.patterns_sequence = patternsSeqBody := by
  funext src s pos x
  unfold pattern.patterns_sequence patternsSeqBody patternsTail
  rfl

theorem parse_patterns_eq : pattern.parse_patterns = viaDescend patternsBody := by
  funext src s pos x
  unfold pattern.parse_patterns viaDescend patternsBody orElse
  rw [patterns_sequence_eq]
  rfl

theorem match_sequence_means (l : View) (id : tree.NodeId) (nl : tree.NodeList) (range : text.TextRange)
    (ids : List tree.NodeId) (vs : List Spec.Node) (k : Nat) (hid : id.val = l.nodes.length)
    (hs : slice l.lists nl.start.val nl.len.val = some ids) (hm : ids.mapM (meaning l k) = some vs) :
    Means (l.push ⟨.Pattern (.MatchSequence nl), range⟩) id (.matchSequence vs (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hm' : ids.mapM (meaning ⟨l.nodes ++ [⟨.Pattern (.MatchSequence nl), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k) = some vs :=
    listMapM_le (fun a => meaning_le (View.Sub.push l ⟨.Pattern (.MatchSequence nl), range⟩) k a) ids vs hm
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hs, Option.bind_some, hm']
  rfl

theorem patterns_tail_spec (toks : alloc.vec.Vec token.Token) (hr : Room toks) (s1 : Parser)
    (body : alloc.vec.Vec tree.NodeId) (pos e : Usize) (hg : Good toks s1)
    (hpl : pos.val < toks.val.length) (hlt : pos.val < e.val) (hel : e.val - 1 < toks.val.length)
    (vs : List Spec.Node) (hmv : MeansAll (viewOf s1) body.val vs) :
    patternsTail s1 body pos e ⦃ r s' => Good toks s' ∧ Grow s1 s' ∧ s'.memo = s1.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id, r = .Ok (some ⟨id, e⟩) ∧
        id.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') id (.matchSequence vs (specSpan ⟨(toks.val[pos.val]'hpl).range.start,
          (toks.val[e.val - 1]'hel).range.«end»⟩))) ⦄ := by
  unfold patternsTail
  step with add_list_content toks s1 (alloc.vec.Vec.deref body) hg hr as ⟨r2, s2, g1, g2, g3, g4, g5⟩
  step as ⟨cf2, hcf2⟩
  cases cf2 with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e' =>
      simp only [unbranch] at hcf2
      subst hcf2
      step*
      obtain ⟨he, hbig⟩ := g4 e' rfl
      subst he
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      exact ⟨g1, g2, g3, Or.inl ⟨by simp [resErr], hbig⟩⟩
  | Continue val2 =>
    simp only [unbranch] at hcf2
    subst hcf2
    simp only []
    obtain ⟨e2, st2, ln2⟩ := g5 val2 rfl
    have hele : e.val ≤ toks.val.length := by scalar_tac
    step with finish_range toks s2 (.Pattern (.MatchSequence val2)) pos e g1 hr hlt hele
      as ⟨r4, s4, f1, f2, f3, f4⟩
    have hgrow : (viewOf s1).Sub (viewOf s2) := by
      rw [e2]
      exact ⟨List.prefix_refl _, by simp, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩
    rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hh1, hh2, hv⟩
    · exact ⟨f1, g2.trans f2, by rw [f3, g3], Or.inl ⟨rfl, hlen⟩⟩
    · refine ⟨f1, g2.trans f2, by rw [f3, g3], Or.inr ⟨id, rfl, ?_, ?_⟩⟩
      · rw [viewOf_nodes hv]
        simp [hid]
      · rw [hv]
        obtain ⟨K, hK⟩ := hmv.grow hgrow
        refine match_sequence_means (viewOf s2) id val2 _ body.val vs K (by simpa [viewOf, treeView] using hid)
          ?_ (hK K (Nat.le_refl _))
        rw [e2]
        simp only [st2, ln2, vec_deref_length]
        have := slice_append (viewOf s1).lists body.val
        simpa [e2, st2, ln2, alloc.vec.Vec.deref] using this

end seedbed_python.parser
