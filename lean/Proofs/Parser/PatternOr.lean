import Proofs.Parser.PatternAlt
import Proofs.Parser.ImportDottedAsNames
import Proofs.Parser.BoolOp
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem match_or_means (l : View) (id : tree.NodeId) (nl : tree.NodeList)
    (ids : List tree.NodeId) (vs : List Spec.Node) (range : text.TextRange) (k : Nat)
    (hid : id.val = l.nodes.length) (hs : slice l.lists nl.start.val nl.len.val = some ids)
    (hm : ids.mapM (meaning l k) = some vs) :
    Means (l.push ⟨.Pattern (.MatchOr nl), range⟩) id (.matchOr vs (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hm' : ids.mapM (meaning ⟨l.nodes ++ [⟨.Pattern (.MatchOr nl), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k)
      = some vs :=
    listMapM_le (fun a => meaning_le (View.Sub.push l ⟨.Pattern (.MatchOr nl), range⟩) k a) ids vs hm
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hs, Option.bind_some, hm', Option.map_some]

theorem giter_single_end (stp : Nat → Nat → Option (Spec.Res Spec.Value)) (len e e' : Nat)
    (t0 : Spec.PTree Spec.Value) (h : IterAns stp len [t0] e (.ok (.list [t0]) e')) : e' = e := by
  obtain ⟨n₀, hn⟩ := h
  have h1 := hn n₀ (len - e + 1) (Nat.le_refl _) (Nat.lt_succ_self _)
  rcases iterate_list_end _ _ _ _ _ _ h1 with ⟨-, h2⟩ | h2
  · exact h2
  · exact absurd h2 (by simp)

def orPatternBody : RuleFn := fun source state pos val => do
  let (r1, state1) ← pattern.parse_closed_pattern source state pos val
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none =>
      let r2 ← parser.no_match tree.NodeId
      ok (r2, state1)
    | some first =>
      let start ← parser.first_item first.value first.«end»
      let (r2, state2) ← parser.repeat_separated source state1 val parser.Separated.VbarClosedPattern start
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        if val2.«end» = first.«end»
        then ok (core.result.Result.Ok val1, state2)
        else
          let s := alloc.vec.Vec.deref val2.items
          let (r3, state3) ← action.add_list state2 s
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            action.finish state3 (tree.NodeKind.Pattern (tree.Pattern.MatchOr val3)) pos val2.«end»
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
            ok (r4, state3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
        ok (r3, state2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r2, state1)

theorem parse_or_pattern_eq : pattern.parse_or_pattern = viaDescend orPatternBody := by
  funext src s pos x
  unfold pattern.parse_or_pattern viaDescend orPatternBody
  rfl

def orPatAlt : Spec.Peg Spec.Rule := .seq [.gather (.tok .Vbar) (.ref .closed_pattern)]

theorem or_pattern_body (st : Spec.Stubs) : (Spec.grammar st).body .or_pattern =
    .choice ([] ++ [orPatAlt]) := rfl

theorem or_pattern_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .or_pattern = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem or_pattern_single (st : Spec.Stubs) (toks : List Spec.Tok) (p q : Nat)
    (items : List (Spec.PTree Spec.Value)) (n : Spec.Node) (h : Spec.nodesOf items = [n]) :
    (Spec.grammar st).action src toks .or_pattern p q (.alt 0 (.seq [.list items])) = .node n := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.orPatternAction, h]

theorem or_pattern_multi (st : Spec.Stubs) (toks : List Spec.Tok) (p q : Nat)
    (items : List (Spec.PTree Spec.Value)) (a b : Spec.Node) (rest : List Spec.Node)
    (h : Spec.nodesOf items = a :: b :: rest) :
    (Spec.grammar st).action src toks .or_pattern p q (.alt 0 (.seq [.list items])) =
      .node (.matchOr (a :: b :: rest) (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.orPatternAction, h]

end seedbed_python.parser
