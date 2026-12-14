import Proofs.Parser.FstringOpt
import Proofs.Parser.ListCallee
import Proofs.Parser.SoftKw
import Proofs.Parser.Assign
import Proofs.Parser.SimpleStmtGuards
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem type_alias_means (l : View) (nameId id value : tree.NodeId) (nrange range : text.TextRange)
    (nl : tree.NodeList) (ps : List tree.NodeId) (pvs : List Spec.Node) (vv : Spec.Node)
    (hid : id.val = l.nodes.length)
    (hname : l.nodes[nameId.val]? = some ⟨.Expr (.Name nrange .Store), nrange⟩)
    (hs : slice l.lists nl.start.val nl.len.val = some ps)
    (hps : MeansAll l ps pvs) (hv : Means l value vv) :
    Means (l.push ⟨.Stmt (.TypeAlias nameId nl value), range⟩) id
      (.typeAlias (.name .Store (specSpan nrange)) pvs vv (specSpan range)) := by
  obtain ⟨k1, hk1⟩ := hv
  obtain ⟨K2, hK2⟩ := hps
  have hsub := View.Sub.push l ⟨.Stmt (.TypeAlias nameId nl value), range⟩
  have e1 := meaning_le_gen hsub k1 (max k1 K2 + 1) (by scalar_tac) _ _ hk1
  have e2 : ps.mapM (meaning (l.push ⟨.Stmt (.TypeAlias nameId nl value), range⟩) (max k1 K2 + 1)) = some pvs :=
    listMapM_le (fun a => meaning_le_gen hsub (max k1 K2) (max k1 K2 + 1) (by scalar_tac) a) ps pvs
      (hK2 (max k1 K2) (by scalar_tac))
  have hlt : nameId.val < l.nodes.length := (List.getElem?_eq_some_iff.mp hname).1
  have e3 : (l.push ⟨.Stmt (.TypeAlias nameId nl value), range⟩).nodes[nameId.val]? =
      some ⟨.Expr (.Name nrange .Store), nrange⟩ := by
    simp only [View.push]
    rw [List.getElem?_append_left hlt]
    exact hname
  have e4 : meaning (l.push ⟨.Stmt (.TypeAlias nameId nl value), range⟩) (max k1 K2 + 1) nameId =
      some (.name .Store (specSpan nrange)) := by
    unfold meaning
    simp only [e3]
  refine ⟨max k1 K2 + 2, ?_⟩
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hs, Option.bind_some]
  simp only [View.push] at e1 e2 e4
  simp only [e1, e2, e4]
  rfl

def typeAliasAlt : Spec.Peg Spec.Rule :=
  .seq [.soft (Spec.Body.word "type"), .tok .Name, .opt (.ref .type_params), .tok .Equal, .ref .expression]

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem SQ_soft (n : Nat) (w : List Nat) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    SQ st src toks n (.soft w :: rest) acc p =
      if Spec.softAt src toks p w = true then SQ st src toks n rest (acc ++ [.tok p]) (p + 1)
      else some .fail := by
  simp only [SQ, Spec.execSeq, Spec.exec]
  split <;> simp [Spec.Peg.isCut]

theorem lift_soft (w : List Nat) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) (f : Nat)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hk : Spec.softAt src toks p w = true)
    (h : Agree (fun n => SQ st src toks n rest (acc ++ [.tok p]) (p + 1)) f Q L r) :
    Agree (fun n => SQ st src toks n (.soft w :: rest) acc p) f Q L r := by
  simp only [SQ_soft, hk, ↓reduceIte]
  exact h

end

theorem olc_err (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (N : Spec.Rule)
    (q f f' : Nat) (hf : f ≤ f') (nodes : View) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (e : error.ParseError)
    (a : AgreesL st (specSrc src) (specToks toks) N q f' nodes (.Err e)) :
    Agree (fun n => SQ st (specSrc src) (specToks toks) n (.opt (.ref N) :: rest) acc q) f Q nodes.Big
      (.Err e) := by
  cases e with
  | InvalidSyntax o => exact optref_error_ev st _ _ N rest acc q (ev_run a)
  | TooDeep o =>
    exact optref_none st _ _ N rest acc q f (run_none_of_parseRule (parseRule_none_le st _ _ hf a))
  | TooLarge => exact a

theorem type_alias_actions (st : Spec.Stubs) (toks : List Spec.Tok) (p q a b e : Nat) (ev : Spec.Node) :
    (Spec.grammar st).action src toks .type_alias p q
      (.alt 0 (.seq [.tok a, .tok b, .opt none, .tok e, .val (.node ev)])) =
        .node (.typeAlias (.name .Store (Spec.tokSpan toks b)) [] ev (Spec.extra toks p q)) ∧
    ∀ ps, (Spec.grammar st).action src toks .type_alias p q
      (.alt 0 (.seq [.tok a, .tok b, .opt (some (.val (.nodes ps))), .tok e, .val (.node ev)])) =
        .node (.typeAlias (.name .Store (Spec.tokSpan toks b)) ps ev (Spec.extra toks p q)) := by
  refine ⟨?_, fun ps => ?_⟩
  all_goals simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.typeAliasAction]

theorem type_alias_body (st : Spec.Stubs) : (Spec.grammar st).body .type_alias =
    .choice ([] ++ [typeAliasAlt]) := rfl

theorem type_alias_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .type_alias = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

def taTail (state2 : Parser) (params : alloc.vec.Vec tree.NodeId) (i pos : Usize) (value : Hit tree.NodeId) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let (r3, state3) ← action.store_name state2 i
  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
  match cf3 with
  | core.ops.control_flow.ControlFlow.Continue val3 =>
    let s1 := alloc.vec.Vec.deref params
    let (r4, state4) ← action.add_list state3 s1
    let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
    match cf4 with
    | core.ops.control_flow.ControlFlow.Continue val4 =>
      action.finish state4 (tree.NodeKind.Stmt (tree.Stmt.TypeAlias val3 val4 value.value)) pos value.«end»
    | core.ops.control_flow.ControlFlow.Break residual => do
      let r5 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r5, state4)
  | core.ops.control_flow.ControlFlow.Break residual => do
    let r4 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r4, state3)

def taRest (source : Slice U8) (state1 : Parser) (params : alloc.vec.Vec tree.NodeId)
    (after i pos val : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let b2 ← parser.«at» state1 after token.TokenKind.Equal
  if b2
  then
    let i2 ← after + 1#usize
    let (r2, state2) ← expression.parse_expression source state1 i2 val
    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf2 with
    | core.ops.control_flow.ControlFlow.Continue val2 =>
      match val2 with
      | none => do
        let r3 ← no_match tree.NodeId
        ok (r3, state2)
      | some value => taTail state2 params i pos value
    | core.ops.control_flow.ControlFlow.Break residual => do
      let r3 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r3, state2)
  else do
    let r2 ← no_match tree.NodeId
    ok (r2, state1)

def taBody : RuleFn := fun source state pos val => do
  let s ← lift (Array.to_slice (Array.make 4#usize [ 116#u8, 121#u8, 112#u8, 101#u8 ]))
  let b ← at_soft_keyword source state pos s
  if b
  then
    let i ← pos + 1#usize
    let b1 ← parser.«at» state i token.TokenKind.Name
    if b1
    then
      let i1 ← pos + 2#usize
      let (r1, state1) ← type_param.parse_type_params source state i1 val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 => do
        let (params, after) ←
          match val1 with
          | none => ok (alloc.vec.Vec.new tree.NodeId, i1)
          | some hit => ok (hit.value, hit.«end»)
        taRest source state1 params after i pos val
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
        ok (r2, state1)
    else do
      let r1 ← no_match tree.NodeId
      ok (r1, state)
  else do
    let r1 ← no_match tree.NodeId
    ok (r1, state)

theorem parse_type_alias_eq : statement.parse_type_alias = viaDescend taBody := by
  funext src s pos x
  unfold statement.parse_type_alias viaDescend taBody taRest taTail
  rfl

end seedbed_python.parser
