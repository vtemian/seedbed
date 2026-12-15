import Proofs.Parser.MatchLoop
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def matchItems : List (Spec.Peg Spec.Rule) :=
  [.tok .Colon, .tok .Newline, .tok .Indent, .plus (.ref .case_block), .tok .Dedent]

def matchRestM (source : Slice U8) (state1 : Parser) (val pos : Usize) (subject : Hit tree.NodeId) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let b1 ← parser.«at» state1 subject.«end» token.TokenKind.Colon
  if b1
  then
    let i1 ← subject.«end» + 1#usize
    let b2 ← parser.«at» state1 i1 token.TokenKind.Newline
    if b2
    then
      let i2 ← subject.«end» + 2#usize
      let b3 ← parser.«at» state1 i2 token.TokenKind.Indent
      if b3
      then
        let first ← subject.«end» + 3#usize
        let (r2, state2) ←
          pattern.repeat_case_block source state1 val
            { items := (alloc.vec.Vec.new tree.NodeId), «end» := first }
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          if val2.«end» = first
          then do
            let r3 ← no_match tree.NodeId
            ok (r3, state2)
          else do
            let b4 ← parser.«at» state2 val2.«end» token.TokenKind.Dedent
            if b4
            then do
              let s1 := alloc.vec.Vec.deref val2.items
              let (r3, state3) ← action.add_list state2 s1
              let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
              match cf3 with
              | core.ops.control_flow.ControlFlow.Continue val3 => do
                let i3 ← val2.«end» + 1#usize
                action.finish_solid state3 (tree.NodeKind.Stmt (tree.Stmt.Match subject.value val3))
                  pos i3
              | core.ops.control_flow.ControlFlow.Break residual => do
                let r4 ←
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
                ok (r4, state3)
            else do
              let r3 ← no_match tree.NodeId
              ok (r3, state2)
        | core.ops.control_flow.ControlFlow.Break residual => do
          let r3 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
          ok (r3, state2)
      else do
        let r2 ← no_match tree.NodeId
        ok (r2, state1)
    else do
      let r2 ← no_match tree.NodeId
      ok (r2, state1)
  else do
    let r2 ← no_match tree.NodeId
    ok (r2, state1)

theorem match_stmt_means (l : View) (id subj : tree.NodeId) (cl : tree.NodeList) (range : text.TextRange)
    (sv : Spec.Node) (cs : List Spec.Node) (cids : List tree.NodeId) (k : Nat)
    (hid : id.val = l.nodes.length) (hs : meaning l k subj = some sv)
    (hsl : slice l.lists cl.start.val cl.len.val = some cids) (hc : cids.mapM (meaning l k) = some cs) :
    Means (l.push ⟨.Stmt (.Match subj cl), range⟩) id (.matchStmt sv cs (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hsub := View.Sub.push l ⟨.Stmt (.Match subj cl), range⟩
  have hs' : meaning ⟨l.nodes ++ [⟨.Stmt (.Match subj cl), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k subj =
      some sv := meaning_le hsub k subj sv hs
  have hc' : cids.mapM (meaning ⟨l.nodes ++ [⟨.Stmt (.Match subj cl), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k) =
      some cs := listMapM_le (fun a => meaning_le hsub k a) cids cs hc
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hsl, Option.bind_some, hs', hc']
  rfl

theorem match_actions (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q a b c d g : Nat)
    (sv : Spec.Node) (cs : List (Spec.PTree Spec.Value)) :
    (Spec.grammar st).action src toks .match_stmt p q
      (.alt 0 (.seq [.tok a, .val (.node sv), .tok b, .tok c, .tok d, .list cs, .tok g])) =
        .node (.matchStmt sv (Spec.nodesOf cs) (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.matchStmtAction]

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem agree_three (e f : Nat) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hk0 : Spec.kindAt toks e = some .Colon) (hk1 : Spec.kindAt toks (e + 1) = some .Newline)
    (hk2 : Spec.kindAt toks (e + 1 + 1) = some .Indent)
    (h : Agree (fun n => SQ st src toks n rest
      (acc ++ [.tok e] ++ [.tok (e + 1)] ++ [.tok (e + 1 + 1)]) (e + 1 + 1 + 1)) f Q L r) :
    Agree (fun n => SQ st src toks n (.tok .Colon :: .tok .Newline :: .tok .Indent :: rest) acc e) f Q L r :=
  lift_tok st src toks _ _ _ _ _ hk0 (lift_tok st src toks _ _ _ _ _ hk1 (lift_tok st src toks _ _ _ _ _ hk2 h))

theorem agree_three_ev (e : Nat) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    {x : Spec.Res Spec.Value}
    (hk0 : Spec.kindAt toks e = some .Colon) (hk1 : Spec.kindAt toks (e + 1) = some .Newline)
    (hk2 : Spec.kindAt toks (e + 1 + 1) = some .Indent)
    (h : Eventually (fun n => SQ st src toks n rest
      (acc ++ [.tok e] ++ [.tok (e + 1)] ++ [.tok (e + 1 + 1)]) (e + 1 + 1 + 1)) x) :
    Eventually (fun n => SQ st src toks n (.tok .Colon :: .tok .Newline :: .tok .Indent :: rest) acc e) x :=
  ev_tok_yes st src toks _ _ _ _ hk0 (ev_tok_yes st src toks _ _ _ _ hk1 (ev_tok_yes st src toks _ _ _ _ hk2 h))

theorem ev_three_miss1 (e : Nat) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (hk0 : Spec.kindAt toks e = some .Colon) (hk1 : Spec.kindAt toks (e + 1) ≠ some .Newline) :
    Eventually (fun n => SQ st src toks n (.tok .Colon :: .tok .Newline :: .tok .Indent :: rest) acc e) .fail :=
  ev_tok_yes st src toks _ _ _ _ hk0 (ev_tok_no st src toks _ _ _ _ hk1)

theorem ev_three_miss2 (e : Nat) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (hk0 : Spec.kindAt toks e = some .Colon) (hk1 : Spec.kindAt toks (e + 1) = some .Newline)
    (hk2 : Spec.kindAt toks (e + 1 + 1) ≠ some .Indent) :
    Eventually (fun n => SQ st src toks n (.tok .Colon :: .tok .Newline :: .tok .Indent :: rest) acc e) .fail :=
  ev_tok_yes st src toks _ _ _ _ hk0 (ev_tok_yes st src toks _ _ _ _ hk1 (ev_tok_no st src toks _ _ _ _ hk2))

end

end seedbed_python.parser
