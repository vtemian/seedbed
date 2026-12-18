import SeedbedPython.Funs
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def oneVec (n : tree.NodeId) : alloc.vec.Vec tree.NodeId :=
  alloc.vec.Vec.from [n] (by scalar_tac)

theorem oneVec_eq (n : tree.NodeId) : action.singleton_seq n = ok (oneVec n) := by
  unfold action.singleton_seq alloc.vec.Vec.push
  simp [alloc.vec.Vec.new, show 1 ≤ U32.max by scalar_tac, oneVec]

theorem oneVec_extend (n : tree.NodeId) (items : alloc.vec.Vec tree.NodeId) :
    action.seq_extend items (alloc.vec.Vec.deref (oneVec n)) = alloc.vec.Vec.push items n := by
  unfold action.seq_extend action.seq_extend_loop
  have ha : Slice.index_usize (alloc.vec.Vec.deref (oneVec n)) 0#usize = ok n := by
    unfold Slice.index_usize
    simp [alloc.vec.Vec.deref, oneVec]
  have hb : (0#usize + 1#usize : Result Usize) = ok 1#usize := by
    have h := UScalar.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac)
    cases h0 : (0#usize + 1#usize : Result Usize) with
    | ret v =>
      rw [h0] at h
      have hv := (WP.spec_ok v).mp h
      rw [show v = 1#usize from UScalar.eq_of_val_eq (by scalar_tac)]
    | vis i k => rw [h0] at h; exact ((WP.spec_vis i k).mp h).elim
    | div => rw [h0] at h; exact (WP.spec_div.mp h).elim
  have hc : (alloc.vec.Vec.deref (oneVec n)).len = 1#usize := by
    apply UScalar.eq_of_val_eq
    simp [alloc.vec.Vec.deref, oneVec]
  simp only [ha, bind_ok, hb, hc, show 0#usize < 1#usize by decide, ↓reduceIte]
  have hd : ∀ v, action.seq_extend_loop (alloc.vec.Vec.deref (oneVec n)) v 1#usize = ok v := by
    intro v
    unfold action.seq_extend_loop
    simp [hc]
  simp [hd]

abbrev ListFn := Slice U8 → Parser → Usize → Usize →
  Result (core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError × Parser)

def viaDescendL (g : ListFn) : ListFn := fun src s pos b => do
  let r ← descend s pos b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val => g src s pos val
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit (alloc.vec.Vec tree.NodeId))) (core.convert.FromSame error.ParseError) residual
    ok (r1, s)

def simpleStmtsSingle : ListFn := fun src s pos y => do
  let (r, s1) ← statement.simple_stmts_single src s pos y
  match r with
  | .Ok (some hit) =>
    let nodes ← action.singleton_seq hit.value
    let r1 ← matched nodes hit.«end»
    ok (r1, s1)
  | .Ok none => ok (.Ok none, s1)
  | .Err e => ok (.Err e, s1)

theorem simpleStmtsSingle_eq (src : Slice U8) (s : Parser) (pos y : Usize) :
    simpleStmtsSingle src s pos y = (do
      let (r, s1) ← statement.parse_simple_stmt src s pos y
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        match val with
        | none => ok (.Ok none, s1)
        | some first =>
          let semi ← parser.«at» s1 first.«end» .Semi
          if semi then ok (.Ok none, s1)
          else
            let newline ← parser.«at» s1 first.«end» .Newline
            if newline then
              let nodes ← action.singleton_seq first.value
              let i ← first.«end» + 1#usize
              let r1 ← matched nodes i
              ok (r1, s1)
            else ok (.Ok none, s1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit (alloc.vec.Vec tree.NodeId))) (core.convert.FromSame error.ParseError) residual
        ok (r1, s1)) := by
  unfold simpleStmtsSingle statement.simple_stmts_single
  simp only [Std.bind_assoc]
  congr 1
  funext ⟨r, s1⟩
  rcases r with (_ | first) | e
  · simp [core.result.Result.Insts.CoreOpsTry.branch, no_match]
  · simp [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, matched, oneVec_eq, no_match]
    congr 1
    funext semi
    cases semi
    · simp [Std.bind_assoc]
      congr 1
      funext newline
      cases newline <;> simp [Std.bind_assoc]
    · simp
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

def simpleStmtsBody : ListFn := fun source state pos val => do
  let (r1, state1) ← simpleStmtsSingle source state pos val
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none => statement.simple_stmts_gathered source state1 pos val
    | some hit =>
      let r2 ← parser.matched hit.value hit.«end»
      ok (r2, state1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit (alloc.vec.Vec tree.NodeId))) (core.convert.FromSame error.ParseError) residual
    ok (r2, state1)

def statementBody : ListFn := fun source state pos val => do
  let (r1, state1) ← statement.parse_compound_stmt source state pos val
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none => statement.parse_simple_stmts source state1 pos val
    | some hit =>
      let v ← action.singleton_seq hit.value
      let r2 ← parser.matched v hit.«end»
      ok (r2, state1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit (alloc.vec.Vec tree.NodeId)))
        (core.convert.FromSame error.ParseError) residual
    ok (r2, state1)

theorem parse_statement_eq : statement.parse_statement = viaDescendL statementBody := by
  funext src s pos x
  unfold statement.parse_statement statement.statement_batch viaDescendL statementBody
  simp only [Std.bind_assoc]
  congr 1
  funext r
  cases r with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, statement.statement_list,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok b =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Std.bind_assoc]
    congr 1
    funext ⟨result, state⟩
    rcases result with (_ | h) | e
    · simp [statement.parse_simple_stmts]
    · simp [core.result.Result.Insts.CoreOpsTry.branch, statement.statement_list, matched, oneVec_eq]
    · simp [core.result.Result.Insts.CoreOpsTry.branch, statement.statement_list,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem parse_simple_stmts_eq : statement.parse_simple_stmts = viaDescendL simpleStmtsBody := by
  funext src s pos x
  unfold statement.parse_simple_stmts statement.simple_batch viaDescendL simpleStmtsBody simpleStmtsSingle
  simp only [Std.bind_assoc]
  congr 1
  funext r
  cases r with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, statement.statement_list,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok b =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Std.bind_assoc]
    congr 1
    funext ⟨result, state⟩
    rcases result with (_ | h) | e
    · simp [Std.bind_assoc]
      have hid : ∀ {α : Type} (r : Result α), (do let x ← r; ok x) = r := by
        intro α r
        simp
      conv => rhs; rw [← hid (statement.simple_stmts_gathered src state pos b)]
      congr 1
      funext ⟨r1, s1⟩
      rcases r1 with (_ | h1) | e1
      · simp [statement.statement_list, core.result.Result.Insts.CoreOpsTry.branch, no_match]
      · simp [statement.statement_list, core.result.Result.Insts.CoreOpsTry.branch, matched]
      · simp [statement.statement_list, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · simp [core.result.Result.Insts.CoreOpsTry.branch, statement.statement_list, matched, oneVec_eq]
    · simp [core.result.Result.Insts.CoreOpsTry.branch, statement.statement_list,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem repeat_statement_eq (source : Slice U8) (state : Parser) (budget : Usize)
    (sequence : Sequence) :
    statement.repeat_statement_loop source state budget sequence = (do
      let stop ← statement.ends_statements state sequence.«end» budget
      if stop then ok (core.result.Result.Ok sequence, state)
      else
        let (r, state1) ← statement.parse_statement source state sequence.«end» budget
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          match val with
          | none => ok (core.result.Result.Ok sequence, state1)
          | some hit =>
            if hit.«end» > sequence.«end» then
              let v ← action.seq_extend sequence.items (alloc.vec.Vec.deref hit.value)
              statement.repeat_statement_loop source state1 budget { items := v, «end» := hit.«end» }
            else ok (core.result.Result.Ok sequence, state1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Sequence (core.convert.FromSame error.ParseError) residual
          ok (r1, state1)) := by
  conv => lhs; unfold statement.repeat_statement_loop
  congr 1
  funext stop
  cases stop
  case true => rfl
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold statement.parse_statement
  simp only [Std.bind_assoc]
  congr 1
  funext ⟨r, s1⟩
  rcases r with (_ | ⟨v, e⟩) | err
  · simp [core.result.Result.Insts.CoreOpsTry.branch, statement.statement_list, no_match]
  · cases v <;> simp [statement.statement_list, core.result.Result.Insts.CoreOpsTry.branch,
      oneVec_eq, oneVec_extend, matched]
  · simp [core.result.Result.Insts.CoreOpsTry.branch, statement.statement_list,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

end seedbed_python.parser
