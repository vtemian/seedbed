import Spec.TypeScript.Full.StatementOperandRun

namespace Spec.TypeScript.Full

open Initial

def valueJumpRoute (src : Source) (ctx : Context) (start pos d : Nat)
    (throwing : Bool) (next : Token) (call : Call Value) : Reply Node :=
  if throwing then
    if next.precedingLineBreak then
      statementFinish src ctx pos d (throwNode ctx start (implicitThrowNode ctx pos))
    else statementValue src ctx d (jumpOperandNode ctx start true) (statementRead src ctx pos call)
  else if (termination .statement 0 next).isSome then
    statementFinish src ctx pos d (returnNode ctx start none)
  else statementValue src ctx d (jumpOperandNode ctx start false) (statementRead src ctx pos call)

def valueJumpReply (src : Source) (ctx : Context) (pos d : Nat)
    (throwing : Bool) (call : Call Value) : Reply Node :=
  bindReply (importWord src ctx pos (if throwing then .kwThrow else .kwReturn)) fun kw p =>
    match scan src p .normal ctx.mode with
    | .error e => .fail (.lexical e)
    | .ok next =>
      valueJumpRoute src ctx kw.span.start p d throwing next call

def markedJumpReply (src : Source) (ctx : Context) (pos d : Nat)
    (throwing : Bool) (call : Call Value) : Reply Node :=
  let label := if throwing then
      match importWord src ctx pos .kwThrow with
      | .fail _ => "expression"
      | .hit _ p _ =>
        match scan src p .normal ctx.mode with
        | .error _ => "expression"
        | .ok next => if next.precedingLineBreak then "line_break" else "expression"
    else "return"
  markReply (if throwing then .throw_statement else .return_statement) label pos
    (valueJumpReply src ctx pos d throwing call)

variable {src : Source} {ctx : Context} {pos d : Nat} {call : Call Value} {extra : Rule → Bool}

private theorem returnRead :
    eval (owner := .return_statement) src call ctx pos (jumpValue statementOperand) =
      match scan src pos .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok next =>
        if (termination .statement 0 next).isSome then .hit none pos {}
        else bindReply (statementRead src ctx pos call) fun v p => .hit (some v) p {} := by
  rw [jumpValue, eval_opt, eval_map, eval_seq, eval, eval]
  cases hs : scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    cases he : termination .statement 0 t with
    | some => simp [he, bindReply, optReply]
    | none =>
      simp only [he, Option.isNone, Option.isSome, Bool.false_eq_true, ↓reduceIte,
        bindReply_pure, eval_statementOperand]
      cases ha : statementRead src ctx pos call with
      | hit => simp [bindReply, optReply, Derivation.append]
      | fail why =>
        cases why <;> first | rfl | exact False.elim (statementRead_committed ha)

theorem run_incremental_return_statement (d : Nat) (on : extra .return_statement = true) :
    run (incremental extra) src (d + 1) .return_statement ctx pos =
      markedJumpReply src ctx pos d false (run (incremental extra) src d) := by
  rw [run, incremental_step (body := returnStatement) on rfl]
  change eval src (run (incremental extra) src d) ctx pos returnStatement = _
  unfold returnStatement jump
  rw [eval_tag, ite_eq_left (by rfl)]
  simp only [eval_importMap, eval_seq, eval_importWord (by decide : TokenKind.kwReturn ≠ .eof),
    returnRead, eval_incremental_checkedStop, bindReply_assoc, bindReply_pure,
    markedJumpReply, valueJumpReply, Bool.false_eq_true, ↓reduceIte]
  cases importWord src ctx pos .kwReturn with
  | fail => rfl
  | hit kw p tr =>
    simp only [import_bind_hit kw p tr]
    cases scan src p .normal ctx.mode with
    | error => rfl
    | ok next =>
      cases he : (termination .statement 0 next).isSome <;>
        simp only [valueJumpRoute, he, Bool.false_eq_true, ↓reduceIte, bindReply_assoc,
          bindReply_pure] <;> rfl

private theorem eval_throwPart (d : Nat) (a : Alternative .throw_statement) (line : Bool)
    (active : enabled _ a ctx = true) :
    eval src (run (incremental extra) src d) ctx pos (throwPart a line) =
      markReply .throw_statement a.val pos
        (bindReply (importWord src ctx pos .kwThrow) fun kw p =>
          match scan src p .normal ctx.mode with
          | .error e => .fail (.lexical e)
          | .ok next =>
            if next.precedingLineBreak == line then
              valueJumpRoute src ctx kw.span.start p d true next (run (incremental extra) src d)
            else .fail .miss) := by
  rw [throwPart, eval_tag, ite_eq_left active]
  simp only [eval_importMap, eval_map, eval_seq, eval_importWord (by decide : TokenKind.kwThrow ≠ .eof),
    eval_incremental_checkedStop, bindReply_assoc, bindReply_pure]
  cases importWord src ctx pos .kwThrow with
  | fail => rfl
  | hit kw p tr =>
    simp only [import_bind_hit kw p tr]
    rw [eval, eval]
    cases scan src p .normal ctx.mode with
    | error => rfl
    | ok next =>
      cases line <;> cases hb : next.precedingLineBreak <;>
        simp only [valueJumpRoute, hb, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte, eval_statementOperand, eval_importMap, eval_here, bindReply_pure] <;> rfl

private theorem choice_end (a : Reply Node) : choiceReply a (.fail .miss) = a := by
  cases a with
  | hit => rfl
  | fail why => cases why <;> rfl

theorem run_incremental_throw_statement (d : Nat) (on : extra .throw_statement = true) :
    run (incremental extra) src (d + 1) .throw_statement ctx pos =
      markedJumpReply src ctx pos d true (run (incremental extra) src d) := by
  rw [run, incremental_step (body := throwStatement) on rfl]
  change eval src (run (incremental extra) src d) ctx pos throwStatement = _
  rw [throwStatement, eval_choice,
    eval_throwPart _ _ _ (by rfl), eval_throwPart _ _ _ (by rfl)]
  simp only [markedJumpReply, valueJumpReply, ↓reduceIte]
  cases importWord src ctx pos .kwThrow with
  | fail why => cases why <;> rfl
  | hit kw p tr =>
    simp only [import_bind_hit kw p tr]
    cases scan src p .normal ctx.mode with
    | error => rfl
    | ok next =>
      cases hb : next.precedingLineBreak <;> simp only [hb, ↓reduceIte]
      · exact choice_end _
      · rfl

end Spec.TypeScript.Full
