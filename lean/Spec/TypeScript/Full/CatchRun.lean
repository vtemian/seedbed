import Spec.TypeScript.Full.CatchPartsRun

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos start : Nat}
  {extra : Rule → Bool}

private theorem catchBound_part :
    eval src call ctx pos (catchPart ⟨"binding", by decide⟩ catchBinding) =
      markReply .catch_clause "binding" pos (bindReply (importWord src ctx pos .kwCatch)
        fun kw p => catchBound src ctx call kw.span.start p) := by
  rw [catchPart, eval_tag, ite_eq_left (by rfl)]
  simp only [eval_importMap, eval_seq, eval_importWord (by decide : TokenKind.kwCatch ≠ .eof),
    eval_catchBinding, eval_statementBlock, bindReply_assoc, bindReply_pure]
  rfl

private theorem catchBare_part :
    eval src call ctx pos (catchPart ⟨"bare", by decide⟩ (.map (fun _ => none) .here)) =
      markReply .catch_clause "bare" pos (bindReply (importWord src ctx pos .kwCatch)
        fun kw p => catchBody src ctx call kw.span.start none p) := by
  rw [catchPart, eval_tag, ite_eq_left (by rfl)]
  simp only [eval_importMap, eval_seq, eval_importWord (by decide : TokenKind.kwCatch ≠ .eof),
    eval_map, eval_here, eval_statementBlock, bindReply_assoc, bindReply_pure]
  rfl

theorem run_incremental_catch_clause (d : Nat) (on : extra .catch_clause = true) :
    run (incremental extra) src (d + 1) .catch_clause ctx pos =
      markReply .catch_clause (catchLabel src ctx pos) pos
        (bindReply (importWord src ctx pos .kwCatch) fun kw p =>
          catchAfter src ctx (run (incremental extra) src d) kw.span.start p) := by
  rw [run, incremental_step (body := catchClause) on rfl]
  change eval src (run (incremental extra) src d) ctx pos catchClause = _
  rw [catchClause, eval_choice, catchBound_part, catchBare_part, catchLabel]
  cases importWord src ctx pos .kwCatch with
  | fail why => cases why <;> rfl
  | hit kw p tr =>
    simp only [catchBound, catchAfter, import_bind_hit]
    cases hp : importToken src ctx p .leftParen with
    | fail why => cases why <;> simp only [optReply, bindReply_pure] <;> rfl
    | hit left q first =>
      simp only [optReply, import_bind_hit]
      cases h : catchNeed src ctx (run (incremental extra) src d) kw.span.start q with
      | hit => rfl
      | fail why => cases why <;> first | rfl | exact False.elim (catchNeedCommitted h)

end Spec.TypeScript.Full
