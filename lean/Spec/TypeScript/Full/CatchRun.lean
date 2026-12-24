import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.CatchPartsRun

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos start : Nat}
  {extra : Rule → Bool}

private theorem catchBound_part :
    Doc.eval src.entry src.bytes call ctx pos (catchPart ⟨"binding", by decide⟩ catchBinding) =
      markReply .catch_clause "binding" pos (bindReply (importWord src ctx pos .kwCatch)
        fun kw p => catchBound src ctx call kw.span.start p) := by
  rw [catchPart, Doc.eval_tag, ite_eq_left (by rfl)]
  simp only [Doc.eval_importMap, Doc.eval_seq, eval_importWord (src := src) (by decide : TokenKind.kwCatch ≠ .eof),
    eval_catchBinding (src := src), eval_statementBlock (src := src), bindReply_assoc, bindReply_pure]
  rfl

private theorem catchBare_part :
    Doc.eval src.entry src.bytes call ctx pos (catchPart ⟨"bare", by decide⟩ (.map (fun _ => none) .here)) =
      markReply .catch_clause "bare" pos (bindReply (importWord src ctx pos .kwCatch)
        fun kw p => catchBody src ctx call kw.span.start none p) := by
  rw [catchPart, Doc.eval_tag, ite_eq_left (by rfl)]
  simp only [Doc.eval_importMap, Doc.eval_seq, eval_importWord (src := src) (by decide : TokenKind.kwCatch ≠ .eof),
    Doc.eval_map, Doc.eval_here, eval_statementBlock (src := src), bindReply_assoc, bindReply_pure]
  rfl

theorem run_incremental_catch_clause (d : Nat) (on : extra .catch_clause = true) :
    Read.run (incremental extra) src (d + 1) .catch_clause ctx pos =
      markReply .catch_clause (catchLabel src ctx pos) pos
        (bindReply (importWord src ctx pos .kwCatch) fun kw p =>
          catchAfter src ctx (Read.run (incremental extra) src d) kw.span.start p) := by
  rw [Read.incremental_step (body := catchClause) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos catchClause = _
  rw [catchClause, Doc.eval_choice, catchBound_part, catchBare_part, catchLabel]
  cases importWord src ctx pos .kwCatch with
  | fail why => cases why <;> rfl
  | hit kw p tr =>
    simp only [catchBound, catchAfter, import_bind_hit]
    cases hp : importToken src ctx p .leftParen with
    | fail why => cases why <;> simp only [optReply, bindReply_pure] <;> rfl
    | hit left q first =>
      simp only [optReply, import_bind_hit]
      cases h : catchNeed src ctx (Read.run (incremental extra) src d) kw.span.start q with
      | hit => rfl
      | fail why => cases why <;> first | rfl | exact False.elim (catchNeedCommitted h)

end Spec.TypeScript.Full
