import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ForDispatch

namespace Spec.TypeScript.Full

open Initial

def forBuild (ctx : Context) (h : ForHead) (tail : ForTail) (body : Node) (pos : Nat) :
    Reply Node :=
  if forKind h.awaited.isSome h.boundary.kind == some tail.kind then
    .hit (h.build ctx tail body) pos {}
  else .fail .miss

def forClose (src : Read.Input) (ctx : Context) (call : Call Value) (h : ForHead)
    (tail : ForTail) (pos : Nat) : Reply Node :=
  bindReply (typeCloseRequired src ctx pos .rightParen) fun _ p =>
    bindReply (branchBody src ctx p call) (forBuild ctx h tail)

def forBranch (src : Read.Input) (ctx : Context) (call : Call Value) (h : ForHead)
    (pos : Nat) (label : String) (arg : Reply ForTail) : Reply Node :=
  markReply .for_statement label pos (bindReply arg (forClose src ctx call h))

def forNext (src : Read.Input) (ctx : Context) (call : Call Value) (h : ForHead)
    (pos : Nat) : Reply Node :=
  if h.boundary.kind = .semicolon then
    forBranch src ctx call h pos "classic" (forClassic src ctx pos call)
  else if h.boundary.kind = .kwIn then
    forBranch src ctx call h pos "in" (forKeys src ctx pos call)
  else forBranch src ctx call h pos "of" (forValues src ctx pos call)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

private theorem forGuard (a : Body .for_statement (ForHead × ForTail × Node)) :
    Doc.eval src.entry src.bytes call ctx pos (.mapWithContext (fun c (h, tail, body) => h.build c tail body)
      (.guard (fun _ (h, tail, _) => forKind h.awaited.isSome h.boundary.kind == some tail.kind) a)) =
      bindReply (Doc.eval src.entry src.bytes call ctx pos a) (fun v q => forBuild ctx v.1 v.2.1 v.2.2 q) := by
  rw [Doc.eval_mapWithContext, Doc.eval]
  cases Doc.eval src.entry src.bytes call ctx pos a with
  | fail => rfl
  | hit v q tr =>
    rcases v with ⟨h, tail, body⟩
    cases hv : forKind h.awaited.isSome h.boundary.kind == some tail.kind <;>
      simp [hv, forBuild, bindReply, Derivation.append]

private theorem marked_build (label : String) (h : ForHead) (arg : Reply (ForTail × Node)) :
    bindReply (markReply .for_statement label pos arg)
      (fun v q => forBuild ctx h v.1 v.2 q) =
      markReply .for_statement label pos (bindReply arg (fun v q => forBuild ctx h v.1 v.2 q)) := by
  cases arg with
  | fail => rfl
  | hit v q tr =>
    cases hv : forKind h.awaited.isSome h.boundary.kind == some v.1.kind <;>
      simp [hv, forBuild, bindReply, markReply, Derivation.append]

private theorem part_build (label : String) (h : ForHead) (arg : Reply ForTail) :
    bindReply (forPartReply src ctx pos call label arg) (fun v q => forBuild ctx h v.1 v.2 q) =
      forBranch src ctx call h pos label arg := by
  rw [forPartReply, marked_build]
  simp only [bindReply_assoc, bindReply_pure, forBranch]
  rfl

private theorem next_build (h : ForHead) :
    bindReply (forDispatch src ctx pos call h.boundary.kind) (fun v q => forBuild ctx h v.1 v.2 q) =
      forNext src ctx call h pos := by
  unfold forDispatch forNext
  split
  · exact part_build _ _ _
  split <;> exact part_build _ _ _

theorem run_incremental_for_statement (d : Nat) (on : extra .for_statement = true) :
    let read := Read.run (incremental extra) src d
    Read.run (incremental extra) src (d + 1) .for_statement ctx pos =
      bindReply (forHeadReply src ctx pos read) (forNext src ctx read) := by
  dsimp only
  rw [Read.incremental_step (body := forStatement) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos forStatement = _
  rw [forStatement, forGuard, Doc.eval_seq, bindReply_assoc]
  simp only [bindReply_assoc, bindReply_pure, ← eval_forHead (src := src)]
  cases hit : Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos forHead with
  | fail => rfl
  | hit h q tr =>
    cases d with
    | zero => exact False.elim (forHeadReply_zero hit)
    | succ d =>
      rw [import_bind_hit, import_bind_hit, eval_forDispatch (src := src) (forHead_hit hit).2.2.2.1, next_build]

end Spec.TypeScript.Full
