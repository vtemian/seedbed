import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ForTails

namespace Spec.TypeScript.Full

open Initial

def forDispatch (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value)
    (k : TokenKind) : Reply (ForTail × Node) :=
  if k = .semicolon then forPartReply src ctx pos call "classic" (forClassic src ctx pos call)
  else if k = .kwIn then forPartReply src ctx pos call "in" (forKeys src ctx pos call)
  else forPartReply src ctx pos call "of" (forValues src ctx pos call)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}
  {t : Token}

private theorem committed_bind {α β} {arg : Reply α} {next : α → Nat → Reply β}
    (h : arg ≠ .fail .miss) (hn : ∀ x q, next x q ≠ .fail .miss) :
    bindReply arg next ≠ .fail .miss := by
  cases arg with
  | fail why => intro eq; cases eq; exact h rfl
  | hit v q tr =>
    cases he : next v q with
    | fail why =>
      simp only [bindReply, he]
      intro eq
      exact hn v q (he.trans (by cases eq; rfl))
    | hit => simp [bindReply, he]

private theorem committed_mark {α} {arg : Reply α} {r : Rule} {label : String}
    (h : arg ≠ .fail .miss) : markReply r label pos arg ≠ .fail .miss := by
  cases arg with
  | fail => exact h
  | hit => simp [markReply]

private theorem committed_part {arg : Reply ForTail} {label : String}
    (h : arg ≠ .fail .miss) : forPartReply src ctx pos call label arg ≠ .fail .miss :=
  committed_mark (committed_bind h (fun _ _ =>
    committed_bind import_required_noMiss (fun _ _ =>
      committed_bind branchBody_committed (fun _ _ eq => by cases eq))))

private theorem committed_optional :
    forOptional ctx pos call ≠ .fail .miss := by
  unfold forOptional
  cases call .expression (ctx.enter .allowIn) pos with
  | hit => simp [optReply]
  | fail why => cases why <;> simp [optReply]

private theorem committed_classic (seen : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (kind : t.kind = .semicolon) : forClassic src ctx pos call ≠ .fail .miss := by
  refine committed_bind ?_ (fun _ _ =>
    committed_bind committed_optional (fun _ _ =>
      committed_bind (committed_mark import_required_noMiss) (fun _ _ =>
        committed_bind committed_optional (fun _ _ eq => by cases eq))))
  simp [forSemi, importToken, seen, kind, markReply]

private theorem committed_keys (seen : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (kind : t.kind = .kwIn) : forKeys src ctx pos call ≠ .fail .miss := by
  refine committed_bind ?_ (fun _ _ => committed_bind statementRead_committed
    (fun _ _ eq => by cases eq))
  rw [importWord, seen]
  simp only [ite_eq_left kind]
  split <;> simp

private theorem choose_part {α} {a : Reply α} (b : Reply α) (h : a ≠ .fail .miss) :
    choiceReply a b = a := by
  cases a with
  | hit => rfl
  | fail why => cases why <;> first | rfl | exact False.elim (h rfl)

theorem eval_forDispatch (seen : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src (d + 1)) ctx pos forTail =
      forDispatch src ctx pos (Read.run (incremental extra) src (d + 1)) t.kind := by
  rw [eval_forTail (src := src), forDispatch]
  by_cases semi : t.kind = .semicolon
  · rw [ite_eq_left semi, choose_part _ (committed_part (committed_classic seen semi))]
  rw [ite_eq_right semi]
  have no : forClassic src ctx pos (Read.run (incremental extra) src (d + 1)) = .fail .miss := by
    simp [forClassic, forSemi, importToken, seen, semi, markReply, bindReply]
  rw [no]
  have drop (label : String) (x : Reply (ForTail × Node)) :
      choiceReply (forPartReply src ctx pos (Read.run (incremental extra) src (d + 1))
        label (.fail .miss)) x = x := rfl
  rw [drop]
  by_cases keys : t.kind = .kwIn
  · rw [ite_eq_left keys, choose_part _ (committed_part (committed_keys seen keys))]
  rw [ite_eq_right keys]
  have skip : forKeys src ctx pos (Read.run (incremental extra) src (d + 1)) = .fail .miss := by
    simp [forKeys, importWord, seen, keys, bindReply]
  rw [skip, drop]

end Spec.TypeScript.Full
