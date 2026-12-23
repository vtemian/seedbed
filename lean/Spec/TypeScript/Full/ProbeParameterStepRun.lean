import Spec.TypeScript.Full.ProbeParameterRecovery

namespace Spec.TypeScript.Full

open Initial

def probeParameterAfter (src : Source) (d : Nat) (extra : Rule → Bool) (ctx : Context)
    (pos : Nat) (child : Reply Node) : Reply ProbeEntry :=
  match child with
  | .fail .miss => probeParameterMissing src d extra ctx pos
  | .fail why => .fail why
  | .hit n q tr => prependReply tr (probeParameterComma src ctx (some n) q)

def probeParameterRead (src : Source) (d : Nat) (extra : Rule → Bool) (ctx : Context)
    (pos : Nat) : Reply ProbeEntry :=
  probeParameterAfter src d extra ctx pos (run (incremental extra) src d .parameter ctx pos)

variable {src : Source} {call : Call Value} {ctx : Context} {pos d : Nat} {t : Token}
  {extra : Rule → Bool}

private theorem eval_probeAfterPrefix {tr : Derivation} {q : Nat}
    (hit : eval src call ctx pos missingParameterPrefix = .hit () q tr)
    (hs : scan src pos .normal ctx.mode = .ok t) (hk : t.kind ≠ .question)
    (retry : Reply ProbeEntry) :
    choiceReply (eval src call ctx pos namelessParameter) retry =
      prependReply tr (probeParameterQuestion src call ctx q) := by
  rw [eval_namelessParameter, namelessParameterHead, eval_choice, eval, tok, eval,
    hs, eval, eval, hit]
  simp only [hk, false_and, ↓reduceIte, choiceReply, probeParameterQuestion]
  rw [eval_probeOptionalToken (kind := .question) (by decide)]
  cases optional : probeOptionalToken src ctx q .question with
  | fail why =>
    have ne : why ≠ .miss := by
      unfold probeOptionalToken at optional
      split at optional
      · cases optional
        exact fun h => nomatch h
      · split at optional <;> contradiction
    cases why <;> first | contradiction | rfl
  | hit question next body =>
    rw [prependReply_append]
    exact probeChoice_committed (probePrepend_committed probeParameterAnnotation_committed)

private theorem eval_probeMissing :
    eval src (run (incremental extra) src d) ctx pos
      (.choice namelessParameter (.map (fun _ => (none, none)) stalledParameter)) =
      probeParameterMissing src d extra ctx pos := by
  rw [eval_choice, probeParameterMissing]
  cases hs : scan src pos .normal ctx.mode with
  | error =>
    rw [eval_namelessParameter, namelessParameterHead, eval_choice, eval, tok, eval, hs]
    rfl
  | ok t =>
    by_cases hk : t.kind = .question
    · have he : t.kind ≠ .eof := by rw [hk]; decide
      rw [eval_namelessParameter, namelessParameterHead, eval_choice, eval, tok, eval, hs]
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
      exact probeChoice_committed (probePrepend_committed probeParameterAnnotation_committed)
    simp only [ite_eq_right hk, probeParameterAfterGroups]
    rw [← eval_missingParameterPrefix (extra := extra) (d := d) hs]
    cases hp : eval src (run (incremental extra) src d) ctx pos missingParameterPrefix with
    | hit v q tr =>
      cases v
      exact eval_probeAfterPrefix hp hs hk _
    | fail why =>
      rw [eval_namelessParameter, namelessParameterHead, eval_choice, eval, tok, eval, hs,
        eval, eval, hp, eval, eval_stalledParameter hs]
      cases why <;> cases probeParameterStalled t.kind <;>
        simp only [hk, false_and, ↓reduceIte] <;> rfl

theorem eval_probeParameterStep :
    eval src (run (incremental extra) src d) ctx pos probeParameterStep =
      probeParameterRead src d extra ctx pos := by
  rw [probeParameterStep, eval_choice, eval_probeMissing, eval, eval, eval_ref, probeParameterRead]
  cases run (incremental extra) src d .parameter ctx pos with
  | fail why => cases why <;> rfl
  | hit n q tr =>
    dsimp only [probeParameterAfter]
    rw [eval_probeOptionalToken (kind := .comma) (by decide)]
    rw [← probeChoice_committed (probePrepend_committed
      (tr := tr) (probeParameterComma_committed (src := src) (ctx := ctx)
        (item := some n) (pos := q))) (b := probeParameterMissing src d extra ctx pos)]
    unfold probeParameterComma
    cases probeOptionalToken src ctx q .comma <;> rfl

end Spec.TypeScript.Full
