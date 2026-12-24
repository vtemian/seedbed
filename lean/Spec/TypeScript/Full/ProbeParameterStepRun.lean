import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ProbeParameterRecovery

namespace Spec.TypeScript.Full

open Initial

def probeParameterAfter (src : Read.Input) (d : Nat) (extra : Rule → Bool) (ctx : Context)
    (pos : Nat) (child : Reply Node) : Reply ProbeEntry :=
  match child with
  | .fail .miss => probeParameterMissing src d extra ctx pos
  | .fail why => .fail why
  | .hit n q tr => prependReply tr (probeParameterComma src ctx (some n) q)

def probeParameterRead (src : Read.Input) (d : Nat) (extra : Rule → Bool) (ctx : Context)
    (pos : Nat) : Reply ProbeEntry :=
  probeParameterAfter src d extra ctx pos (Read.run (incremental extra) src d .parameter ctx pos)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos d : Nat} {t : Token}
  {extra : Rule → Bool}

private theorem eval_probeAfterPrefix {tr : Derivation} {q : Nat}
    (hit : Doc.eval src.entry src.bytes call ctx pos missingParameterPrefix = .hit () q tr)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) (hk : t.kind ≠ .question)
    (retry : Reply ProbeEntry) :
    choiceReply (Doc.eval src.entry src.bytes call ctx pos namelessParameter) retry =
      prependReply tr (probeParameterQuestion src call ctx q) := by
  rw [eval_namelessParameter (src := src), namelessParameterHead, Doc.eval_choice, Doc.eval, tok, Doc.eval,
    hs, Doc.eval, Doc.eval, hit]
  simp only [hk, false_and, ↓reduceIte, choiceReply, probeParameterQuestion]
  erw [eval_probeOptionalToken (src := src) (kind := .question) (by decide)]
  cases optional : probeOptionalToken src ctx q .question with
  | fail why =>
    cases why
    case miss => exact False.elim (probeOptionalToken_committed optional)
    all_goals rfl
  | hit question next body =>
    rw [prependReply_append]
    exact probeChoice_committed (probePrepend_committed probeParameterAnnotation_committed)

private theorem eval_probeMissing :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos
      (.choice namelessParameter (.map (fun _ => (none, none)) stalledParameter)) =
      probeParameterMissing src d extra ctx pos := by
  rw [Doc.eval_choice, probeParameterMissing]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error =>
    rw [eval_namelessParameter (src := src), namelessParameterHead, Doc.eval_choice, Doc.eval, tok, Doc.eval, hs]
    rfl
  | ok t =>
    by_cases hk : t.kind = .question
    · have he : t.kind ≠ .eof := by rw [hk]; decide
      rw [eval_namelessParameter (src := src), namelessParameterHead, Doc.eval_choice, Doc.eval, tok, Doc.eval, hs]
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
      exact probeChoice_committed (probePrepend_committed probeParameterAnnotation_committed)
    simp only [ite_eq_right hk, probeParameterAfterGroups]
    rw [← eval_missingParameterPrefix (src := src) (extra := extra) (d := d) hs]
    cases hp : Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos missingParameterPrefix with
    | hit v q tr =>
      cases v
      exact eval_probeAfterPrefix (src := src) hp hs hk _
    | fail why =>
      rw [eval_namelessParameter (src := src), namelessParameterHead, Doc.eval_choice, Doc.eval, tok, Doc.eval, hs,
        Doc.eval, Doc.eval, hp, Doc.eval, eval_stalledParameter (src := src) hs]
      cases why <;> cases probeParameterStalled t.kind <;>
        simp only [hk, false_and, ↓reduceIte] <;> rfl

theorem eval_probeParameterStep :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos probeParameterStep =
      probeParameterRead src d extra ctx pos := by
  rw [probeParameterStep, Doc.eval_choice, eval_probeMissing (src := src), Doc.eval, Doc.eval, Doc.eval_ref, probeParameterRead]
  cases Read.run (incremental extra) src d .parameter ctx pos with
  | fail why => cases why <;> rfl
  | hit n q tr =>
    dsimp only [probeParameterAfter]
    rw [eval_probeOptionalToken (src := src) (kind := .comma) (by decide)]
    rw [← probeChoice_committed (probePrepend_committed
      (tr := tr) (probeParameterComma_committed (src := src) (ctx := ctx)
        (item := some n) (pos := q))) (b := probeParameterMissing src d extra ctx pos)]
    unfold probeParameterComma
    cases probeOptionalToken src ctx q .comma <;> rfl

end Spec.TypeScript.Full
