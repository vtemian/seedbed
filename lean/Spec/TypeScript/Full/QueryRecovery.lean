import Spec.TypeScript.Full.AnnotationRun
import Spec.TypeScript.Full.TypeReferenceRun

namespace Spec.TypeScript.Full

open Initial

def queryDot (src : Source) (ctx : Context) (pos : Nat) (hole : Node) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t => if t.kind = .dot then .hit hole t.span.stop { tokens := [t] } else .hit hole pos {}

def queryRecovery (src : Source) (ctx : Context) (pos d : Nat) (hole : Node)
    (fuel : Nat) : Reply Node :=
  match gather (fun p => attemptReply (run grammar src d .qualified_name ctx p)) pos fuel with
  | .fail why => .fail why
  | .hit _ stop tr => prependReply tr (queryDot src ctx stop hole)

variable {src : Source} {ctx : Context} {pos d stop fuel : Nat} {hole value : Node}
  {tr : Derivation} {extra : Rule → Bool} {t : Token}

theorem queryRecovery_succ (fuel : Nat) :
    queryRecovery src ctx pos d hole (fuel + 1) =
      match run grammar src d .qualified_name ctx pos with
      | .fail .miss | .fail (.lexical _) | .fail (.syntaxError _) => queryDot src ctx pos hole
      | .fail why => .fail why
      | .hit _ next first => prependReply first (queryRecovery src ctx next d hole fuel) := by
  rw [queryRecovery, gather]
  cases h : run grammar src d .qualified_name ctx pos with
  | fail why =>
    cases why <;> cases hd : queryDot src ctx pos hole <;>
      simp [attemptReply, Failure.speculate, prependReply, Derivation.append, hd]
  | hit v next first =>
    have advance := (entityPart_progress h).1
    simp only [attemptReply, ite_eq_right (Nat.not_le_of_lt advance), queryRecovery]
    cases hg : gather (fun p => attemptReply (run grammar src d .qualified_name ctx p)) next fuel with
    | fail =>
      simp only [attemptReply] at hg
      rw [hg]
      rfl
    | hit items last rest =>
      simp only [attemptReply] at hg
      rw [hg]
      cases dot : queryDot src ctx last hole <;> simp [prependReply, Derivation.append, dot]

theorem queryDot_committed : queryDot src ctx pos hole ≠ .fail .miss := by
  unfold queryDot
  split
  · simp
  split <;> simp

theorem queryRecovery_committed : queryRecovery src ctx pos d hole fuel ≠ .fail .miss := by
  induction fuel generalizing pos with
  | zero => simp [queryRecovery, gather]
  | succ fuel ih =>
    rw [queryRecovery_succ]
    cases run grammar src d .qualified_name ctx pos with
    | fail why => cases why <;> first | exact queryDot_committed | simp
    | hit _ q first =>
      have ne := ih (pos := q)
      cases h : queryRecovery src ctx q d hole fuel with
      | hit => simp [h, prependReply]
      | fail why => cases why <;> simp [h, prependReply]; exact ne h

theorem queryRecovery_bounds (hi : pos ≤ src.length)
    (hit : queryRecovery src ctx pos d hole fuel = .hit value stop tr) :
    pos ≤ stop ∧ stop ≤ src.length := by
  have final {q : Nat} {last : Derivation} (le : q ≤ src.length)
      (ok : queryDot src ctx q hole = .hit value stop last) : q ≤ stop ∧ stop ≤ src.length := by
    unfold queryDot at ok
    split at ok
    · contradiction
    next t hs =>
      split at ok
      · cases ok; exact (scan_valid hs).1.1.bounds
      · cases ok; exact ⟨Nat.le_refl _, le⟩
  induction fuel generalizing pos tr with
  | zero => cases hit
  | succ fuel ih =>
    rw [queryRecovery_succ] at hit
    cases part : run grammar src d .qualified_name ctx pos with
    | fail why =>
      rw [part] at hit
      cases why <;> first | exact final hi hit | contradiction
    | hit v q first =>
      have progress := entityPart_progress part
      cases tail : queryRecovery src ctx q d hole fuel with
      | fail => simp [part, tail, prependReply] at hit
      | hit n last rest =>
        simp only [part, tail, prependReply] at hit
        cases hit
        have bounds := ih progress.2 tail
        exact ⟨Nat.le_trans (Nat.le_of_lt progress.1) bounds.1, bounds.2⟩

private theorem incremental_qualified_name :
    run (incremental extra) src d .qualified_name = run grammar src d .qualified_name := by
  simp only [run, incremental_available (r := .qualified_name) rfl]

theorem eval_missingQueryName (hs : scan src pos .normal ctx.mode = .ok t) :
    eval src (run (incremental extra) src d) ctx pos missingQueryName =
      if ctx.flags.typeProbe && !propertyWord t then
        queryRecovery src ctx pos d (Node.missingType ctx pos) (src.length - pos + 1)
      else .fail .miss := by
  let boundary : Body .type_query Token := .guard (fun _ x => !propertyWord x) (.peek .normal)
  have first : eval src (run (incremental extra) src d) ctx pos (missingTypeAt boundary) =
      if ctx.flags.typeProbe && !propertyWord t then .hit (Node.missingType ctx pos) pos {}
      else .fail .miss := by
    cases hp : ctx.flags.typeProbe <;> cases hw : propertyWord t <;>
      simp [missingTypeAt, boundary, Node.missingType, eval, hp, hs, hw, Derivation.append]
  rw [missingQueryName, eval, eval, first]
  by_cases ok : (ctx.flags.typeProbe && !propertyWord t) = true
  case neg => simp only [ite_eq_right ok]
  simp only [ite_eq_left ok]
  simp only [eval_seq, eval_many, eval_attempt, eval_ref, incremental_qualified_name, queryRecovery]
  cases gather (fun p => attemptReply (run grammar src d .qualified_name ctx p)) pos
      (src.length - pos + 1) with
  | fail => rfl
  | hit names last rest =>
    cases scanLast : scan src last .normal ctx.mode with
    | error =>
      simp [eval_opt, tok, eval, bindReply, optReply, scanLast, queryDot, prependReply]
    | ok dot =>
      by_cases hd : dot.kind = .dot <;>
        simp [eval_opt, tok, eval, bindReply, optReply, scanLast, hd, queryDot,
          prependReply, Derivation.append]

end Spec.TypeScript.Full
