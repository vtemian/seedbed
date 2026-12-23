import Spec.TypeScript.Full.ParenArrowChoice

namespace Spec.TypeScript.Full

open Initial

def arrowChoices (src : Source) (ctx : Context) (pos d : Nat)
    (selected : Bool → Bool → Reply Node) : Reply Node :=
  parenSelect (arrowDecisionReply src ctx pos false false) (selected false)
    (choiceReply (.fail (delimitedIssue src ctx pos d false true))
      (parenSelect (arrowDecisionReply src ctx pos true false) (selected true)
        (.fail (delimitedIssue src ctx pos d true true))))

variable {src : Source} {ctx : Context} {pos d stop : Nat} {extra : Rule → Bool}
  {isAsync : Bool} {v : ArrowDecision} {tr : Derivation}

theorem genericAfterParen_miss
    (hit : arrowDecisionReply src ctx pos isAsync false = .hit v stop tr) :
    delimitedIssue src ctx pos d isAsync true = .miss := by
  cases isAsync with
  | false =>
    change arrowProbeReply src ctx pos false (scan src pos .normal ctx.mode) = _ at hit
    obtain ⟨left, hs, kind⟩ := arrowProbe_opener hit
    change left.kind = .leftParen at kind
    simp [delimitedIssue, arrowDecisionReply, hs, arrowProbeReply, kind]
  | true =>
    obtain ⟨kw, left, hs, hk, hn, line, kind⟩ := asyncArrow_opener hit
    change left.kind = .leftParen at kind
    simp [delimitedIssue, arrowDecisionReply, hs, hk, hn, line, arrowProbeReply, kind]

theorem asyncAfterPlainParen_miss
    (hit : arrowDecisionReply src ctx pos false false = .hit v stop tr) (generic : Bool) :
    arrowDecisionReply src ctx pos true generic = .fail .miss := by
  change arrowProbeReply src ctx pos false (scan src pos .normal ctx.mode) = _ at hit
  obtain ⟨left, hs, kind⟩ := arrowProbe_opener hit
  change left.kind = .leftParen at kind
  simp [arrowDecisionReply, hs, kind]

theorem afterPlainParen_miss (selected : Bool → Reply Node)
    (hit : arrowDecisionReply src ctx pos false false = .hit v stop tr) :
    choiceReply (.fail (delimitedIssue src ctx pos d false true))
      (parenSelect (arrowDecisionReply src ctx pos true false) selected
        (.fail (delimitedIssue src ctx pos d true true))) = .fail .miss := by
  rw [genericAfterParen_miss hit, asyncAfterPlainParen_miss hit false,
    delimitedIssue, asyncAfterPlainParen_miss hit true]
  rfl

theorem eval_genericArrow (d : Nat) (label : Alternative .arrow_function) (isAsync : Bool)
    (active : enabled .arrow_function label ctx = true)
    (types : extra .generic_arrow_head = false) :
    eval src (run (incremental extra) src d) ctx pos (delimitedArrow label isAsync true) =
      .fail (delimitedIssue src ctx pos d isAsync true) :=
  eval_disabledArrow d label isAsync true active types

theorem run_incremental_arrow_choices (d : Nat) (on : extra .arrow_function = true)
    (types : extra .generic_arrow_head = false) :
    run (incremental extra) src (d + 1) .arrow_function ctx pos =
      choiceReply (arrowResult src ctx pos d false "simple" (run (incremental extra) src d))
        (choiceReply (arrowResult src ctx pos d true "async_simple" (run (incremental extra) src d))
          (arrowChoices src ctx pos d
            (parenArrowSelected src ctx pos (run (incremental extra) src d)))) := by
  rw [run, incremental_step (body := arrowFunction) on rfl]
  change eval src (run (incremental extra) src d) ctx pos arrowFunction = _
  rw [arrowFunction, eval_choice, eval_simpleArrow _ _ _ rfl, eval_choice,
    eval_simpleArrow _ _ _ rfl, eval_choice, eval_choice, eval_genericArrow _ _ _ rfl types,
    eval_choice, eval_genericArrow _ _ _ rfl types, arrowChoices]
  have asyncCase := eval_parenChoice (src := src) (ctx := ctx) (pos := pos)
    (call := run (incremental extra) src d) ⟨"async_parenthesized", by decide⟩ true rfl rfl
    (.fail (delimitedIssue src ctx pos d true true)) (fun hit => by rw [genericAfterParen_miss hit])
  have plainCase := eval_parenChoice (src := src) (ctx := ctx) (pos := pos)
    (call := run (incremental extra) src d) ⟨"parenthesized", by decide⟩ false rfl rfl _
    (fun hit => afterPlainParen_miss (d := d)
      (parenArrowSelected src ctx pos (run (incremental extra) src d) true) hit)
  rw [asyncCase, plainCase]

private theorem parenSelect_congr {f g : Bool → Reply Node} {x y : Reply Node}
    (same : ∀ definite : Bool, arrowDecisionReply src ctx pos isAsync false =
      .hit (if definite then .definite else .possible) pos {} → f definite = g definite)
    (other : x = y) :
    parenSelect (arrowDecisionReply src ctx pos isAsync false) f x =
      parenSelect (arrowDecisionReply src ctx pos isAsync false) g y := by
  subst y
  cases hd : arrowDecisionReply src ctx pos isAsync false with
  | fail why => cases why <;> rfl
  | hit value q trace =>
    have probe := (eval_arrowDecision (src := src) (ctx := ctx) (pos := pos)
      (call := run grammar src 0) isAsync false).trans hd
    obtain ⟨hq, ht⟩ := arrowDecision_hit probe
    subst q
    subst trace
    cases value with
    | declined => rfl
    | possible => exact same false hd
    | definite => exact same true hd

theorem arrowChoices_congr {f g : Bool → Bool → Reply Node}
    (same : ∀ isAsync definite : Bool, arrowDecisionReply src ctx pos isAsync false =
      .hit (if definite then .definite else .possible) pos {} → f isAsync definite = g isAsync definite) :
    arrowChoices src ctx pos d f = arrowChoices src ctx pos d g := by
  unfold arrowChoices
  apply parenSelect_congr (same false)
  apply congrArg (choiceReply _)
  exact parenSelect_congr (same true) rfl

end Spec.TypeScript.Full
