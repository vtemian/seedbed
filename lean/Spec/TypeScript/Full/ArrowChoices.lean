import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ParenArrowChoice

namespace Spec.TypeScript.Full

open Initial

def genericSelect (src : Read.Input) (ctx : Context) (pos : Nat) (isAsync : Bool)
    (selected : Bool → Reply Node) (rest : Reply Node) : Reply Node :=
  if src.language.typed then parenSelect (arrowDecisionReply src ctx pos isAsync true) selected rest
  else rest

def arrowChoices (src : Read.Input) (ctx : Context) (pos : Nat)
    (selected : Bool → Bool → Bool → Reply Node) : Reply Node :=
  parenSelect (arrowDecisionReply src ctx pos false false) (selected false false)
    (genericSelect src ctx pos false (selected false true)
      (parenSelect (arrowDecisionReply src ctx pos true false) (selected true false)
        (genericSelect src ctx pos true (selected true true) (.fail .miss))))

variable {src : Read.Input} {ctx : Context} {pos stop : Nat} {extra : Rule → Bool}
  {isAsync generic : Bool} {v : ArrowDecision} {tr : Derivation}

theorem genericAfterParen_miss
    (hit : arrowDecisionReply src ctx pos isAsync false = .hit v stop tr) :
    arrowDecisionReply src ctx pos isAsync true = .fail .miss := by
  cases isAsync with
  | false =>
    change arrowProbeReply src ctx pos false (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal) = _ at hit
    obtain ⟨left, hs, kind⟩ := arrowProbe_opener hit
    change left.kind = .leftParen at kind
    simp [arrowDecisionReply, hs, arrowProbeReply, kind]
  | true =>
    obtain ⟨kw, left, hs, hk, hn, line, kind⟩ := asyncArrow_opener hit
    change left.kind = .leftParen at kind
    simp [arrowDecisionReply, hs, hk, hn, line, arrowProbeReply, kind]

theorem asyncAfterPlain_miss
    (hit : arrowDecisionReply src ctx pos false generic = .hit v stop tr) (next : Bool) :
    arrowDecisionReply src ctx pos true next = .fail .miss := by
  change arrowProbeReply src ctx pos generic (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal) = _ at hit
  obtain ⟨left, hs, kind⟩ := arrowProbe_opener hit
  cases generic <;> simp [arrowDecisionReply, hs, kind]

private theorem afterPlain_miss (selected : Bool → Bool → Reply Node)
    (hit : arrowDecisionReply src ctx pos false generic = .hit v stop tr) :
    parenSelect (arrowDecisionReply src ctx pos true false) (selected false)
      (parenSelect (arrowDecisionReply src ctx pos true true) (selected true) (.fail .miss)) =
      .fail .miss := by
  rw [asyncAfterPlain_miss hit false, asyncAfterPlain_miss hit true]
  rfl

private theorem afterPlainParen_miss (selected : Bool → Bool → Bool → Reply Node)
    (hit : arrowDecisionReply src ctx pos false false = .hit v stop tr) :
    parenSelect (arrowDecisionReply src ctx pos false true) (selected false true)
      (parenSelect (arrowDecisionReply src ctx pos true false) (selected true false)
        (parenSelect (arrowDecisionReply src ctx pos true true) (selected true true) (.fail .miss))) =
      .fail .miss := by
  rw [genericAfterParen_miss hit, afterPlain_miss (selected true) hit]
  rfl

theorem run_incremental_arrow_choices (d : Nat) (on : extra .arrow_function = true) :
    Read.run (incremental extra) src (d + 1) .arrow_function ctx pos =
      choiceReply (arrowResult src ctx pos d false "simple" (Read.run (incremental extra) src d))
        (choiceReply (arrowResult src ctx pos d true "async_simple" (Read.run (incremental extra) src d))
          (arrowChoices src ctx pos
            (parenArrowSelected src ctx pos (Read.run (incremental extra) src d)))) := by
  rw [Read.incremental_step on (JavaScript.grammar_arrow _) (by decide), Read.eval, eval_arrowForm]
  dsimp only
  rw [eval_simpleArrow (src := src) _ _ _ rfl, eval_simpleArrow (src := src) _ _ _ rfl, arrowChoices]
  let call := Read.run (incremental extra) src d
  let selected := parenArrowSelected src ctx pos call
  unfold genericSelect
  cases src.language.typed
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have last := eval_parenChoice (src := src) (ctx := ctx) (pos := pos) (call := call)
      ⟨"async_parenthesized", by decide⟩ true false rfl rfl (.fail .miss) (fun _ => rfl)
    have plain := eval_parenChoice (src := src) (ctx := ctx) (pos := pos) (call := call)
      ⟨"parenthesized", by decide⟩ false false rfl rfl
      (parenSelect (arrowDecisionReply src ctx pos true false) (selected true false) (.fail .miss))
      (fun hit => by rw [asyncAfterPlain_miss hit false]; rfl)
    rw [last, plain]
  simp only [↓reduceIte]
  have last := eval_parenChoice (src := src) (ctx := ctx) (pos := pos) (call := call)
    ⟨"async_generic", by decide⟩ true true rfl rfl (.fail .miss) (fun _ => rfl)
  rw [arrowChoice_last] at last
  have asyncCase := eval_parenChoice (src := src) (ctx := ctx) (pos := pos) (call := call)
    ⟨"async_parenthesized", by decide⟩ true false rfl rfl
    (parenSelect (arrowDecisionReply src ctx pos true true) (selected true true) (.fail .miss))
    (fun hit => by rw [genericAfterParen_miss hit]; rfl)
  have genericCase := eval_parenChoice (src := src) (ctx := ctx) (pos := pos) (call := call)
    ⟨"generic", by decide⟩ false true rfl rfl _ (fun hit => afterPlain_miss (selected true) hit)
  have plainCase := eval_parenChoice (src := src) (ctx := ctx) (pos := pos) (call := call)
    ⟨"parenthesized", by decide⟩ false false rfl rfl _ (fun hit => afterPlainParen_miss selected hit)
  rw [last, asyncCase, genericCase, plainCase]

private theorem parenSelect_congr {f g : Bool → Reply Node} {x y : Reply Node}
    (same : ∀ definite : Bool, arrowDecisionReply src ctx pos isAsync generic =
      .hit (if definite then .definite else .possible) pos {} → f definite = g definite)
    (other : x = y) :
    parenSelect (arrowDecisionReply src ctx pos isAsync generic) f x =
      parenSelect (arrowDecisionReply src ctx pos isAsync generic) g y := by
  subst y
  cases hd : arrowDecisionReply src ctx pos isAsync generic with
  | fail why => cases why <;> rfl
  | hit value q trace =>
    have probe := (eval_arrowDecision (src := src) (ctx := ctx) (pos := pos)
      (call := Read.run grammar src 0) isAsync generic).trans hd
    obtain ⟨hq, ht⟩ := arrowDecision_hit probe
    subst q
    subst trace
    cases value with
    | declined => rfl
    | possible => exact same false hd
    | definite => exact same true hd

theorem arrowChoices_congr {f g : Bool → Bool → Bool → Reply Node}
    (same : ∀ isAsync generic definite : Bool, arrowDecisionReply src ctx pos isAsync generic =
      .hit (if definite then .definite else .possible) pos {} →
        f isAsync generic definite = g isAsync generic definite) :
    arrowChoices src ctx pos f = arrowChoices src ctx pos g := by
  unfold arrowChoices genericSelect
  cases src.language.typed
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact parenSelect_congr (same false false) (parenSelect_congr (same true false) rfl)
  simp only [↓reduceIte]
  apply parenSelect_congr (same false false)
  apply parenSelect_congr (same false true)
  apply parenSelect_congr (same true false)
  exact parenSelect_congr (same true true) rfl

end Spec.TypeScript.Full
