import Spec.TypeScript.Full.ArrowSimpleRun
import Spec.TypeScript.Full.ComputedNameRun

namespace Spec.TypeScript.Full

open Initial

def parenScope (ctx : Context) (isAsync : Bool) : Context :=
  ctx.enter (.parameters (if isAsync then .asyncFunction else .ordinary))

def parenParameters (src : Source) (ctx : Context) (isAsync : Bool) (call : Call Value)
    (pos : Nat) : Reply Delimited :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .leftParen then call .parenthesized_head (parenScope ctx isAsync) pos
    else .fail (.syntaxError t.span.start)

def requiredArrow (src : Source) (ctx : Context) (pos : Nat) : Reply Token :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .arrow then .hit t t.span.stop {tokens := [t]}
    else .fail (.syntaxError t.span.start)

def parenAfterList (src : Source) (ctx : Context) (call : Call Value) (first : Token)
    (mods : Option (Items Node)) (ps : Delimited) (pos : Nat) : Reply ArrowHead :=
  bindReply (optReply pos (call .return_annotation ctx pos)) (fun result next =>
    bindReply (requiredArrow src ctx next) (fun marker stop =>
      .hit ⟨first.span.start, mods, none, ps.items, result, marker⟩ stop {}))

def parenArrowRead (src : Source) (ctx : Context) (pos d : Nat) (isAsync : Bool)
    (call : Call Value) : Reply ArrowHead :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok first =>
    bindReply (arrowModifiersReply src ctx pos d isAsync) (fun mods p =>
      bindReply (parenParameters src ctx isAsync call p) (parenAfterList src ctx call first mods))

variable {src : Source} {ctx : Context} {pos : Nat} {call : Call Value} {extra : Rule → Bool}

private theorem eval_parenParameters (isAsync : Bool) :
    eval (owner := .arrow_function) src call ctx pos
      (.map Prod.snd (.seq (signatureDelimiter .leftParen)
        (.within (.parameters (if isAsync then .asyncFunction else .ordinary))
          (.ref .parenthesized_head)))) =
      parenParameters src ctx isAsync call pos := by
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [eval, signatureDelimiter, parenParameters, hs]
  | ok t =>
    by_cases test : t.kind = .leftParen
    · simp [signatureDelimiter, eval, hs, test, parenParameters, parenScope]
      cases call .parenthesized_head
        (ctx.enter (.parameters (if isAsync then .asyncFunction else .ordinary))) pos <;>
        simp [Derivation.append]
    · simp [signatureDelimiter, eval, hs, test, parenParameters]

theorem eval_parenArrowRead (d : Nat) (isAsync : Bool) :
    eval src (run (incremental extra) src d) ctx pos (delimitedArrowHead isAsync false) =
      parenArrowRead src ctx pos d isAsync (run (incremental extra) src d) := by
  simp only [delimitedArrowHead, Bool.false_eq_true, ↓reduceIte, eval_map, eval_seq,
    eval_arrowModifiers, eval_here, eval_opt, eval_ref,
    eval_requiredRight (kind := .arrow) (by decide), bindReply_assoc, bindReply_pure,
    parenArrowRead]
  rw [eval]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    rw [bindReply_pure]
    simp only [← eval_parenParameters, eval_map, eval_seq, bindReply_assoc, bindReply_pure]
    rfl

end Spec.TypeScript.Full
