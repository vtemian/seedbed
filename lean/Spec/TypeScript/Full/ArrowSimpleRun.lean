import Spec.TypeScript.Full.Incremental
import Spec.TypeScript.Full.NameEval
import Spec.TypeScript.Full.NamedEval
import Spec.TypeScript.Full.TypeKeywordEval
import Spec.TypeScript.Combinators
import Spec.TypeScript.EvalScope

namespace Spec.TypeScript.Full

open Initial

def arrowMarker (src : Source) (ctx : Context) (pos : Nat) (isAsync : Bool) : Reply Token :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .arrow ∧ (isAsync = true → t.precedingLineBreak = false) then
      .hit t t.span.stop { tokens := [t] }
    else .fail .miss

def arrowParameter (src : Source) (ctx : Context) (pos : Nat) (d : Nat) : Reply Node :=
  if d < 2 then .fail .exhausted
  else singleParameterReply ctx pos (nameReply .identifier_reference ctx pos
    (arrowName ctx) (scan src pos .normal ctx.mode))

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem eval_arrowMarker (isAsync : Bool) :
    eval (owner := .arrow_function) src call ctx pos
      (if isAsync then postfixToken .arrow else tok .arrow) = arrowMarker src ctx pos isAsync := by
  cases hs : scan src pos .normal ctx.mode with
  | error => cases isAsync <;> simp [eval, tok, postfixToken, arrowMarker, hs]
  | ok t =>
    cases isAsync <;> by_cases key : t.kind = .arrow <;> cases line : t.precedingLineBreak <;>
      simp [eval, tok, postfixToken, arrowMarker, hs, key, line]

theorem run_arrowParameter (d : Nat) :
    run (incremental extra) src d .single_parameter ctx pos = arrowParameter src ctx pos d := by
  rw [run, incremental_available rfl]
  match d with
  | 0 => rfl
  | 1 => rfl
  | n + 2 =>
    change run grammar src (n + 2) .single_parameter ctx pos = _
    rw [run_single_parameter, run_identifier_reference, arrowParameter, ite_eq_right (by simp)]
    rfl

def simpleFinish (src : Source) (ctx : Context) (first : Token) (mods : Option (Items Node))
    (p d : Nat) (isAsync : Bool) : Reply ArrowHead :=
  bindReply (arrowParameter src ctx p d) (fun parameter next =>
    bindReply (arrowMarker src ctx next isAsync) (fun marker stop =>
      .hit ⟨first.span.start, mods, none, arrowSingleton p parameter, none, marker⟩ stop {}))

def arrowModifiersReply (src : Source) (ctx : Context) (pos d : Nat) (isAsync : Bool) :
    Reply (Option (Items Node)) :=
  if isAsync then
    bindReply (run grammar src d .async_arrow_head ctx pos)
      (fun modifier stop => .hit (some (arrowSingleton pos modifier)) stop {})
  else .hit none pos {}

def simpleArrowRead (src : Source) (ctx : Context) (pos d : Nat) (isAsync : Bool) : Reply ArrowHead :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok first => bindReply (arrowModifiersReply src ctx pos d isAsync)
      (fun mods p => simpleFinish src ctx first mods p d isAsync)

theorem eval_arrowModifiers (d : Nat) (isAsync : Bool) :
    eval src (run (incremental extra) src d) ctx pos (arrowModifiers isAsync) =
      arrowModifiersReply src ctx pos d isAsync := by
  cases isAsync
  case false => rfl
  simp only [arrowModifiers, arrowModifiersReply, ↓reduceIte, eval_map, eval_seq, eval_ref, eval_here,
    bindReply_pure, bindReply_assoc]
  rw [run, incremental_available (r := .async_arrow_head) rfl]
  rfl

theorem eval_simpleArrowRead (d : Nat) (isAsync : Bool) :
    eval src (run (incremental extra) src d) ctx pos (simpleArrowHead isAsync) =
      simpleArrowRead src ctx pos d isAsync := by
  simp only [simpleArrowHead, eval_map, eval_seq, eval_arrowModifiers, eval_here,
    eval_ref, run_arrowParameter, eval_arrowMarker, bindReply_assoc, bindReply_pure,
    simpleArrowRead, simpleFinish]
  rw [eval]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t => rw [bindReply_pure]

end Spec.TypeScript.Full
