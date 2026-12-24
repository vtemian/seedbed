import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadNamedEval
import Spec.TypeScript.Full.ReadPrimaries
import Spec.TypeScript.Full.ReadStage
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.Incremental
import Spec.TypeScript.Full.NameEval
import Spec.TypeScript.Full.NamedEval
import Spec.TypeScript.Full.TypeKeywordEval
import Spec.TypeScript.Combinators
import Spec.TypeScript.EvalScope

namespace Spec.TypeScript.Full

open Initial

def arrowMarker (src : Read.Input) (ctx : Context) (pos : Nat) (isAsync : Bool) : Reply Token :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .arrow ∧ (isAsync = true → t.precedingLineBreak = false) then
      .hit t t.span.stop { tokens := [t] }
    else .fail .miss

def arrowParameter (src : Read.Input) (ctx : Context) (pos : Nat) (d : Nat) : Reply Node :=
  if d < 2 then .fail .exhausted
  else singleParameterReply ctx pos (nameReply .identifier_reference ctx pos
    (arrowName ctx) (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal))

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem eval_arrowMarker (isAsync : Bool) :
    Doc.eval (owner := .arrow_function) src.entry src.bytes call ctx pos
      (if isAsync then postfixToken .arrow else tok .arrow) = arrowMarker src ctx pos isAsync := by
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => cases isAsync <;> simp [Doc.eval, tok, postfixToken, arrowMarker, hs]
  | ok t =>
    cases isAsync <;> by_cases key : t.kind = .arrow <;> cases line : t.precedingLineBreak <;>
      simp [Doc.eval, tok, postfixToken, arrowMarker, hs, key, line]

theorem run_arrowParameter (d : Nat) :
    Read.run (incremental extra) src d .single_parameter ctx pos = arrowParameter src ctx pos d := by
  rw [Read.incremental_available rfl]
  match d with
  | 0 => rfl
  | 1 => rfl
  | n + 2 =>
    change Read.run grammar src (n + 2) .single_parameter ctx pos = _
    rw [Read.run_single_parameter, Read.run_identifier_reference, arrowParameter, ite_eq_right (by simp)]
    rfl

def simpleFinish (src : Read.Input) (ctx : Context) (first : Token) (mods : Option (Items Node))
    (p d : Nat) (isAsync : Bool) : Reply ArrowHead :=
  bindReply (arrowParameter src ctx p d) (fun parameter next =>
    bindReply (arrowMarker src ctx next isAsync) (fun marker stop =>
      .hit ⟨first.span.start, mods, none, arrowSingleton p parameter, none, marker⟩ stop {}))

def arrowModifiersReply (src : Read.Input) (ctx : Context) (pos d : Nat) (isAsync : Bool) :
    Reply (Option (Items Node)) :=
  if isAsync then
    bindReply (Read.run grammar src d .async_arrow_head ctx pos)
      (fun modifier stop => .hit (some (arrowSingleton pos modifier)) stop {})
  else .hit none pos {}

def simpleArrowRead (src : Read.Input) (ctx : Context) (pos d : Nat) (isAsync : Bool) : Reply ArrowHead :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok first => bindReply (arrowModifiersReply src ctx pos d isAsync)
      (fun mods p => simpleFinish src ctx first mods p d isAsync)

theorem eval_arrowModifiers (d : Nat) (isAsync : Bool) :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos (arrowModifiers isAsync) =
      arrowModifiersReply src ctx pos d isAsync := by
  cases isAsync
  case false => rfl
  simp only [arrowModifiers, arrowModifiersReply, ↓reduceIte, Doc.eval_map, Doc.eval_seq, Doc.eval_ref, Doc.eval_here,
    bindReply_pure, bindReply_assoc]
  rw [Read.incremental_available (r := .async_arrow_head) rfl]
  rfl

theorem eval_simpleArrowRead (d : Nat) (isAsync : Bool) :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos (simpleArrowHead isAsync) =
      simpleArrowRead src ctx pos d isAsync := by
  simp only [simpleArrowHead, Doc.eval_map, Doc.eval_seq, eval_arrowModifiers (src := src), Doc.eval_here,
    Doc.eval_ref, run_arrowParameter, eval_arrowMarker (src := src), bindReply_assoc, bindReply_pure,
    simpleArrowRead, simpleFinish]
  rw [Doc.eval]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t => rw [bindReply_pure]

end Spec.TypeScript.Full
