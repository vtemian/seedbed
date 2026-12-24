import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ArrowSimpleRun
import Spec.TypeScript.Full.ComputedNameRun

namespace Spec.TypeScript.Full

open Initial

def parenScope (ctx : Context) (isAsync : Bool) : Context :=
  ctx.enter (.parameters (if isAsync then .asyncFunction else .ordinary))

def parenParameters (src : Read.Input) (ctx : Context) (isAsync : Bool) (call : Call Value)
    (pos : Nat) : Reply Delimited :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .leftParen then call .parenthesized_head (parenScope ctx isAsync) pos
    else .fail (.syntaxError t.span.start)

def requiredArrow (src : Read.Input) (ctx : Context) (pos : Nat) : Reply Token :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .arrow then .hit t t.span.stop {tokens := [t]}
    else .fail (.syntaxError t.span.start)

def parenAfterList (src : Read.Input) (ctx : Context) (call : Call Value) (first : Token)
    (mods : Option (Items Node)) (types : Option Delimited) (ps : Delimited) (pos : Nat) :
    Reply ArrowHead :=
  bindReply (optReply pos (call .return_annotation ctx pos)) (fun result next =>
    bindReply (requiredArrow src ctx next) (fun marker stop =>
      .hit ⟨first.span.start, mods, types, ps.items, result, marker⟩ stop {}))

def parenAfterTypes (src : Read.Input) (ctx : Context) (isAsync : Bool) (call : Call Value)
    (first : Token) (mods : Option (Items Node)) (types : Option Delimited) (pos : Nat) :
    Reply ArrowHead :=
  bindReply (parenParameters src ctx isAsync call pos) (parenAfterList src ctx call first mods types)

def parenBeforeTypes (src : Read.Input) (ctx : Context) (isAsync generic : Bool) (call : Call Value)
    (first : Token) (mods : Option (Items Node)) (pos : Nat) : Reply ArrowHead :=
  if generic then
    bindReply (call .generic_arrow_head ctx pos) (fun types next =>
      parenAfterTypes src ctx isAsync call first mods (some types) next)
  else parenAfterTypes src ctx isAsync call first mods none pos

def parenArrowRead (src : Read.Input) (ctx : Context) (pos d : Nat) (isAsync generic : Bool)
    (call : Call Value) : Reply ArrowHead :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok first =>
    bindReply (arrowModifiersReply src ctx pos d isAsync) (fun mods p =>
      parenBeforeTypes src ctx isAsync generic call first mods p)

variable {src : Read.Input} {ctx : Context} {pos : Nat} {call : Call Value} {extra : Rule → Bool}

theorem parenArrowRead_ready {d q : Nat} {isAsync generic : Bool} {first : Token}
    {mods : Option (Items Node)} {tr : Derivation}
    (start : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok first)
    (ready : arrowModifiersReply src ctx pos d isAsync = .hit mods q tr) :
    parenArrowRead src ctx pos d isAsync generic call = prependReply tr
      (parenBeforeTypes src ctx isAsync generic call first mods q) := by
  simp only [parenArrowRead, start, ready, bindReply]
  cases parenBeforeTypes src ctx isAsync generic call first mods q <;> rfl

private theorem eval_parenParameters (isAsync : Bool) :
    Doc.eval (owner := .arrow_function) src.entry src.bytes call ctx pos
      (.map Prod.snd (.seq (signatureDelimiter .leftParen)
        (.within (.parameters (if isAsync then .asyncFunction else .ordinary))
          (.ref .parenthesized_head)))) =
      parenParameters src ctx isAsync call pos := by
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [Doc.eval, signatureDelimiter, parenParameters, hs]
  | ok t =>
    by_cases test : t.kind = .leftParen
    · simp [signatureDelimiter, Doc.eval, hs, test, parenParameters, parenScope]
      cases call .parenthesized_head
        (ctx.enter (.parameters (if isAsync then .asyncFunction else .ordinary))) pos <;>
        simp [Derivation.append]
    · simp [signatureDelimiter, Doc.eval, hs, test, parenParameters]

theorem eval_parenArrowRead (d : Nat) (isAsync generic : Bool) :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos (delimitedArrowHead isAsync generic) =
      parenArrowRead src ctx pos d isAsync generic (Read.run (incremental extra) src d) := by
  cases generic <;>
    simp only [delimitedArrowHead, Bool.false_eq_true, ↓reduceIte, Doc.eval_map, Doc.eval_seq,
      eval_arrowModifiers (src := src), Doc.eval_here, Doc.eval_opt, Doc.eval_ref,
      eval_requiredRight (src := src) (kind := .arrow) (by decide), bindReply_assoc, bindReply_pure,
      parenArrowRead, parenBeforeTypes, parenAfterTypes]
  all_goals
    rw [Doc.eval]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | error => rfl
    | ok t =>
      rw [bindReply_pure]
      simp only [← eval_parenParameters (src := src), Doc.eval_map, Doc.eval_seq, bindReply_assoc, bindReply_pure]
      rfl

end Spec.TypeScript.Full
