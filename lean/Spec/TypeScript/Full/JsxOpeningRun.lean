import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.JsxAttributeRun
import Spec.TypeScript.Full.JsxOpeningEval

namespace Spec.TypeScript.Full

open Initial

def jsxTypeArgs (src : Read.Input) (ctx : Context) (call : Call Value) (pos : Nat) :
    Reply (Option Delimited) :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t => if t.kind == .less then optReply pos (call .type_arguments ctx pos)
    else .hit none pos {}

def jsxTagRight (src : Read.Input) (ctx : Context) (pos : Nat) : Reply Token :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsxTag with
  | .error e => .fail (.lexical e)
  | .ok t => if t.kind = .greater then .hit t t.span.stop {tokens := [t]}
    else .fail (.syntaxError t.span.start)

def jsxOpenEnd (src : Read.Input) (ctx : Context) (pos : Nat) : Reply (Bool × Token) :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsxTag with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .greater then
      .hit (false, t) t.span.stop
        ⟨[t], [⟨.jsx_opening_element, "open", pos, t.span.stop⟩]⟩
    else markReply .jsx_opening_element "self_closing" pos
      (bindReply (typeCloseRequired src ctx pos .slash) fun _ p =>
        bindReply (jsxTagRight src ctx p) fun right q => .hit (true, right) q {})

abbrev JsxFront := Token × Node × Option Delimited × Node

def jsxFront (src : Read.Input) (ctx : Context) (call : Call Value) (pos : Nat) : Reply JsxFront :=
  markReply .jsx_opening_element "head" pos
    (bindReply (jsxToken src ctx pos ctx.flags.jsxEntry.goal .less) fun left p =>
      bindReply (call .jsx_tag_name ctx p) fun name q =>
        bindReply (jsxTypeArgs src ctx call q) fun args next =>
          bindReply (call .jsx_attributes ctx next) fun attrs stop =>
            .hit (left, name, args, attrs) stop {})

def jsxOpenNode (ctx : Context) (start stop : Nat) (tag : Node) (args : Option Delimited)
    (attrs : Node) (closed : Bool) : Node :=
  let fields : Fields Node Kind.jsxOpeningElement.layout :=
    .child tag (.optionalMany (args.map Delimited.items) (.child attrs .nil))
  if closed then .inContext ctx ⟨start, stop⟩ .jsxSelfClosingElement fields
  else .inContext ctx ⟨start, stop⟩ .jsxOpeningElement fields

def jsxFinishHead (src : Read.Input) (ctx : Context) (head : JsxFront) (pos : Nat) : Reply Node :=
  bindReply (jsxOpenEnd src ctx pos) fun (closed, right) stop =>
    .hit (jsxOpenNode ctx head.1.span.start right.span.stop head.2.1 head.2.2.1 head.2.2.2 closed)
      stop {}

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}
  {r : Rule}

theorem eval_jsxTypeArgs :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos
      (opt (.map Prod.snd (.seq (nextKind .less) (.ref .type_arguments)))) =
      jsxTypeArgs src ctx call pos := by
  rw [Doc.eval_opt, nextKind, Doc.eval, Doc.eval, Doc.eval, Doc.eval, jsxTypeArgs]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases h : (t.kind == .less) = true
    · simp only [ite_eq_left h, Doc.eval_ref]
      cases call .type_arguments ctx pos with
      | fail => rfl
      | hit => simp [optReply, Derivation.append]
    · simp only [ite_eq_right h]; rfl

theorem eval_jsxTagRight :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos jsxRight = jsxTagRight src ctx pos := by
  rw [jsxRight, Doc.eval, Doc.eval, Doc.eval, Doc.eval, jsxTagRight]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsxTag with
  | error => rfl
  | ok t => by_cases h : t.kind = .greater <;> simp [Doc.eval, hs, h, Derivation.append]

private theorem open_end (hm : ctx.mode = .tsx) :
    Doc.eval src.entry src.bytes call ctx pos jsxOpeningEnd = jsxOpenEnd src ctx pos := by
  rw [jsxOpeningEnd, Doc.eval_choice, Doc.eval_tag, ite_eq_left (by simp [enabled, Rule.alts, group, hm]),
    Doc.eval_tag, ite_eq_left (by simp [enabled, Rule.alts, group, hm])]
  simp only [Doc.eval_map, Doc.eval_seq, eval_jsxTagRight (src := src), eval_importRequired (src := src) (by decide : TokenKind.slash ≠ .eof),
    eval_jsxToken (src := src) (by decide : TokenKind.greater ≠ .eof), bindReply_assoc, bindReply_pure,
    jsxOpenEnd, jsxToken]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsxTag with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = .greater <;> simp only [h, ↓reduceIte] <;> rfl

theorem jsxOpenEnd_committed : jsxOpenEnd src ctx pos ≠ .fail .miss := by
  unfold jsxOpenEnd
  split
  · simp
  split
  · simp
  cases h : typeCloseRequired src ctx pos .slash with
  | fail why => cases why <;> first | exact False.elim (import_required_noMiss h) | simp [markReply, bindReply]
  | hit slash p tr =>
    rw [import_bind_hit]
    unfold jsxTagRight
    split
    · simp [markReply, bindReply, prependReply]
    split <;> simp [markReply, bindReply, prependReply]

theorem run_incremental_jsx_opening_element (d : Nat) (on : extra .jsx_opening_element = true) :
    Read.run (incremental extra) src (d + 1) .jsx_opening_element ctx pos =
      if ctx.mode = .tsx then
        bindReply (jsxFront src ctx (Read.run (incremental extra) src d) pos) (jsxFinishHead src ctx)
      else .fail .miss := by
  rw [Read.incremental_step (body := jsxOpeningElement) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos jsxOpeningElement = _
  rw [jsxOpeningElement, Doc.eval_importMap, Doc.eval_seq, jsxOpeningHead, Doc.eval_tag]
  by_cases hm : ctx.mode = .tsx
  case neg => simp [enabled, Rule.alts, group, hm, bindReply]
  rw [ite_eq_left (by simp [enabled, Rule.alts, group, hm]), ite_eq_left hm]
  simp only [Doc.eval_seq, Read.eval_jsxStart (src := src), eval_jsxToken (src := src) (by decide : TokenKind.less ≠ .eof), Doc.eval_ref,
    Doc.eval_cut, open_end hm, import_cut_stable _ _ jsxOpenEnd_committed,
    bindReply_assoc, bindReply_pure]
  unfold jsxFront jsxFinishHead
  congr 3
  funext left p
  congr 1
  funext tag q
  rw [← eval_jsxTypeArgs (src := src) (r := .jsx_opening_element)]

def jsxOnlySelf : Reply Node → Reply Node
  | .fail why => .fail why
  | .hit n p tr => if n.kind == .jsxSelfClosingElement then .hit n p tr else .fail .miss

theorem run_incremental_jsx_self_closing_element (d : Nat)
    (on : extra .jsx_self_closing_element = true) :
    Read.run (incremental extra) src (d + 1) .jsx_self_closing_element ctx pos =
      if ctx.mode = .tsx then
        markReply .jsx_self_closing_element "tag" pos
          (jsxOnlySelf (Read.run (incremental extra) src d .jsx_opening_element ctx pos))
      else .fail .miss := by
  rw [Read.incremental_step (body := jsxSelfClosingElement) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos jsxSelfClosingElement = _
  rw [jsxSelfClosingElement, Doc.eval_tag]
  by_cases hm : ctx.mode = .tsx
  case neg => simp [enabled, Rule.alts, group, hm]
  rw [ite_eq_left (by simp [enabled, Rule.alts, group, hm]), ite_eq_left hm, Doc.eval, Doc.eval_ref]
  cases Read.run (incremental extra) src d .jsx_opening_element ctx pos <;> rfl

end Spec.TypeScript.Full
