import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.JsxOpeningRun
import Spec.TypeScript.Full.JsxListRun

namespace Spec.TypeScript.Full

open Initial

def jsxJoined (src : Source) (ctx : Context) (head : Node) (ending : JsxTail)
    (stop : Nat) : Reply Node :=
  match jsxPairIssue src ctx head ending with
  | none => .hit (Node.jsxPair ctx head ending) stop {}
  | some p => .fail (.syntaxError p)

def jsxAfterChildren (src : Source) (ctx : Context) (call : Call Value)
    (head : Node) (xs : Items Node) (q : Nat) : Reply Node :=
  let inner := ctx.enter (.jsx (.child (head.jsxName.jsxKey src)))
  bindReply (optReply q (call .jsx_closing_element inner q)) fun closing stop =>
    jsxJoined src ctx head (some (xs, closing)) stop

def jsxAfterOpen (src : Source) (ctx : Context) (call : Call Value)
    (head : Node) (p : Nat) : Reply Node :=
  if head.kind == .jsxSelfClosingElement then .hit head p {}
  else
    let inner := ctx.enter (.jsx (.child (head.jsxName.jsxKey src)))
    bindReply (call .jsx_children inner p) (jsxAfterChildren src ctx call head)

def jsxFragmentNode (ctx : Context) (head : Node) (xs : Items Node) (last : Node) : Node :=
  .inContext ctx ⟨head.span.start, last.span.stop⟩ .jsxFragment
    (.child head (.many xs (.child last .nil)))

def jsxFragmentFinish (ctx : Context) (call : Call Value) (pos : Nat)
    (head : Node) (xs : Items Node) (q : Nat) : Reply Node :=
  bindReply (optReply q (call .jsx_closing_fragment ctx q)) fun closing stop =>
    match closing with
    | none => .fail (.syntaxError pos)
    | some last => .hit (jsxFragmentNode ctx head xs last) stop {}

def jsxFragmentAfter (ctx : Context) (call : Call Value) (pos : Nat) (head : Node)
    (p : Nat) : Reply Node :=
  bindReply (call .jsx_children (ctx.enter (.jsx (.child []))) p)
    (jsxFragmentFinish ctx call pos head)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}
  {α β : Type} {r : Rule}

theorem jsxValidate (f : Context → α → Option Nat) (a : Body r α) (next : α → Nat → Reply β) :
    bindReply (Doc.eval src.entry src.bytes call ctx pos (.validate f a)) next =
      bindReply (Doc.eval src.entry src.bytes call ctx pos a) fun x q =>
        match f ctx x with
        | none => next x q
        | some p => .fail (.syntaxError p) := by
  rw [Doc.eval]
  cases Doc.eval src.entry src.bytes call ctx pos a with
  | fail => rfl
  | hit v q tr => cases h : f ctx v <;> simp [h, bindReply]

private theorem jsxScoped {scope : α → Scope} {a : Body r α} {b : Body r β} :
    Doc.eval src.entry src.bytes call ctx pos (.scopedSeq scope a b) =
      bindReply (Doc.eval src.entry src.bytes call ctx pos a) fun x q =>
        bindReply (Doc.eval src.entry src.bytes call (ctx.enter (scope x)) q b) fun y stop => .hit (x, y) stop {} := by
  rw [Doc.eval]
  cases Doc.eval src.entry src.bytes call ctx pos a with
  | fail => rfl
  | hit x q tr =>
    cases h : Doc.eval src.entry src.bytes call (ctx.enter (scope x)) q b <;> simp [h, bindReply, Derivation.append]

private theorem jsxPairTail (head : Node) :
    bindReply (Doc.eval src.entry src.bytes call (ctx.enter (jsxChildScope (src.bytes, head))) pos jsxElementTail)
      (jsxJoined src.bytes ctx head) = jsxAfterOpen src.bytes ctx call head pos := by
  rw [jsxElementTail_result (src := src), jsxAfterOpen]
  split
  · rw [bindReply_pure]; rfl
  simp only [Doc.eval_map, Doc.eval_seq, Doc.eval_ref, Doc.eval_opt, bindReply_assoc, bindReply_pure]
  rfl

theorem run_incremental_jsx_element (d : Nat) (on : extra .jsx_element = true) :
    Read.run (incremental extra) src (d + 1) .jsx_element ctx pos =
      if ctx.mode = .tsx then
        let read := Read.run (incremental extra) src d
        markReply .jsx_element "tag" pos
          (bindReply (read .jsx_opening_element ctx pos) (jsxAfterOpen src.bytes ctx read))
      else .fail .miss := by
  rw [Read.incremental_step (body := jsxElement) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos jsxElement = _
  rw [jsxElement, Doc.eval_tag]
  by_cases hm : ctx.mode = .tsx
  case neg => simp [enabled, Rule.alts, group, hm]
  rw [ite_eq_left (by simp [enabled, Rule.alts, group, hm]), ite_eq_left hm]
  simp only [Doc.eval_importMap, jsxValidate (src := src), jsxScoped (src := src), Doc.eval_seq, Doc.eval_source, Doc.eval_ref,
    bindReply_assoc, bindReply_pure]
  congr 2
  funext head q
  exact jsxPairTail (src := src) head

theorem run_incremental_jsx_fragment (d : Nat) (on : extra .jsx_fragment = true) :
    Read.run (incremental extra) src (d + 1) .jsx_fragment ctx pos =
      if ctx.mode = .tsx then
        let read := Read.run (incremental extra) src d
        markReply .jsx_fragment "fragment" pos
          (bindReply (read .jsx_opening_fragment ctx pos) (jsxFragmentAfter ctx read pos))
      else .fail .miss := by
  rw [Read.incremental_step (body := jsxFragment) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos jsxFragment = _
  rw [jsxFragment, Doc.eval_tag]
  by_cases hm : ctx.mode = .tsx
  case neg => simp [enabled, Rule.alts, group, hm]
  rw [ite_eq_left (by simp [enabled, Rule.alts, group, hm]), ite_eq_left hm]
  simp only [Doc.eval_importMap, jsxValidate, Doc.eval_seq, Doc.eval_here, Doc.eval_ref, Doc.eval_opt, Doc.eval_within,
    bindReply_assoc, bindReply_pure]
  congr 2
  funext head p
  congr 1
  funext xs q
  congr 1
  funext last stop
  cases last <;> rfl

end Spec.TypeScript.Full
