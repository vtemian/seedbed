import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.JsxAttributeRun

namespace Spec.TypeScript.Full

open Initial

def jsxDotsAhead (src : Read.Input) (ctx : Context) (p : Nat) : Bool :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes p .normal with
  | .error _ => false
  | .ok t => t.kind == .ellipsis

def jsxLeft (src : Read.Input) (ctx : Context) (p : Nat) (child : Bool) : Reply Token :=
  let goal := if child then .jsxChild else ctx.flags.jsxEntry.goal
  bindReply (jsxToken src ctx p goal .leftBrace) fun left q =>
    if goal == .jsxChild && jsxDotsAhead src ctx q != child then .fail .miss else .hit left q {}

def jsxBoxNode (ctx : Context) (start stop : Nat) (dots value : Option Node) : Node :=
  .inContext ctx ⟨start, stop⟩ .jsxExpression (.optional dots (.optional value .nil))

def jsxBoxClose (src : Read.Input) (ctx : Context) (p : Nat) (build : Nat → Node) : Reply Node :=
  bindReply (typeCloseRequired src ctx p .rightBrace) fun right q =>
    .hit (build right.span.stop) q {}

def jsxInner (call : Call Value) (ctx : Context) (p : Nat) : Reply Node :=
  call .expression (ctx.enter (.jsx .expression)) p

def jsxSpreadRead (src : Read.Input) (ctx : Context) (call : Call Value) (p : Nat) : Reply Node :=
  recoverExpression src (ctx.enter (.jsx .expression)) p (jsxInner call ctx p)

def jsxContainerRead (src : Read.Input) (ctx : Context) (call : Call Value) (start p : Nat) :
    Reply Node :=
  bindReply (optReply p (jsxInner call ctx p)) fun value q =>
    jsxBoxClose src ctx q (fun stop => jsxBoxNode ctx start stop none value)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}
  {r : Rule}

theorem eval_jsxSpreadOperand :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos jsxSpreadOperand = jsxSpreadRead src ctx call pos := by
  rw [jsxSpreadOperand, Doc.eval_within, Doc.eval_choice, Doc.eval_ref, missingExpression_result]
  rfl

theorem jsxSpreadRead_committed : jsxSpreadRead src ctx call pos ≠ .fail .miss :=
  jsxRecovery_committed _

theorem jsxOpt_uncut {α : Type} (a : Reply α) (p : Nat) :
    cutReply p (optReply p a) = optReply p a := import_cut_stable _ _ (jsxOpt_committed a)

private theorem negativeSpread :
    Doc.eval (owner := .jsx_expression) src.entry src.bytes call ctx pos
      (.negative (.map Prod.snd (.seq
        (.guard (fun ctx _ => ctx.flags.jsxEntry.goal == .jsxChild) .context) (tok .ellipsis)))) =
      if ctx.flags.jsxEntry.goal == .jsxChild && jsxDotsAhead src ctx pos then .fail .miss
      else .hit () pos {} := by
  rw [Doc.eval_negative, Doc.eval, Doc.eval, Doc.eval, Doc.eval, tok, jsxDotsAhead]
  by_cases h : (ctx.flags.jsxEntry.goal == .jsxChild) = true
  case neg => simp [h, negativeReply]
  simp only [h, Bool.true_and, Doc.eval, ↓reduceIte]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases he : t.kind = .ellipsis
    · simp [he, negativeReply]
    · simp [he, negativeReply]

theorem eval_jsxContainerLeft :
    Doc.eval (owner := .jsx_expression) src.entry src.bytes call ctx pos
      (.map Prod.fst (.seq (jsxStart .leftBrace)
        (.negative (.map Prod.snd (.seq
          (.guard (fun ctx _ => ctx.flags.jsxEntry.goal == .jsxChild) .context) (tok .ellipsis)))))) =
      jsxLeft src ctx pos false := by
  rw [Doc.eval_map, Doc.eval_seq, Read.eval_jsxStart (src := src), eval_jsxToken (src := src) (by decide : TokenKind.leftBrace ≠ .eof),
    bindReply_assoc, jsxLeft]
  simp only [negativeSpread, Bool.false_eq_true, ↓reduceIte, Bool.bne_false]
  congr 1
  funext t q
  split <;> rfl

theorem eval_jsxSpreadLeft :
    Doc.eval (owner := .jsx_spread_child) src.entry src.bytes call ctx pos
      (.map Prod.fst (.seq (.tok .jsxChild .leftBrace) (.look (tok .ellipsis)))) =
      jsxLeft src ctx pos true := by
  rw [Doc.eval_map, Doc.eval_seq, eval_jsxToken (src := src) (by decide : TokenKind.leftBrace ≠ .eof),
    bindReply_assoc, jsxLeft]
  simp only [↓reduceIte, Doc.eval_look, eval_importToken (src := src) (by decide : TokenKind.ellipsis ≠ .eof)]
  congr 1
  funext t q
  rw [importToken, jsxDotsAhead]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal with
  | error => rfl
  | ok d =>
    by_cases he : d.kind = .ellipsis
    · simp [he, lookReply, bindReply, Derivation.append]
    · simp [he, lookReply, Failure.speculate, bindReply]

theorem run_incremental_jsx_expression (d : Nat) (on : extra .jsx_expression = true) :
    Read.run (incremental extra) src (d + 1) .jsx_expression ctx pos =
      if ctx.mode = .tsx then
        markReply .jsx_expression "container" pos (bindReply (jsxLeft src ctx pos false)
          fun left p => jsxContainerRead src ctx (Read.run (incremental extra) src d) left.span.start p)
      else .fail .miss := by
  rw [Read.incremental_step (body := jsxExpression) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos jsxExpression = _
  rw [jsxExpression, Doc.eval_tag]
  by_cases hm : ctx.mode = .tsx
  case neg => simp [enabled, Rule.alts, group, hm]
  rw [ite_eq_left (by simp [enabled, Rule.alts, group, hm]), ite_eq_left hm]
  rw [Doc.eval_importMap, Form.delimited, Doc.eval_map, Doc.eval_seq, eval_jsxContainerLeft (src := src)]
  simp only [Doc.eval_seq, Doc.eval_cut,
    Doc.eval_opt, Doc.eval_within, Doc.eval_ref, jsxOpt_uncut, eval_importRequired (src := src)
      (by decide : TokenKind.rightBrace ≠ .eof), import_cut_required, bindReply_assoc, bindReply_pure]
  rfl

end Spec.TypeScript.Full
