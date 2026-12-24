import Spec.TypeScript.Full.JsxAttributeRun

namespace Spec.TypeScript.Full

open Initial

def jsxDotsAhead (src : Source) (ctx : Context) (p : Nat) : Bool :=
  match scan src p .normal ctx.mode with
  | .error _ => false
  | .ok t => t.kind == .ellipsis

def jsxLeft (src : Source) (ctx : Context) (p : Nat) (child : Bool) : Reply Token :=
  let goal := if child then .jsxChild else ctx.flags.jsxEntry.goal
  bindReply (jsxToken src ctx p goal .leftBrace) fun left q =>
    if goal == .jsxChild && jsxDotsAhead src ctx q != child then .fail .miss else .hit left q {}

def jsxBoxNode (ctx : Context) (start stop : Nat) (dots value : Option Node) : Node :=
  .inContext ctx ⟨start, stop⟩ .jsxExpression (.optional dots (.optional value .nil))

def jsxBoxClose (src : Source) (ctx : Context) (p : Nat) (build : Nat → Node) : Reply Node :=
  bindReply (typeCloseRequired src ctx p .rightBrace) fun right q =>
    .hit (build right.span.stop) q {}

def jsxInner (call : Call Value) (ctx : Context) (p : Nat) : Reply Node :=
  call .expression (ctx.enter (.jsx .expression)) p

def jsxSpreadRead (src : Source) (ctx : Context) (call : Call Value) (p : Nat) : Reply Node :=
  recoverExpression src (ctx.enter (.jsx .expression)) p (jsxInner call ctx p)

def jsxContainerRead (src : Source) (ctx : Context) (call : Call Value) (start p : Nat) :
    Reply Node :=
  bindReply (optReply p (jsxInner call ctx p)) fun value q =>
    jsxBoxClose src ctx q (fun stop => jsxBoxNode ctx start stop none value)

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}
  {r : Rule}

theorem eval_jsxSpreadOperand :
    eval (owner := r) src call ctx pos jsxSpreadOperand = jsxSpreadRead src ctx call pos := by
  rw [jsxSpreadOperand, eval_within, eval_choice, eval_ref, missingExpression_result]
  rfl

theorem jsxSpreadRead_committed : jsxSpreadRead src ctx call pos ≠ .fail .miss :=
  jsxRecovery_committed _

theorem jsxOpt_uncut {α : Type} (a : Reply α) (p : Nat) :
    cutReply p (optReply p a) = optReply p a := import_cut_stable _ _ (jsxOpt_committed a)

private theorem negativeSpread :
    eval (owner := .jsx_expression) src call ctx pos
      (.negative (.map Prod.snd (.seq
        (.guard (fun ctx _ => ctx.flags.jsxEntry.goal == .jsxChild) .context) (tok .ellipsis)))) =
      if ctx.flags.jsxEntry.goal == .jsxChild && jsxDotsAhead src ctx pos then .fail .miss
      else .hit () pos {} := by
  rw [eval_negative, eval, eval, eval, eval, tok, jsxDotsAhead]
  by_cases h : (ctx.flags.jsxEntry.goal == .jsxChild) = true
  case neg => simp [h, negativeReply]
  simp only [h, Bool.true_and, eval, ↓reduceIte]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases he : t.kind = .ellipsis
    · simp [he, negativeReply]
    · simp [he, negativeReply]

theorem eval_jsxContainerLeft :
    eval (owner := .jsx_expression) src call ctx pos
      (.map Prod.fst (.seq (jsxStart .leftBrace)
        (.negative (.map Prod.snd (.seq
          (.guard (fun ctx _ => ctx.flags.jsxEntry.goal == .jsxChild) .context) (tok .ellipsis)))))) =
      jsxLeft src ctx pos false := by
  rw [eval_map, eval_seq, eval_jsxStart, eval_jsxToken (by decide : TokenKind.leftBrace ≠ .eof),
    bindReply_assoc, jsxLeft]
  simp only [negativeSpread, Bool.false_eq_true, ↓reduceIte, Bool.bne_false]
  congr 1
  funext t q
  split <;> rfl

theorem eval_jsxSpreadLeft :
    eval (owner := .jsx_spread_child) src call ctx pos
      (.map Prod.fst (.seq (.tok .jsxChild .leftBrace) (.look (tok .ellipsis)))) =
      jsxLeft src ctx pos true := by
  rw [eval_map, eval_seq, eval_jsxToken (by decide : TokenKind.leftBrace ≠ .eof),
    bindReply_assoc, jsxLeft]
  simp only [↓reduceIte, eval_look, eval_importToken (by decide : TokenKind.ellipsis ≠ .eof)]
  congr 1
  funext t q
  rw [importToken, jsxDotsAhead]
  cases scan src q .normal ctx.mode with
  | error => rfl
  | ok d =>
    by_cases he : d.kind = .ellipsis
    · simp [he, lookReply, bindReply, Derivation.append]
    · simp [he, lookReply, Failure.speculate, bindReply]

theorem run_incremental_jsx_expression (d : Nat) (on : extra .jsx_expression = true) :
    run (incremental extra) src (d + 1) .jsx_expression ctx pos =
      if ctx.mode = .tsx then
        markReply .jsx_expression "container" pos (bindReply (jsxLeft src ctx pos false)
          fun left p => jsxContainerRead src ctx (run (incremental extra) src d) left.span.start p)
      else .fail .miss := by
  rw [run, incremental_step (body := jsxExpression) on rfl]
  change eval src (run (incremental extra) src d) ctx pos jsxExpression = _
  rw [jsxExpression, eval_tag]
  by_cases hm : ctx.mode = .tsx
  case neg => simp [enabled, Rule.alts, group, hm]
  rw [ite_eq_left (by simp [enabled, Rule.alts, group, hm]), ite_eq_left hm]
  rw [eval_importMap, Form.delimited, eval_map, eval_seq, eval_jsxContainerLeft]
  simp only [eval_seq, eval_cut,
    eval_opt, eval_within, eval_ref, jsxOpt_uncut, eval_importRequired
      (by decide : TokenKind.rightBrace ≠ .eof), import_cut_required, bindReply_assoc, bindReply_pure]
  rfl

end Spec.TypeScript.Full
