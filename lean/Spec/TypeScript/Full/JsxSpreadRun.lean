import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.JsxContainerRun

namespace Spec.TypeScript.Full

open Initial

def jsxSpreadNode (ctx : Context) (start stop : Nat) (e : Node) : Node :=
  .inContext ctx ⟨start, stop⟩ .jsxSpreadAttribute (.child e .nil)

def jsxSpreadFinish (src : Read.Input) (ctx : Context) (call : Call Value) (start : Nat)
    (dots : Option Node) (pos : Nat) : Reply Node :=
  bindReply (jsxSpreadRead src ctx call pos) fun e q =>
    jsxBoxClose src ctx q fun stop =>
      match dots with
      | none => jsxSpreadNode ctx start stop e
      | some marker => jsxBoxNode ctx start stop (some marker) (some e)

def jsxSpreadHead (src : Read.Input) (ctx : Context) (call : Call Value)
    (child : Bool) (start pos : Nat) : Reply Node :=
  if child then
    bindReply (importToken src ctx pos .ellipsis) fun dots q =>
      jsxSpreadFinish src ctx call start (some (.inContext ctx dots.span .dotDotDotToken .nil)) q
  else
    bindReply (typeCloseRequired src ctx pos .ellipsis) fun _ q =>
      jsxSpreadFinish src ctx call start none q

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

private theorem dots_after_left {p : Nat} {t : Token} {tr : Derivation}
    (hit : jsxLeft src ctx pos true = .hit t p tr) :
    cutReply p (importToken src ctx p .ellipsis) = importToken src ctx p .ellipsis := by
  unfold jsxLeft at hit
  cases h : jsxToken src ctx pos .jsxChild .leftBrace with
  | fail => simp [h, bindReply] at hit
  | hit left q first =>
    simp only [↓reduceIte, h, bindReply, beq_self_eq_true, Bool.true_and] at hit
    unfold jsxDotsAhead at hit
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal with
    | error => simp [hs] at hit
    | ok word =>
      by_cases good : word.kind = .ellipsis
      · simp [hs, good] at hit
        obtain ⟨_, rfl, _⟩ := hit
        simp [importToken, hs, good, cutReply]
      · simp [hs, good] at hit

theorem run_incremental_jsx_spread_attribute (d : Nat) (on : extra .jsx_spread_attribute = true) :
    Read.run (incremental extra) src (d + 1) .jsx_spread_attribute ctx pos =
      if ctx.mode = .tsx then
        markReply .jsx_spread_attribute "spread" pos (bindReply (importToken src ctx pos .leftBrace)
          fun left p => jsxSpreadHead src ctx (Read.run (incremental extra) src d) false left.span.start p)
      else .fail .miss := by
  rw [Read.incremental_step (body := jsxSpreadAttribute) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos jsxSpreadAttribute = _
  rw [jsxSpreadAttribute, Doc.eval_tag]
  by_cases hm : ctx.mode = .tsx
  case neg => simp [enabled, Rule.alts, group, hm]
  rw [ite_eq_left (by simp [enabled, Rule.alts, group, hm]), ite_eq_left hm]
  simp only [Doc.eval_importMap, Form.delimited, Doc.eval_map, Doc.eval_seq, Doc.eval_cut, eval_jsxSpreadOperand (src := src),
    eval_importToken (src := src) (by decide : TokenKind.leftBrace ≠ .eof),
    eval_importRequired (src := src) (by decide : TokenKind.ellipsis ≠ .eof),
    eval_importRequired (src := src) (by decide : TokenKind.rightBrace ≠ .eof),
    import_cut_hit, import_cut_bind, import_cut_required,
    import_cut_stable _ _ jsxSpreadRead_committed, bindReply_assoc, bindReply_pure]
  rfl

theorem run_incremental_jsx_spread_child (d : Nat) (on : extra .jsx_spread_child = true) :
    Read.run (incremental extra) src (d + 1) .jsx_spread_child ctx pos =
      if ctx.mode = .tsx then
        markReply .jsx_spread_child "spread" pos (bindReply (jsxLeft src ctx pos true)
          fun left p => jsxSpreadHead src ctx (Read.run (incremental extra) src d) true left.span.start p)
      else .fail .miss := by
  rw [Read.incremental_step (body := jsxSpreadChild) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos jsxSpreadChild = _
  rw [jsxSpreadChild, Doc.eval_tag]
  by_cases hm : ctx.mode = .tsx
  case neg => simp [enabled, Rule.alts, group, hm]
  rw [ite_eq_left (by simp [enabled, Rule.alts, group, hm]), ite_eq_left hm]
  rw [Doc.eval_importMap, Form.delimited, Doc.eval_map, Doc.eval_seq, eval_jsxSpreadLeft (src := src)]
  simp only [Doc.eval_importMap, Doc.eval_seq, Doc.eval_cut,
    tokenNode, eval_jsxSpreadOperand (src := src), eval_importToken (src := src) (by decide : TokenKind.ellipsis ≠ .eof),
    eval_importRequired (src := src) (by decide : TokenKind.rightBrace ≠ .eof),
    import_cut_hit, import_cut_bind, import_cut_required,
    import_cut_stable _ _ jsxSpreadRead_committed, bindReply_assoc, bindReply_pure]
  cases h : jsxLeft src ctx pos true with
  | fail => rfl
  | hit => rw [import_bind_hit, dots_after_left h, import_bind_hit]; rfl

end Spec.TypeScript.Full
