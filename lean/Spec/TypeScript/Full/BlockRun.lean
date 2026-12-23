import Spec.TypeScript.Full.StatementListRun
import Spec.TypeScript.Full.ImportTokenRun

namespace Spec.TypeScript.Full

open Initial

def blockPeek (src : Source) (ctx : Context) (pos : Nat) : Reply Token :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t => .hit t pos {}

def blockFollowing (src : Source) (ctx : Context) (pos : Nat) : Reply Token :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .equal then .fail (.syntaxError t.span.start)
    else .hit t pos {}

def blockNode (ctx : Context) (start stop : Nat) (items : Items Node) (multi : Bool) : Node :=
  Node.inContext ctx ⟨start, stop⟩ .block (.many items (.flag multi .nil))

def blockClose (src : Source) (ctx : Context) (start : Nat) (multi : Bool)
    (items : Items Node) (pos : Nat) : Reply Node :=
  bindReply (typeCloseRequired src ctx pos .rightBrace) fun right p =>
    bindReply (blockFollowing src ctx p) fun _ q =>
      .hit (blockNode ctx start right.span.stop items multi) q {}

def blockReply (src : Source) (ctx : Context) (pos : Nat)
    (read : Nat → Reply (Items Node)) : Reply Node :=
  markReply .block "braces" pos
    (bindReply (importToken src ctx pos .leftBrace) fun left p =>
      bindReply (blockPeek src ctx p) fun next q =>
        bindReply (cutReply p (read q)) (blockClose src ctx left.span.start next.precedingLineBreak))

variable {src : Source} {call : Call Value} {ctx : Context} {pos start : Nat}
  {extra : Rule → Bool}

private theorem eval_blockPeek :
    eval (owner := .block) src call ctx pos (.peek .normal) = blockPeek src ctx pos := by
  rw [eval, blockPeek]
  cases scan src pos .normal ctx.mode <;> rfl

private theorem eval_blockFollowing :
    eval (owner := .block) src call ctx pos
      (.validate (fun _ t => if t.kind == .equal then some t.span.start else none) (.peek .normal)) =
        blockFollowing src ctx pos := by
  rw [eval, eval_blockPeek, blockPeek, blockFollowing]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t => by_cases h : t.kind = .equal <;> simp [h]

private theorem cut_blockPeek : cutReply start (blockPeek src ctx pos) = blockPeek src ctx pos := by
  unfold blockPeek
  cases scan src pos .normal ctx.mode <;> rfl

theorem run_incremental_block (d : Nat) (on : extra .block = true) :
    run (incremental extra) src (d + 1) .block ctx pos =
      blockReply src ctx pos (run (incremental extra) src d .statement_list ctx) := by
  rw [run, incremental_step (body := block) on rfl]
  change eval src (run (incremental extra) src d) ctx pos block = _
  rw [block, eval_tag, ite_eq_left (by rfl)]
  simp only [eval_importMap, Form.delimited, eval_map, eval_seq, eval_cut, eval_ref,
    eval_importToken (by decide : TokenKind.leftBrace ≠ .eof),
    eval_importRequired (by decide : TokenKind.rightBrace ≠ .eof),
    eval_blockFollowing, eval_blockPeek, import_cut_bind, import_cut_hit, cut_blockPeek,
    import_cut_required, bindReply_assoc, bindReply_pure, blockReply, blockClose, Enclosed.span,
    blockNode]

end Spec.TypeScript.Full
