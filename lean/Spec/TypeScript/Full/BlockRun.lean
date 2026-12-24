import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.StatementListRun
import Spec.TypeScript.Full.ImportTokenRun

namespace Spec.TypeScript.Full

open Initial

def blockPeek (src : Read.Input) (ctx : Context) (pos : Nat) : Reply Token :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t => .hit t pos {}

def blockFollowing (src : Read.Input) (ctx : Context) (pos : Nat) : Reply Token :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .equal then .fail (.syntaxError t.span.start)
    else .hit t pos {}

def blockNode (ctx : Context) (start stop : Nat) (items : Items Node) (multi : Bool) : Node :=
  Node.inContext ctx ⟨start, stop⟩ .block (.many items (.flag multi .nil))

def blockClose (src : Read.Input) (ctx : Context) (start : Nat) (multi : Bool)
    (items : Items Node) (pos : Nat) : Reply Node :=
  bindReply (typeCloseRequired src ctx pos .rightBrace) fun right p =>
    bindReply (blockFollowing src ctx p) fun _ q =>
      .hit (blockNode ctx start right.span.stop items multi) q {}

def blockReply (src : Read.Input) (ctx : Context) (pos : Nat)
    (read : Nat → Reply (Items Node)) : Reply Node :=
  markReply .block "braces" pos
    (bindReply (importToken src ctx pos .leftBrace) fun left p =>
      bindReply (blockPeek src ctx p) fun next q =>
        bindReply (cutReply p (read q)) (blockClose src ctx left.span.start next.precedingLineBreak))

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos start : Nat}
  {extra : Rule → Bool}

private theorem eval_blockPeek :
    Doc.eval (owner := .block) src.entry src.bytes call ctx pos (.peek .normal) = blockPeek src ctx pos := by
  rw [Doc.eval, blockPeek]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal <;> rfl

private theorem eval_blockFollowing :
    Doc.eval (owner := .block) src.entry src.bytes call ctx pos
      (.validate (fun _ t => if t.kind == .equal then some t.span.start else none) (.peek .normal)) =
        blockFollowing src ctx pos := by
  rw [Doc.eval, eval_blockPeek (src := src), blockPeek, blockFollowing]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t => by_cases h : t.kind = .equal <;> simp [h]

private theorem cut_blockPeek : cutReply start (blockPeek src ctx pos) = blockPeek src ctx pos := by
  unfold blockPeek
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal <;> rfl

theorem run_incremental_block (d : Nat) (on : extra .block = true) :
    Read.run (incremental extra) src (d + 1) .block ctx pos =
      blockReply src ctx pos (Read.run (incremental extra) src d .statement_list ctx) := by
  rw [Read.incremental_step (body := block) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos block = _
  rw [block, Doc.eval_tag, ite_eq_left (by rfl)]
  simp only [Doc.eval_importMap, Form.delimited, Doc.eval_map, Doc.eval_seq, Doc.eval_cut, Doc.eval_ref,
    eval_importToken (src := src) (by decide : TokenKind.leftBrace ≠ .eof),
    eval_importRequired (src := src) (by decide : TokenKind.rightBrace ≠ .eof),
    eval_blockFollowing (src := src), eval_blockPeek (src := src), import_cut_bind, import_cut_hit, cut_blockPeek,
    import_cut_required, bindReply_assoc, bindReply_pure, blockReply, Enclosed.span]
  rfl

end Spec.TypeScript.Full
