import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.BlockRun

namespace Spec.TypeScript.Full

open Initial

def moduleBlockNode (ctx : Context) (start stop : Nat) (items : Items Node) : Node :=
  Node.inContext ctx ⟨start, stop⟩ .moduleBlock (.many items .nil)

def moduleBlockClose (src : Read.Input) (ctx : Context) (start : Nat)
    (items : Items Node) (pos : Nat) : Reply Node :=
  bindReply (typeCloseRequired src ctx pos .rightBrace) fun right p =>
    .hit (moduleBlockNode ctx start right.span.stop items) p {}

def moduleBlockReply (src : Read.Input) (ctx : Context) (pos : Nat)
    (read : Nat → Reply (Items Node)) : Reply Node :=
  markReply .module_block "braces" pos
    (bindReply (importToken src ctx pos .leftBrace) fun left p =>
      bindReply (cutReply p (read p)) (moduleBlockClose src ctx left.span.start))

theorem run_incremental_module_block {src : Read.Input} {ctx : Context} {pos : Nat}
    {extra : Rule → Bool} (d : Nat) (on : extra .module_block = true) :
    Read.run (incremental extra) src (d + 1) .module_block ctx pos =
      moduleBlockReply src ctx pos (Read.run (incremental extra) src d .statement_list ctx) := by
  rw [Read.incremental_step (body := moduleBlock) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos moduleBlock = _
  rw [moduleBlock, Doc.eval_tag, ite_eq_left (by rfl)]
  simp only [Doc.eval_importMap, Form.delimited, Doc.eval_map, Doc.eval_seq, Doc.eval_cut, Doc.eval_ref,
    eval_importToken (src := src) (by decide : TokenKind.leftBrace ≠ .eof),
    eval_importRequired (src := src) (by decide : TokenKind.rightBrace ≠ .eof),
    import_cut_required, bindReply_assoc,
    bindReply_pure, moduleBlockReply, Enclosed.span]
  rfl

end Spec.TypeScript.Full
