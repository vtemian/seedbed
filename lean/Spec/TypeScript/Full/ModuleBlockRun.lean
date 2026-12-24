import Spec.TypeScript.Full.BlockRun

namespace Spec.TypeScript.Full

open Initial

def moduleBlockNode (ctx : Context) (start stop : Nat) (items : Items Node) : Node :=
  Node.inContext ctx ⟨start, stop⟩ .moduleBlock (.many items .nil)

def moduleBlockClose (src : Source) (ctx : Context) (start : Nat)
    (items : Items Node) (pos : Nat) : Reply Node :=
  bindReply (typeCloseRequired src ctx pos .rightBrace) fun right p =>
    .hit (moduleBlockNode ctx start right.span.stop items) p {}

def moduleBlockReply (src : Source) (ctx : Context) (pos : Nat)
    (read : Nat → Reply (Items Node)) : Reply Node :=
  markReply .module_block "braces" pos
    (bindReply (importToken src ctx pos .leftBrace) fun left p =>
      bindReply (cutReply p (read p)) (moduleBlockClose src ctx left.span.start))

theorem run_incremental_module_block {src : Source} {ctx : Context} {pos : Nat}
    {extra : Rule → Bool} (d : Nat) (on : extra .module_block = true) :
    run (incremental extra) src (d + 1) .module_block ctx pos =
      moduleBlockReply src ctx pos (run (incremental extra) src d .statement_list ctx) := by
  rw [run, incremental_step (body := moduleBlock) on rfl]
  change eval src (run (incremental extra) src d) ctx pos moduleBlock = _
  rw [moduleBlock, eval_tag, ite_eq_left (by rfl)]
  simp only [eval_importMap, Form.delimited, eval_map, eval_seq, eval_cut, eval_ref,
    eval_importToken (by decide : TokenKind.leftBrace ≠ .eof),
    eval_importRequired (by decide : TokenKind.rightBrace ≠ .eof),
    import_cut_bind, import_cut_hit, import_cut_required, bindReply_assoc,
    bindReply_pure, moduleBlockReply, moduleBlockClose, Enclosed.span, moduleBlockNode]

end Spec.TypeScript.Full
