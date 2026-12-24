import Proofs.TypeScript.Parser.Choice
import Proofs.TypeScript.Parser.Cut

namespace seedbed_typescript.parser.statement

open Spec.TypeScript Spec.TypeScript.Initial

def conditionalReply (src : Source) (ctx : Context) (depth pos : Nat) : Reply Node :=
  let call := run grammar src depth
  bindReply (eval (owner := .statement) src call ctx pos (tok .kwIf)) fun kw p =>
  bindReply (cutReply p (eval (owner := .statement) src call ctx p (tok .leftParen))) fun _ q =>
  bindReply (cutReply q (call .expression ctx q)) fun condition u =>
  bindReply (cutReply u (eval (owner := .statement) src call ctx u (tok .rightParen))) fun _ v =>
  bindReply (cutReply v (call .statement ctx v)) fun body stop =>
  .hit (.mk ⟨kw.span.start, body.span.stop⟩ (.ifStatement condition body none)) stop {}

def expressionStatementReply (src : Source) (ctx : Context) (depth pos : Nat) : Reply Node :=
  let call := run grammar src depth
  bindReply (call .expression ctx pos) fun value p =>
  bindReply (cutReply p (eval (owner := .statement) src call ctx p (tok .semicolon))) fun semi stop =>
  .hit (.mk ⟨value.span.start, semi.span.stop⟩ (.expressionStatement value)) stop {}

theorem run_statement (src : Source) (ctx : Context) (depth pos : Nat) :
    run grammar src (depth + 1) .statement ctx pos =
      choiceReply (markReply .statement "variable" pos (run grammar src depth .variable_statement ctx pos))
        (choiceReply (markReply .statement "if" pos (conditionalReply src ctx depth pos))
          (markReply .statement "expression" pos (expressionStatementReply src ctx depth pos))) := by
  change eval (owner := .statement) src (run grammar src depth) ctx pos
    (.choice (.tag ⟨"variable", by decide⟩ (.ref .variable_statement))
      (.choice
        (.tag ⟨"if", by decide⟩
          (.map (fun (kw, _, condition, _, body) =>
            Node.mk ⟨kw.span.start, body.span.stop⟩ (.ifStatement condition body none))
            (tok .kwIf ⋄ .cut (tok .leftParen) ⋄ .cut (.ref .expression) ⋄
              .cut (tok .rightParen) ⋄ .cut (.ref .statement))))
        (.tag ⟨"expression", by decide⟩
          (.map (fun (value, semi) =>
            Node.mk ⟨value.span.start, semi.span.stop⟩ (.expressionStatement value))
            (.ref .expression ⋄ .cut (tok .semicolon)))))) = _
  simp only [eval_choice, eval_tag, eval_map, eval_seq, eval_cut, eval_ref, bindReply_assoc,
    bindReply_pure]
  rfl

end seedbed_typescript.parser.statement
