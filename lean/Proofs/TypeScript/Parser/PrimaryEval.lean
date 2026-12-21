import Proofs.TypeScript.Parser.Choice

namespace seedbed_typescript.parser.postfix

open Spec.TypeScript Spec.TypeScript.Initial

def groupReply (src : Source) (ctx : Context) (depth pos : Nat) : Reply Node :=
  let call := run grammar src depth
  bindReply (eval (owner := .primary_expression) src call ctx pos (.tok .normal .leftParen)) fun l q =>
  bindReply (call .expression ctx q) fun value p =>
  bindReply (eval (owner := .primary_expression) src call ctx p (.tok .normal .rightParen))
    fun r stop =>
  .hit (.mk ⟨l.span.start, r.span.stop⟩ (.parenthesizedExpression value)) stop {}

theorem run_primary (src : Source) (ctx : Context) (depth pos : Nat) :
    run grammar src (depth + 1) .primary_expression ctx pos =
      choiceReply (eval src (run grammar src depth) ctx pos Initial.primaryAtom)
        (choiceReply (markReply .primary_expression "group" pos (groupReply src ctx depth pos))
          (if ctx.mode = .tsx then markReply .primary_expression "jsx" pos
            (run grammar src depth .jsx_self_closing_element ctx pos) else .fail .miss)) := by
  change eval (owner := .primary_expression) src (run grammar src depth) ctx pos
    (.choice Initial.primaryAtom
      (.choice (.tag ⟨"group", by decide⟩
        (.map (fun (l, e, r) => Node.mk ⟨l.span.start, r.span.stop⟩ (.parenthesizedExpression e))
          (tok .leftParen ⋄ .ref .expression ⋄ tok .rightParen)))
        (.tag ⟨"jsx", by decide⟩ (.ref .jsx_self_closing_element)))) = _
  rw [eval_choice, eval_choice, eval_tag, ite_eq_left (by rfl), eval_tag]
  simp only [eval_map, eval_seq, eval_ref, bindReply_assoc, bindReply_pure]
  rcases ctx with ⟨mode, _⟩
  cases mode <;> rfl

end seedbed_typescript.parser.postfix
