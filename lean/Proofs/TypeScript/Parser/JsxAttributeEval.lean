import Proofs.TypeScript.Parser.SequenceEval

namespace seedbed_typescript.parser.jsx

open Spec.TypeScript Spec.TypeScript.Initial

def attributeReply (src : Source) (ctx : Context) (depth pos : Nat) : Reply Node :=
  let call := run grammar src depth
  bindReply (eval (owner := .jsx_attribute) src call ctx pos (Initial.propertyName .jsxTag))
    fun name p =>
  bindReply (eval (owner := .jsx_attribute) src call ctx p (.tok .jsxTag .equal)) fun _ q =>
  bindReply (eval (owner := .jsx_attribute) src call ctx q (.tok .jsxTag .leftBrace)) fun l u =>
  bindReply (call .expression ctx u) fun e v =>
  bindReply (eval (owner := .jsx_attribute) src call ctx v (.tok .normal .rightBrace)) fun r stop =>
  let value := Node.mk ⟨l.span.start, r.span.stop⟩ (.jsxExpression e)
  .hit (.mk ⟨name.span.start, r.span.stop⟩ (.jsxAttribute name value)) stop {}

theorem run_attribute (src : Source) (ctx : Context) (depth pos : Nat) :
    run grammar src (depth + 1) .jsx_attribute ctx pos =
      if ctx.mode = .tsx then
        markReply .jsx_attribute "expression" pos (attributeReply src ctx depth pos)
      else .fail .miss := by
  change eval (owner := .jsx_attribute) src (run grammar src depth) ctx pos
    (.tag ⟨"expression", by decide⟩
      (.map (fun (name, _, l, e, r) =>
        let value := Node.mk ⟨l.span.start, r.span.stop⟩ (.jsxExpression e)
        Node.mk ⟨name.span.start, r.span.stop⟩ (.jsxAttribute name value))
        (Initial.propertyName .jsxTag ⋄ .tok .jsxTag .equal ⋄ .tok .jsxTag .leftBrace ⋄
          .ref .expression ⋄ tok .rightBrace))) = _
  rw [eval_tag]
  simp only [eval_map, eval_seq, eval_ref, bindReply_assoc, bindReply_pure]
  rcases ctx with ⟨mode, _⟩
  cases mode <;> rfl

end seedbed_typescript.parser.jsx
