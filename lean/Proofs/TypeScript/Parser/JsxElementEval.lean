import Proofs.TypeScript.Parser.JsxAttributes

namespace seedbed_typescript.parser.jsx

open Spec.TypeScript Spec.TypeScript.Initial

def elementReply (src : Source) (ctx : Context) (depth pos : Nat) : Reply Node :=
  let call := run grammar src depth
  bindReply (eval (owner := .jsx_self_closing_element) src call ctx pos (.tok .jsxTag .less))
    fun l p =>
  bindReply (eval (owner := .jsx_self_closing_element) src call ctx p
    (Initial.propertyName .jsxTag true)) fun tagName q =>
  bindReply (optReply q (call .type_arguments ctx q)) fun types afterTypes =>
  bindReply (attributesReply src ctx depth afterTypes) fun props u =>
  bindReply (eval (owner := .jsx_self_closing_element) src call ctx u (.tok .jsxTag .slash))
    fun _ v =>
  bindReply (eval (owner := .jsx_self_closing_element) src call ctx v (.tok .jsxTag .greater))
    fun r stop =>
  .hit (.mk ⟨l.span.start, r.span.stop⟩
    (.jsxSelfClosingElement tagName (types.map Initial.Delimited.items) props)) stop {}

theorem run_element (src : Source) (ctx : Context) (depth pos : Nat) :
    run grammar src (depth + 1) .jsx_self_closing_element ctx pos =
      if ctx.mode = .tsx then
        markReply .jsx_self_closing_element "tag" pos (elementReply src ctx depth pos)
      else .fail .miss := by
  change eval (owner := .jsx_self_closing_element) src (run grammar src depth) ctx pos
    (.tag ⟨"tag", by decide⟩
      (.map (fun (l, tagName, types, p, attrs, q, _, r) =>
        Node.mk ⟨l.span.start, r.span.stop⟩
          (.jsxSelfClosingElement tagName (types.map Initial.Delimited.items)
            (attributesNode p attrs q)))
        (.tok .jsxTag .less ⋄ Initial.propertyName .jsxTag true ⋄ opt (.ref .type_arguments) ⋄ .here ⋄
          .many (.ref .jsx_attribute) ⋄ .here ⋄ .tok .jsxTag .slash ⋄ .tok .jsxTag .greater))) = _
  rw [eval_tag]
  simp only [elementReply, attributesReply, gatherReply, eval_map, eval_seq, eval_ref, eval_opt,
    eval_here, eval_many, bindReply_assoc, bindReply_pure]
  rcases ctx with ⟨mode, _⟩
  cases mode <;> rfl

end seedbed_typescript.parser.jsx
