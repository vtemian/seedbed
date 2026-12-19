import Proofs.TypeScript.Parser.Cut

namespace seedbed_typescript.parser.expression

open Spec.TypeScript Spec.TypeScript.Initial

def arrowReply (src : Source) (ctx : Context) (depth pos : Nat) : Reply Node :=
  let call := run grammar src depth
  bindReply (eval src call ctx pos Initial.arrowHead) fun x q =>
  bindReply (cutReply q (call .concise_body ctx q)) fun body stop =>
  .hit (.mk ⟨x.1.span.start, body.span.stop⟩
    (.arrowFunction x.1.items x.2.1.items (.mk x.2.2.span .equalsGreaterThanToken) body)) stop {}

theorem run_arrow (src : Source) (ctx : Context) (depth pos : Nat) :
    run grammar src (depth + 1) .arrow_function ctx pos =
      markReply .arrow_function "generic" pos (arrowReply src ctx depth pos) := by
  change eval (owner := .arrow_function) src (run grammar src depth) ctx pos
    (.tag ⟨"generic", by decide⟩
      (.map (fun ((ts, params, t), body) =>
        Node.mk ⟨ts.span.start, body.span.stop⟩
          (.arrowFunction ts.items params.items (.mk t.span .equalsGreaterThanToken) body))
        (Initial.arrowHead ⋄ .cut (.ref .concise_body)))) = _
  rw [eval_tag, ite_eq_left (by rfl)]
  simp only [eval_map, eval_seq, eval_cut, eval_ref, bindReply_assoc, bindReply_pure]
  rfl

end seedbed_typescript.parser.expression
