import Proofs.TypeScript.Parser.Gather

namespace seedbed_typescript.parser.file

open Spec.TypeScript Spec.TypeScript.Initial

def elements (pos : Nat) (vs : List Node) (stop : Nat) : Initial.Items Node :=
  ⟨⟨pos, stop⟩, vs, false⟩

theorem run_elements (src : Source) (ctx : Context) (depth pos : Nat) :
    run grammar src (depth + 1) .file ctx pos =
      markReply .file "elements" pos (gatherReply (elements pos) []
        (gather (run grammar src depth .statement ctx) pos (src.length - pos + 1))) := by
  change eval (owner := .file) src (run grammar src depth) ctx pos
    (.tag ⟨"elements", by decide⟩
      (.map (fun (start, vs, stop) => elements start vs stop)
        (.here ⋄ .many (.ref .statement) ⋄ .here))) = _
  rw [eval_tag, ite_eq_left (by rfl)]
  simp only [eval_map, eval_seq, eval_many, eval_ref, eval_here, bindReply_assoc, bindReply_pure]
  rfl

end seedbed_typescript.parser.file
