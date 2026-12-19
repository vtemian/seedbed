import Proofs.TypeScript.Parser.SequenceEval

namespace seedbed_typescript.parser.types

open Spec.TypeScript Spec.TypeScript.Initial

def typeParametersReply (src : Source) (ctx : Context) (depth pos : Nat) : Reply Initial.Delimited :=
  let call := run grammar src depth
  bindReply (eval (owner := .type_parameters) src call ctx pos (.tok .typeDelimiter .less)) fun l q =>
  bindReply (call .type_parameter ctx q) fun n r =>
  bindReply (optReply r (eval (owner := .type_parameters) src call ctx r (.tok .normal .comma)))
    fun comma stop =>
  bindReply (eval (owner := .type_parameters) src call ctx stop (.tok .typeDelimiter .greater))
    fun rr last =>
  .hit ⟨⟨l.span.start, rr.span.stop⟩, ⟨⟨l.span.stop, stop⟩, [n], comma.isSome⟩⟩ last {}

theorem run_type_parameters (src : Source) (ctx : Context) (depth pos : Nat) :
    run grammar src (depth + 1) .type_parameters ctx pos =
      markReply .type_parameters "list" pos (typeParametersReply src ctx depth pos) := by
  change eval (owner := .type_parameters) src (run grammar src depth) ctx pos
    (.tag ⟨"list", by decide⟩
      (.map (fun (l, n, comma, stop, rr) =>
        Initial.Delimited.mk ⟨l.span.start, rr.span.stop⟩ ⟨⟨l.span.stop, stop⟩, [n], comma.isSome⟩)
        (.tok .typeDelimiter .less ⋄ .ref .type_parameter ⋄ opt (tok .comma) ⋄ .here ⋄
          .tok .typeDelimiter .greater))) = _
  rw [eval_tag, ite_eq_left (by rfl)]
  simp only [eval_map, eval_seq, eval_ref, eval_opt, eval_here, bindReply_assoc, bindReply_pure]
  rfl

end seedbed_typescript.parser.types
