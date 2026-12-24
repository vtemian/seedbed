import Proofs.TypeScript.Parser.SequenceEval

namespace seedbed_typescript.parser.types

open Spec.TypeScript Spec.TypeScript.Initial

def annotationReply (src : Source) (ctx : Context) (depth pos : Nat) : Reply Node :=
  bindReply (eval (owner := .annotation) src (run grammar src depth) ctx pos (.tok .normal .colon))
    fun _ q => run grammar src depth .type ctx q

theorem run_annotation (src : Source) (ctx : Context) (depth pos : Nat) :
    run grammar src (depth + 1) .annotation ctx pos =
      markReply .annotation "colon" pos (annotationReply src ctx depth pos) := by
  change eval (owner := .annotation) src (run grammar src depth) ctx pos
    (.tag ⟨"colon", by decide⟩ (.map Prod.snd (tok .colon ⋄ .ref .type))) = _
  have h (arg : Reply (Value .type)) : bindReply arg (fun x q => .hit x q {}) = arg := by
    cases arg <;> simp [bindReply, Derivation.append]
  rw [eval_tag, ite_eq_left (by rfl)]
  simp only [eval_map, eval_seq, eval_ref, bindReply_assoc, bindReply_pure, h]
  rfl

def parameterListReply (src : Source) (ctx : Context) (depth pos : Nat) : Reply Initial.Delimited :=
  let call := run grammar src depth
  bindReply (eval (owner := .parameter_list) src call ctx pos (.tok .normal .leftParen)) fun l q =>
  bindReply (eval (owner := .parameter_list) src call ctx q Initial.ident) fun name r =>
  bindReply (optReply r (call .annotation ctx r)) fun annot stop =>
  bindReply (eval (owner := .parameter_list) src call ctx stop (.tok .normal .rightParen))
    fun rr last =>
  .hit ⟨⟨l.span.start, rr.span.stop⟩,
    ⟨⟨l.span.stop, stop⟩, [.mk ⟨name.span.start, stop⟩ (.parameter name annot)], false⟩⟩ last {}

theorem run_parameter_list (src : Source) (ctx : Context) (depth pos : Nat) :
    run grammar src (depth + 1) .parameter_list ctx pos =
      markReply .parameter_list "parameters" pos (parameterListReply src ctx depth pos) := by
  change eval (owner := .parameter_list) src (run grammar src depth) ctx pos
    (.tag ⟨"parameters", by decide⟩
      (.map (fun (l, name, annot, stop, rr) =>
        Initial.Delimited.mk ⟨l.span.start, rr.span.stop⟩
          ⟨⟨l.span.stop, stop⟩, [.mk ⟨name.span.start, stop⟩ (.parameter name annot)], false⟩)
        (tok .leftParen ⋄ Initial.ident ⋄ opt (.ref .annotation) ⋄ .here ⋄ tok .rightParen))) = _
  rw [eval_tag, ite_eq_left (by rfl)]
  simp only [eval_map, eval_seq, eval_ref, eval_opt, eval_here, bindReply_assoc, bindReply_pure]
  rfl

end seedbed_typescript.parser.types
