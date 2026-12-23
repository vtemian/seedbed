import Spec.TypeScript.Full.IndexLook
import Spec.TypeScript.Full.IndexParametersRun
import Spec.TypeScript.Full.SignatureTailRun

namespace Spec.TypeScript.Full

open Initial

def indexAnnotation (src : Source) (ctx : Context) (pos : Nat)
    (call : Call Value) (ps : Delimited) : Reply Node :=
  bindReply (optReply pos (call .annotation ctx pos)) fun ty q =>
    signatureFinish src ctx q call (Node.indexSignature ctx ps ty)

def indexSignatureReply (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) :
    Reply Node :=
  if indexLook src ctx pos then
    markReply .index_signature "brackets" pos
      (bindReply (cutReply pos (call .index_parameters ctx pos)) fun ps q =>
        indexAnnotation src ctx q call ps)
  else .fail .miss

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem eval_indexSignature :
    eval src call ctx pos indexSignature = indexSignatureReply src ctx pos call := by
  rw [indexSignature, eval_tag, ite_eq_left (by rfl), eval_importMap, eval_seq, eval_indexAhead,
    indexSignatureReply]
  cases indexLook src ctx pos with
  | false => rfl
  | true =>
    simp only [↓reduceIte, eval_cut, eval_seq, eval_memberStop, eval_opt, eval_ref, import_cut_bind,
      import_cut_opt, cut_memberStopReply, bindReply_assoc, bindReply_pure, indexAnnotation,
      signatureFinish, show ∀ (α : Type) (a : α) (p q : Nat),
        cutReply p (.hit a q {}) = .hit a q {} from fun _ _ _ _ => rfl]

theorem run_incremental_index_signature (d : Nat) (on : extra .index_signature = true) :
    run (incremental extra) src (d + 1) .index_signature ctx pos =
      indexSignatureReply src ctx pos (run (incremental extra) src d) := by
  rw [run, incremental_step (body := indexSignature) on rfl]
  exact eval_indexSignature (call := run (incremental extra) src d)

end Spec.TypeScript.Full
