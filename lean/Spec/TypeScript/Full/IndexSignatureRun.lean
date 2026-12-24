import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.IndexLook
import Spec.TypeScript.Full.IndexParametersRun
import Spec.TypeScript.Full.SignatureTailRun

namespace Spec.TypeScript.Full

open Initial

def indexAnnotation (src : Read.Input) (ctx : Context) (pos : Nat)
    (call : Call Value) (ps : Delimited) : Reply Node :=
  bindReply (optReply pos (call .annotation ctx pos)) fun ty q =>
    signatureFinish src ctx q call (Node.indexSignature ctx ps ty)

def indexSignatureReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) :
    Reply Node :=
  if indexLook src ctx pos then
    markReply .index_signature "brackets" pos
      (bindReply (cutReply pos (call .index_parameters ctx pos)) fun ps q =>
        indexAnnotation src ctx q call ps)
  else .fail .miss

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem eval_indexSignature :
    Doc.eval src.entry src.bytes call ctx pos indexSignature = indexSignatureReply src ctx pos call := by
  rw [indexSignature, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_importMap, Doc.eval_seq, eval_indexAhead (src := src),
    indexSignatureReply]
  cases indexLook src ctx pos with
  | false => rfl
  | true =>
    simp only [↓reduceIte, Doc.eval_cut, Doc.eval_seq, eval_memberStop (src := src), Doc.eval_opt, Doc.eval_ref, import_cut_bind,
      import_cut_opt, cut_memberStopReply, bindReply_assoc, bindReply_pure, indexAnnotation,
      signatureFinish, show ∀ (α : Type) (a : α) (p q : Nat),
        cutReply p (.hit a q {}) = .hit a q {} from fun _ _ _ _ => rfl]

theorem run_incremental_index_signature (d : Nat) (on : extra .index_signature = true) :
    Read.run (incremental extra) src (d + 1) .index_signature ctx pos =
      indexSignatureReply src ctx pos (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := indexSignature) on rfl (by decide), Read.eval]
  exact eval_indexSignature (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
