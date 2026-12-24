import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ImportBodyRun

namespace Spec.TypeScript.Full

open Initial

def typeOfImportReply (src : Read.Input) (ctx : Context) (pos : Nat)
    (read : Nat → Reply Node) : Reply Node :=
  markReply .import_type "typeof" pos
    (bindReply (importWord src ctx pos .kwTypeof) fun kw p =>
      bindReply (read p) fun body stop =>
        .hit (Node.typeOfImport kw.span.start body) stop {})

def importTypeReply (src : Read.Input) (ctx : Context) (pos : Nat)
    (read : Nat → Reply Node) : Reply Node :=
  choiceReply (markReply .import_type "plain" pos (read pos))
    (typeOfImportReply src ctx pos read)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem eval_importType :
    Doc.eval src.entry src.bytes call ctx pos importType = importTypeReply src ctx pos (call .import_type_body ctx) := by
  rw [importType, Doc.eval_choice, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref, Doc.eval_tag, ite_eq_left (by rfl)]
  simp only [Doc.eval_map, Doc.eval_seq, Doc.eval_ref, eval_importWord (src := src) (k := .kwTypeof) (by decide),
    bindReply_assoc, bindReply_pure, importTypeReply, typeOfImportReply]

theorem run_incremental_import_type (d : Nat) (on : extra .import_type = true) :
    Read.run (incremental extra) src (d + 1) .import_type ctx pos =
      importTypeReply src ctx pos (Read.run (incremental extra) src d .import_type_body ctx) := by
  rw [Read.incremental_step (body := importType) on rfl (by decide), Read.eval]
  exact eval_importType (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
