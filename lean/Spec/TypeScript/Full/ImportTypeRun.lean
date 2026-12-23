import Spec.TypeScript.Full.ImportBodyRun

namespace Spec.TypeScript.Full

open Initial

def typeOfImportReply (src : Source) (ctx : Context) (pos : Nat)
    (read : Nat → Reply Node) : Reply Node :=
  markReply .import_type "typeof" pos
    (bindReply (importWord src ctx pos .kwTypeof) fun kw p =>
      bindReply (read p) fun body stop =>
        .hit (Node.typeOfImport kw.span.start body) stop {})

def importTypeReply (src : Source) (ctx : Context) (pos : Nat)
    (read : Nat → Reply Node) : Reply Node :=
  choiceReply (markReply .import_type "plain" pos (read pos))
    (typeOfImportReply src ctx pos read)

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem eval_importType :
    eval src call ctx pos importType = importTypeReply src ctx pos (call .import_type_body ctx) := by
  rw [importType, eval_choice, eval_tag, ite_eq_left (by rfl), eval_ref, eval_tag, ite_eq_left (by rfl)]
  simp only [eval_map, eval_seq, eval_ref, eval_importWord (k := .kwTypeof) (by decide),
    bindReply_assoc, bindReply_pure, importTypeReply, typeOfImportReply]

theorem run_incremental_import_type (d : Nat) (on : extra .import_type = true) :
    run (incremental extra) src (d + 1) .import_type ctx pos =
      importTypeReply src ctx pos (run (incremental extra) src d .import_type_body ctx) := by
  rw [run, incremental_step (body := importType) on rfl]
  exact eval_importType (call := run (incremental extra) src d)

end Spec.TypeScript.Full
