import Spec.TypeScript.Full.ReadCombinators
import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.Read

open Initial

variable {src : Input} {ctx : Context} {pos : Nat}

theorem run_named_bindings (d : Nat) :
    Read.run grammar src (d + 1) .named_bindings ctx pos =
      choiceReply
        (markReply .named_bindings "namespace" pos (Read.run grammar src d .namespace_import ctx pos))
        (markReply .named_bindings "named" pos (Read.run grammar src d .named_imports ctx pos)) := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos namedBindings = _
  rw [namedBindings, Doc.eval_choice, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref,
    Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref]

theorem run_export_clause (d : Nat) :
    Read.run grammar src (d + 1) .export_clause ctx pos =
      choiceReply
        (markReply .export_clause "named" pos (Read.run grammar src d .named_exports ctx pos))
        (markReply .export_clause "namespace" pos (Read.run grammar src d .namespace_export ctx pos)) := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos exportClause = _
  rw [exportClause, Doc.eval_choice, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref,
    Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref]

end Spec.TypeScript.Full.Read
