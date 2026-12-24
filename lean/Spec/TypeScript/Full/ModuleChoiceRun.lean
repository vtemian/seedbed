import Spec.TypeScript.Combinators
import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {ctx : Context} {pos : Nat}

theorem run_named_bindings (d : Nat) :
    run grammar src (d + 1) .named_bindings ctx pos =
      choiceReply
        (markReply .named_bindings "namespace" pos (run grammar src d .namespace_import ctx pos))
        (markReply .named_bindings "named" pos (run grammar src d .named_imports ctx pos)) := by
  change eval src (run grammar src d) ctx pos namedBindings = _
  rw [namedBindings, eval_choice, eval_tag, ite_eq_left (by rfl), eval_ref,
    eval_tag, ite_eq_left (by rfl), eval_ref]

theorem run_export_clause (d : Nat) :
    run grammar src (d + 1) .export_clause ctx pos =
      choiceReply
        (markReply .export_clause "named" pos (run grammar src d .named_exports ctx pos))
        (markReply .export_clause "namespace" pos (run grammar src d .namespace_export ctx pos)) := by
  change eval src (run grammar src d) ctx pos exportClause = _
  rw [exportClause, eval_choice, eval_tag, ite_eq_left (by rfl), eval_ref,
    eval_tag, ite_eq_left (by rfl), eval_ref]

end Spec.TypeScript.Full
