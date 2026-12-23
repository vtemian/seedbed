import Spec.TypeScript.Full.StatementStartRun
import Spec.TypeScript.Full.PunctuationEval
import Spec.TypeScript.Full.DecoratorListRun
import Spec.TypeScript.Full.DriverRun

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

theorem incremental_statement_item_bound
    (ready : run (incremental driverRules) src d .statement_list_item ctx pos ≠ .fail .exhausted)
    (clean : ∀ e, run (incremental driverRules) src d .statement_list_item ctx pos ≠ .fail (.lexical e)) :
    pos ≤ src.length := by
  cases hs : scan src pos .normal ctx.mode with
  | ok t =>
    have bounds := (scan_valid hs).1.1.bounds
    exact Nat.le_trans bounds.1 bounds.2
  | error e =>
    specialize clean e
    cases d with
    | zero => exact False.elim (ready rfl)
    | succ d =>
      have allowed : statementAllowed src ctx pos = true := by simp [statementAllowed, modifierPair, hs]
      rw [run_incremental_statement_list_item _ rfl, ite_eq_left allowed] at ready clean
      cases d with
      | zero => exact False.elim (ready rfl)
      | succ d =>
        rw [run_incremental_statement _ rfl] at ready clean
        cases d with
        | zero => exact False.elim (ready rfl)
        | succ d =>
          have empty : run (incremental driverRules) src (d + 1) .empty_statement ctx pos =
              .fail (.lexical e) := by
            have eq : run (incremental driverRules) src (d + 1) .empty_statement =
                run grammar src (d + 1) .empty_statement := incremental_available rfl
            rw [eq, run_empty_statement, hs]
            rfl
          apply False.elim
          apply clean
          dsimp only
          rw [empty]
          rfl

theorem statementItem_progress {v : Node} {stop : Nat} {tr : Derivation}
    (hit : run (incremental driverRules) src d .statement_list_item ctx pos = .hit v stop tr) :
    pos < stop ∧ stop ≤ src.length :=
  incremental_progress (r := .statement_list_item) rfl
    (incremental_statement_item_bound (ctx := ctx) (d := d)
      (by rw [hit]; simp) (by intro e; rw [hit]; simp)) hit

theorem run_incremental_statement_list (d : Nat) (on : extra .statement_list = true) :
    run (incremental extra) src (d + 1) .statement_list ctx pos =
      markReply .statement_list "items" pos
        (decoratorRest (run (incremental extra) src d .statement_list_item ctx)
          pos pos [] (src.length - pos + 1)) := by
  rw [run, incremental_step (body := statementList) on rfl]
  change eval src (run (incremental extra) src d) ctx pos statementList = _
  rw [statementList, eval_tag, ite_eq_left (by rfl)]
  simp only [eval_map, eval_seq, eval_ref, eval_here, eval_many, bindReply_assoc,
    bindReply_pure, decoratorRest]
  cases gather (run (incremental extra) src d .statement_list_item ctx) pos (src.length - pos + 1) <;>
    simp [bindReply, Derivation.append]

end Spec.TypeScript.Full
