import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadGrowth
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadPunctuation
import Spec.TypeScript.Full.ReadStage
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.Full.StatementStartRun
import Spec.TypeScript.Full.PunctuationEval
import Spec.TypeScript.Full.DecoratorListRun
import Spec.TypeScript.Full.DriverRun

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

theorem incremental_statement_item_bound
    (ready : Read.run (incremental driverRules) src d .statement_list_item ctx pos ≠ .fail .exhausted)
    (clean : ∀ e, Read.run (incremental driverRules) src d .statement_list_item ctx pos ≠ .fail (.lexical e)) :
    pos ≤ src.bytes.length := by
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | ok t =>
    have bounds := (Read.scan_valid (src := src) hs).1.1.bounds
    exact Nat.le_trans bounds.1 bounds.2
  | error e =>
    specialize clean e
    cases d with
    | zero => exact False.elim (ready rfl)
    | succ d =>
      have allowed : statementAllowed src ctx pos = true := by simp [statementAllowed, Read.modifierPair, hs]
      rw [run_incremental_statement_list_item _ rfl, ite_eq_left allowed] at ready clean
      cases d with
      | zero => exact False.elim (ready rfl)
      | succ d =>
        rw [run_incremental_statement _ rfl] at ready clean
        cases d with
        | zero => exact False.elim (ready rfl)
        | succ d =>
          have empty : Read.run (incremental driverRules) src (d + 1) .empty_statement ctx pos =
              .fail (.lexical e) := by
            have eq : Read.run (incremental driverRules) src (d + 1) .empty_statement =
                Read.run grammar src (d + 1) .empty_statement := Read.incremental_available rfl
            rw [eq, Read.run_empty_statement, hs]
            rfl
          apply False.elim
          apply clean
          dsimp only
          rw [empty]
          rfl

theorem statementItem_progress {v : Node} {stop : Nat} {tr : Derivation}
    (hit : Read.run (incremental driverRules) src d .statement_list_item ctx pos = .hit v stop tr) :
    pos < stop ∧ stop ≤ src.bytes.length :=
  Read.incremental_progress (r := .statement_list_item) rfl
    (incremental_statement_item_bound (ctx := ctx) (d := d)
      (by rw [hit]; simp) (by intro e; rw [hit]; simp)) hit

theorem run_incremental_statement_list (d : Nat) (on : extra .statement_list = true) :
    Read.run (incremental extra) src (d + 1) .statement_list ctx pos =
      markReply .statement_list "items" pos
        (decoratorRest (Read.run (incremental extra) src d .statement_list_item ctx)
          pos pos [] (src.bytes.length - pos + 1)) := by
  rw [Read.incremental_step (body := statementList) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos statementList = _
  rw [statementList, Doc.eval_tag, ite_eq_left (by rfl)]
  simp only [Doc.eval_map, Doc.eval_seq, Doc.eval_ref, Doc.eval_here, Doc.eval_many, bindReply_assoc,
    bindReply_pure, decoratorRest]
  cases gather (Read.run (incremental extra) src d .statement_list_item ctx) pos (src.bytes.length - pos + 1) <;>
    simp [bindReply, Derivation.append]

end Spec.TypeScript.Full
