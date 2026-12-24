import Spec.TypeScript.GraphReach
import Spec.TypeScript.GraphStable
import Spec.TypeScript.Full.FileElement

namespace Spec.TypeScript.Full

def elementRule : Rule → Bool
  | .file | .jsx_self_closing_element => false
  | r => (grammar r).isSome

open Lean in
private def routes : List (Nat × Nat) := by
  run_tac
    let start := Rule.statement_list_item
    let mut table : Array (Nat × Nat) := Array.replicate catalogue.1 (0, 0)
    let mut frontier := #[start]
    for depth in [:catalogue.1] do
      if frontier.isEmpty then break
      let mut next : Array Rule := #[]
      for r in frontier do
        let .ok info := Initial.Graph.describe grammar r | throwError "Invalid grammar"
        for e in info.edges do
          if let .ref s := e.target then
            if s != start && (table[s.ctorIdx]?.getD (0, 0)).2 == 0 then
              table := table.set! s.ctorIdx (r.ctorIdx, depth + 1)
              next := next.push s
      frontier := next
    Elab.Tactic.closeMainGoal `routes (toExpr table.toList)

private def parent (r : Rule) : Rule :=
  Rule.ofNat (routes[r.ctorIdx]?.getD (0, 0)).1

private def distance (r : Rule) : Nat :=
  (routes[r.ctorIdx]?.getD (0, 0)).2

private theorem parent_valid (r : Rule) :
    Initial.Graph.checkAt grammar .statement_list_item elementRule parent distance r = true := by
  cases r <;> decide +kernel

theorem element_closed : Initial.Graph.closed grammar elementRule = true := by decide +kernel

theorem element_reach (r : Rule) :
    Initial.Graph.Reach grammar .statement_list_item r ↔ elementRule r = true :=
  Initial.Graph.reach_iff element_closed rfl parent_valid

theorem element_count : (allRules.filter elementRule).length = 247 := by decide +kernel

theorem element_restrict (src : Source) (kind : FileKind) (pass : FilePass) (pos : Nat) :
    Initial.run (Initial.Graph.restrict grammar elementRule) src (ranks.fuel src) .statement_list_item
      (pass.context kind) pos = elementReply src kind pass pos := by
  unfold elementReply
  rw [Initial.Graph.run_restrict element_closed _ (show elementRule .statement_list_item = true from rfl)]

end Spec.TypeScript.Full
