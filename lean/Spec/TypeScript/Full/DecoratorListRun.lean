import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadGrowth
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.Full.DecoratorEval
import Spec.TypeScript.Full.IncrementalGrowth

namespace Spec.TypeScript.Full

open Initial

def decoratorRest (read : Nat → Reply Node) (start pos : Nat) (values : List Node)
    (fuel : Nat) : Reply (Items Node) :=
  match gather read pos fuel with
  | .fail why => .fail why
  | .hit rest stop tr => .hit ⟨⟨start, stop⟩, values ++ rest, false⟩ stop tr

def decoratorListReply (src : Source) (read : Nat → Reply Node) (pos : Nat) :
    Reply (Items Node) :=
  match read pos with
  | .fail why => .fail why
  | .hit first q tr => prependReply tr (decoratorRest read pos q [first] (src.length - q + 1))

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop d : Nat}
  {extra : Rule → Bool} {v : Node} {tr : Derivation}

theorem incremental_decorator_progress
    (hit : Read.run (incremental extra) src d .decorator ctx pos = .hit v stop tr) :
    pos < stop ∧ stop ≤ src.bytes.length := by
  have valid : pos ≤ src.bytes.length := by
    cases d with
    | zero => cases hit
    | succ d =>
      cases on : extra .decorator with
      | false => rw [Read.incremental_pending rfl on] at hit; simp at hit
      | true =>
        rw [Read.incremental_step (body := decorator) on rfl (by decide), Read.eval] at hit
        change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos decorator = _ at hit
        obtain ⟨_, _, hm, _⟩ := Doc.eval_tag_hit.mp hit
        obtain ⟨⟨_, _⟩, hp, _⟩ := Doc.eval_mapWithContext_hit.mp hm
        obtain ⟨_, _, _, ha, _, _⟩ := Doc.eval_seq_hit.mp hp
        obtain ⟨hs, _, _, _⟩ := Read.normalToken_hit ha
        have bounds := (Read.scan_valid (src := src) hs).1.1.bounds
        exact Nat.le_trans bounds.1 bounds.2
  exact Read.incremental_progress (r := .decorator) rfl valid hit

theorem decoratorRest_succ (read : Nat → Reply Node) (start pos : Nat) (values : List Node)
    (fuel : Nat) (progress : ∀ {v q tr}, read pos = .hit v q tr → pos < q) :
    decoratorRest read start pos values (fuel + 1) =
      match read pos with
      | .fail .miss => .hit ⟨⟨start, pos⟩, values, false⟩ pos {}
      | .fail why => .fail why
      | .hit v q tr => prependReply tr (decoratorRest read start q (values ++ [v]) fuel) := by
  rw [decoratorRest, gather]
  cases h : read pos with
  | fail why => cases why <;> simp
  | hit v q tr =>
    simp only [ite_eq_right (Nat.not_le_of_lt (progress h)), decoratorRest]
    cases gather read q fuel <;> simp [prependReply]

theorem eval_decoratorList :
    Doc.eval src.entry src.bytes call ctx pos decoratorList =
      markReply .decorator_list "decorators" pos
        (decoratorListReply src (call .decorator ctx) pos) := by
  rw [decoratorList, Doc.eval_tag, ite_eq_left (by rfl)]
  simp only [Doc.eval_map, Doc.eval_seq, Doc.eval_ref, Doc.eval_here, Doc.eval_many, bindReply_assoc,
    bindReply_pure, decoratorListReply]
  cases call .decorator ctx pos with
  | fail => rfl
  | hit first q tr =>
    simp only [bindReply, decoratorRest]
    cases gather (call .decorator ctx) q (src.bytes.length - q + 1) <;>
      simp [prependReply, Derivation.append]

theorem run_incremental_decorator_list (d : Nat) (on : extra .decorator_list = true) :
    Read.run (incremental extra) src (d + 1) .decorator_list ctx pos =
      markReply .decorator_list "decorators" pos (decoratorListReply src
        (Read.run (incremental extra) src d .decorator ctx) pos) := by
  rw [Read.incremental_step (body := decoratorList) on rfl (by decide), Read.eval]
  exact eval_decoratorList (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
