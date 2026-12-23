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

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop d : Nat}
  {extra : Rule → Bool} {v : Node} {tr : Derivation}

theorem incremental_decorator_progress
    (hit : run (incremental extra) src d .decorator ctx pos = .hit v stop tr) :
    pos < stop ∧ stop ≤ src.length := by
  have valid : pos ≤ src.length := by
    cases d with
    | zero => cases hit
    | succ d =>
      cases on : extra .decorator with
      | false => rw [run, incremental_pending rfl on] at hit; simp at hit
      | true =>
        rw [run, incremental_step (body := decorator) on rfl] at hit
        change eval src (run (incremental extra) src d) ctx pos decorator = _ at hit
        obtain ⟨_, _, hm, _⟩ := eval_tag_hit.mp hit
        obtain ⟨⟨_, _⟩, hp, _⟩ := eval_mapWithContext_hit.mp hm
        obtain ⟨_, _, _, ha, _, _⟩ := eval_seq_hit.mp hp
        obtain ⟨hs, _, _, _⟩ := normalToken_hit ha
        have bounds := (scan_valid hs).1.1.bounds
        exact Nat.le_trans bounds.1 bounds.2
  exact incremental_progress (r := .decorator) rfl valid hit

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
    eval src call ctx pos decoratorList =
      markReply .decorator_list "decorators" pos
        (decoratorListReply src (call .decorator ctx) pos) := by
  rw [decoratorList, eval_tag, ite_eq_left (by rfl)]
  simp only [eval_map, eval_seq, eval_ref, eval_here, eval_many, bindReply_assoc,
    bindReply_pure, decoratorListReply]
  cases call .decorator ctx pos with
  | fail => rfl
  | hit first q tr =>
    simp only [bindReply, decoratorRest]
    cases gather (call .decorator ctx) q (src.length - q + 1) <;>
      simp [prependReply, Derivation.append]

theorem run_incremental_decorator_list (d : Nat) (on : extra .decorator_list = true) :
    run (incremental extra) src (d + 1) .decorator_list ctx pos =
      markReply .decorator_list "decorators" pos (decoratorListReply src
        (run (incremental extra) src d .decorator ctx) pos) := by
  rw [run, incremental_step (body := decoratorList) on rfl]
  exact eval_decoratorList (call := run (incremental extra) src d)

end Spec.TypeScript.Full
