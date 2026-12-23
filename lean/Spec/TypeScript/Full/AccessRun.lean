import Spec.TypeScript.Full.AccessMemberRun
import Spec.TypeScript.EvalScope

namespace Spec.TypeScript.Full

open Initial

def accessRest (src : Source) (ctx : Context) (site : AccessSite) (call : Call Value)
    (head : Node) (pos : Nat) : Nat → Reply Node
  | 0 => .fail .noProgress
  | fuel + 1 =>
    match accessStep src ctx site call pos with
    | .fail .miss => .hit head pos {}
    | .fail why => .fail why
    | .hit g q first =>
      if q ≤ pos then .fail .noProgress
      else prependReply first (accessRest src ctx site call (applyGroup ctx head g) q fuel)

def accessReply (src : Source) (ctx : Context) (site : AccessSite) (call : Call Value)
    (first : Reply Node) : Reply Node :=
  bindReply first (fun head q => accessRest src ctx site call head q (src.length - q + 1))

variable {src : Source} {call : Call Value} {ctx : Context} {pos q fuel : Nat} {extra : Rule → Bool}
  {site : AccessSite} {head : Node} {tr : Derivation} {first : Reply Node}

theorem access_remaining (bound : src.length - pos < fuel + 1) (step : pos < q)
    (hi : q ≤ src.length) : src.length - q < fuel :=
  Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le step hi) step)
    (Nat.le_of_lt_succ bound)

theorem accessRest_succ (fuel : Nat) :
    accessRest src ctx site call head pos (fuel + 1) =
      match accessStep src ctx site call pos with
      | .fail .miss => .hit head pos {}
      | .fail why => .fail why
      | .hit g q first =>
        if q ≤ pos then .fail .noProgress
        else prependReply first (accessRest src ctx site call (applyGroup ctx head g) q fuel) := by
  rw [accessRest]

theorem accessRest_committed : accessRest src ctx site call head pos fuel ≠ .fail .miss := by
  induction fuel generalizing pos head with
  | zero => simp [accessRest]
  | succ fuel ih =>
    rw [accessRest]
    cases accessStep src ctx site call pos with
    | fail why => cases why <;> simp
    | hit g p first =>
      dsimp only
      split
      · simp
      · cases h : accessRest src ctx site call (applyGroup ctx head g) p fuel with
        | hit => simp [prependReply]
        | fail why =>
          cases why <;> simp [prependReply]
          exact ih (head := applyGroup ctx head g) (pos := p) h

theorem accessReply_hit (hit : first = .hit head q tr) :
    accessReply src ctx site call first =
      prependReply tr (accessRest src ctx site call head q (src.length - q + 1)) := by
  simp only [accessReply, hit, bindReply]
  cases accessRest src ctx site call head q (src.length - q + 1) <;> rfl

theorem accessReply_fail {why : Failure} (miss : first = .fail why) :
    accessReply src ctx site call first = .fail why := by
  rw [accessReply, miss]
  rfl

private def accessFold {α : Type} (ctx : Context) (view : α → AccessGroup) (head : Node) :
    Reply (List α) → Reply Node
  | .fail why => .fail why
  | .hit xs p rest => .hit (xs.foldl (fun x a => applyGroup ctx x (view a)) head) p rest

private theorem access_gather {α : Type} (view : α → AccessGroup) (step : Nat → Reply α)
    (mapped : ∀ p, liftGroup view (step p) = accessStep src ctx site call p) :
    accessFold ctx view head (gather step pos fuel) = accessRest src ctx site call head pos fuel := by
  induction fuel generalizing pos head with
  | zero => rfl
  | succ fuel ih =>
    rw [gather, accessRest, ← mapped pos]
    cases step pos with
    | fail why => cases why <;> rfl
    | hit x p first =>
      by_cases le : p ≤ pos
      · simp only [liftGroup, ite_eq_left le, accessFold]
      · simp only [liftGroup, ite_eq_right le]
        rw [← ih]
        cases gather step p fuel <;> rfl

private theorem eval_accessFold {α : Type} {r : Rule} (start : Body r Node)
    (tail : Body r α) (view : α → AccessGroup)
    (mapped : ∀ p, liftGroup view (eval src call ctx p tail) = accessStep src ctx site call p) :
    eval src call ctx pos (.mapWithContext (fun c (base, xs) =>
      xs.foldl (fun x a => applyGroup c x (view a)) base) (.seq start (.many tail))) =
      accessReply src ctx site call (eval src call ctx pos start) := by
  rw [eval_mapWithContext, eval, accessReply]
  cases eval src call ctx pos start with
  | fail => rfl
  | hit base p first =>
    dsimp only [bindReply]
    rw [eval_many, ← access_gather view (fun t => eval src call ctx t tail) mapped]
    cases gather (fun t => eval src call ctx t tail) p (src.length - p + 1) <;> rfl

theorem run_incremental_member_expression (d : Nat) (on : extra .member_expression = true)
    (angles : extra .type_arguments_in_expression = true) (off : extra .type_argument = false) :
    run (incremental extra) src (d + 1) .member_expression ctx pos =
      accessReply src ctx .member (run (incremental extra) src d)
        (markReply .member_expression "primary" pos
          (run (incremental extra) src d .primary_expression ctx pos)) := by
  rw [run, incremental_step (body := memberExpression) on rfl]
  change eval src (run (incremental extra) src d) ctx pos memberExpression = _
  have eq := eval_accessFold (site := .member) (src := src) (ctx := ctx) (pos := pos)
    (call := run (incremental extra) src d) (r := .member_expression)
    (.tag ⟨"primary", by decide⟩ (.ref .primary_expression)) constructorSuffix Sum.inl
    (fun _ => eval_constructorSuffix angles off)
  rw [eval_tag, ite_eq_left (by rfl), eval_ref] at eq
  exact eq

theorem run_incremental_left_hand_side (d : Nat) (on : extra .left_hand_side = true)
    (angles : extra .type_arguments_in_expression = true) (off : extra .type_argument = false) :
    run (incremental extra) src (d + 1) .left_hand_side ctx pos =
      accessReply src ctx .left (run (incremental extra) src d)
        (eval src (run (incremental extra) src d) ctx pos leftHead) := by
  rw [run, incremental_step (body := leftHandSide) on rfl]
  change eval src (run (incremental extra) src d) ctx pos leftHandSide = _
  refine eval_accessFold leftHead accessGroup id ?_
  intro p
  rw [eval_accessGroup angles off]
  cases accessStep src ctx .left (run (incremental extra) src d) p <;> rfl

end Spec.TypeScript.Full
