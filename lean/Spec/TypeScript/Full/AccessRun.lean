import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.AccessMemberRun
import Spec.TypeScript.EvalScope

namespace Spec.TypeScript.Full

open Initial

def accessRest (src : Read.Input) (ctx : Context) (site : AccessSite) (call : Call Value)
    (head : Node) (pos : Nat) : Nat → Reply Node
  | 0 => .fail .noProgress
  | fuel + 1 =>
    match accessStep src ctx site call pos with
    | .fail .miss => .hit head pos {}
    | .fail why => .fail why
    | .hit g q first =>
      if q ≤ pos then .fail .noProgress
      else prependReply first (accessRest src ctx site call (applyGroup ctx head g) q fuel)

def accessReply (src : Read.Input) (ctx : Context) (site : AccessSite) (call : Call Value)
    (first : Reply Node) : Reply Node :=
  bindReply first (fun head q => accessRest src ctx site call head q (src.bytes.length - q + 1))

variable {src : Source} {call : Call Value} {ctx : Context} {pos q fuel : Nat} {extra : Rule → Bool}
  {site : AccessSite} {head : Node} {tr : Derivation} {first : Reply Node}

theorem access_remaining (bound : src.length - pos < fuel + 1) (step : pos < q)
    (hi : q ≤ src.length) : src.length - q < fuel :=
  Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le step hi) step)
    (Nat.le_of_lt_succ bound)

theorem accessRest_succ {src : Read.Input} (fuel : Nat) :
    accessRest src ctx site call head pos (fuel + 1) =
      match accessStep src ctx site call pos with
      | .fail .miss => .hit head pos {}
      | .fail why => .fail why
      | .hit g q first =>
        if q ≤ pos then .fail .noProgress
        else prependReply first (accessRest src ctx site call (applyGroup ctx head g) q fuel) := by
  rw [accessRest]

theorem accessRest_committed {src : Read.Input} : accessRest src ctx site call head pos fuel ≠ .fail .miss := by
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

theorem accessReply_hit {src : Read.Input} (hit : first = .hit head q tr) :
    accessReply src ctx site call first =
      prependReply tr (accessRest src ctx site call head q (src.bytes.length - q + 1)) := by
  simp only [accessReply, hit, bindReply]
  cases accessRest src ctx site call head q (src.bytes.length - q + 1) <;> rfl

theorem accessReply_fail {src : Read.Input} {why : Failure} (miss : first = .fail why) :
    accessReply src ctx site call first = .fail why := by
  rw [accessReply, miss]
  rfl

private def accessFold {α : Type} (ctx : Context) (view : α → AccessGroup) (head : Node) :
    Reply (List α) → Reply Node
  | .fail why => .fail why
  | .hit xs p rest => .hit (xs.foldl (fun x a => applyGroup ctx x (view a)) head) p rest

private theorem access_gather {src : Read.Input} {α : Type} (view : α → AccessGroup) (step : Nat → Reply α)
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

private theorem eval_accessFold {src : Read.Input} {α : Type} {r : Rule} (start : Body r Node)
    (tail : Body r α) (view : α → AccessGroup)
    (mapped : ∀ p, liftGroup view (Doc.eval src.entry src.bytes call ctx p tail) = accessStep src ctx site call p) :
    Doc.eval src.entry src.bytes call ctx pos (.mapWithContext (fun c (base, xs) =>
      xs.foldl (fun x a => applyGroup c x (view a)) base) (.seq start (.many tail))) =
      accessReply src ctx site call (Doc.eval src.entry src.bytes call ctx pos start) := by
  rw [Doc.eval_mapWithContext, Doc.eval, accessReply]
  cases Doc.eval src.entry src.bytes call ctx pos start with
  | fail => rfl
  | hit base p first =>
    dsimp only [bindReply]
    rw [Doc.eval_many, ← access_gather view (fun t => Doc.eval src.entry src.bytes call ctx t tail) mapped]
    cases gather (fun t => Doc.eval src.entry src.bytes call ctx t tail) p (src.bytes.length - p + 1) <;> rfl

theorem run_incremental_member_expression {src : Read.Input} (d : Nat) (on : extra .member_expression = true) :
    Read.run (incremental extra) src (d + 1) .member_expression ctx pos =
      accessReply src ctx .member (Read.run (incremental extra) src d)
        (markReply .member_expression "primary" pos
          (Read.run (incremental extra) src d .primary_expression ctx pos)) := by
  rw [Read.incremental_step (body := memberExpression) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos memberExpression = _
  have eq := eval_accessFold (src := src) (site := .member) (src := src) (ctx := ctx) (pos := pos)
    (call := Read.run (incremental extra) src d) (r := .member_expression)
    (.tag ⟨"primary", by decide⟩ (.ref .primary_expression)) constructorSuffix Sum.inl
    (fun _ => eval_constructorSuffix (src := src))
  rw [Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref] at eq
  exact eq

theorem run_incremental_left_hand_side {src : Read.Input} (d : Nat) (on : extra .left_hand_side = true) :
    Read.run (incremental extra) src (d + 1) .left_hand_side ctx pos =
      accessReply src ctx .left (Read.run (incremental extra) src d)
        (Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos leftHead) := by
  rw [Read.incremental_step (body := leftHandSide) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos leftHandSide = _
  refine eval_accessFold (src := src) leftHead accessGroup id ?_
  intro p
  rw [eval_accessGroup (src := src)]
  cases accessStep src ctx .left (Read.run (incremental extra) src d) p <;> rfl

end Spec.TypeScript.Full
