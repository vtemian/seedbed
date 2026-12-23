import Spec.TypeScript.Full.CommaCollect

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {ctx : Context} {pos : Nat} {call : Call Value}
  {element : Nat → Reply Node} {extra : Rule → Bool}

def propertyRead (src : Source) (ctx : Context) (child : Nat → Reply Node) (pos : Nat) :
    Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t => if t.kind = .at then .fail (.syntaxError t.span.start) else child pos

theorem propertyRead_progress (progress : ArrayProgress src element) :
    ArrayProgress src (propertyRead src ctx element) := by
  intro p v q tr valid hit
  unfold propertyRead at hit
  split at hit
  · contradiction
  split at hit
  · contradiction
  exact progress valid hit

def propertyDone (items : Items Node) : Reply (Items Node) := .hit items items.span.stop {}

theorem eval_propertyStep :
    eval src call ctx pos propertyStep = propertyRead src ctx (call .property ctx) pos := by
  rw [propertyStep, eval, eval, eval, eval, propertyRead]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases atSign : t.kind = .at
    · simp [atSign]
    · simp only [beq_iff_eq, ite_eq_right atSign, eval_ref]
      cases call .property ctx pos <;> rfl

theorem eval_propertyList :
    eval src call ctx pos propertyList = markReply .property_list "list" pos
      (commaCollect src ctx (emptyArrayItems pos) (propertyRead src ctx (call .property ctx))
        propertyDone) := by
  rw [propertyList, eval_tag, ite_eq_left (by rfl), eval_commaItemsTail propertyStep rfl]
  simp only [eval_propertyStep, commaCollect]
  cases h : commaItemsTail src ctx (emptyArrayItems pos) (propertyRead src ctx (call .property ctx)) with
  | fail => rfl
  | hit done stop tr =>
    have span := commaItemsTail_span h
    simp [span, bindReply, propertyDone, Derivation.append]

theorem run_incremental_property_list (d : Nat) (on : extra .property_list = true) :
    run (incremental extra) src (d + 1) .property_list ctx pos =
      markReply .property_list "list" pos (commaCollect src ctx (emptyArrayItems pos)
        (propertyRead src ctx (run (incremental extra) src d .property ctx)) propertyDone) := by
  rw [run, incremental_step (body := propertyList) on rfl]
  exact eval_propertyList (call := run (incremental extra) src d)

end Spec.TypeScript.Full
