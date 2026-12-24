import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.CommaCollect

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {ctx : Context} {pos : Nat} {call : Call Value}
  {element : Nat → Reply Node} {extra : Rule → Bool}

def propertyRead (src : Read.Input) (ctx : Context) (child : Nat → Reply Node) (pos : Nat) :
    Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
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
    Doc.eval src.entry src.bytes call ctx pos propertyStep = propertyRead src ctx (call .property ctx) pos := by
  rw [propertyStep, Doc.eval, Doc.eval, Doc.eval, Doc.eval, propertyRead]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases atSign : t.kind = .at
    · simp [atSign]
    · simp only [beq_iff_eq, ite_eq_right atSign, Doc.eval_ref]
      cases call .property ctx pos <;> rfl

theorem eval_propertyList :
    Doc.eval src.entry src.bytes call ctx pos propertyList = markReply .property_list "list" pos
      (commaCollect src ctx (emptyArrayItems pos) (propertyRead src ctx (call .property ctx))
        propertyDone) := by
  rw [propertyList, Doc.eval_tag, ite_eq_left (by rfl), eval_commaItemsTail (src := src) propertyStep rfl]
  simp only [eval_propertyStep (src := src), commaCollect]
  cases h : commaItemsTail src ctx (emptyArrayItems pos) (propertyRead src ctx (call .property ctx)) with
  | fail => rfl
  | hit done stop tr =>
    have span := commaItemsTail_span h
    simp [span, bindReply, propertyDone, Derivation.append]

theorem run_incremental_property_list (d : Nat) (on : extra .property_list = true) :
    Read.run (incremental extra) src (d + 1) .property_list ctx pos =
      markReply .property_list "list" pos (commaCollect src ctx (emptyArrayItems pos)
        (propertyRead src ctx (Read.run (incremental extra) src d .property ctx)) propertyDone) := by
  rw [Read.incremental_step (body := propertyList) on rfl (by decide), Read.eval]
  exact eval_propertyList (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
