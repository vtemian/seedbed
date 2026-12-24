import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadGrowth
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.CommaCollect

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos start : Nat}
  {element : Nat → Reply Node} {items : Items Node} {extra : Rule → Bool}

theorem bindingPropertiesProgress {d : Nat} :
    ArrayProgress src (Read.run (incremental extra) src d .binding_property ctx) := by
  intro p v q first valid hit
  exact Read.incremental_progress (r := .binding_property) rfl valid hit

def objectBindingFinish (src : Read.Input) (ctx : Context) (start : Nat) (items : Items Node) :
    Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes items.span.stop .normal with
  | .error e => .fail (.lexical e)
  | .ok right =>
    if right.kind = .rightBrace then
      .hit (Node.inContext ctx ⟨start, right.span.stop⟩ .objectBindingPattern (.many items .nil))
        right.span.stop {tokens := [right]}
    else .fail (.syntaxError items.span.stop)

theorem objectBindingFinish_committed :
    objectBindingFinish src ctx start items ≠ .fail .miss := by
  unfold objectBindingFinish
  split
  · simp
  split <;> simp

def objectBindingTail (src : Read.Input) (ctx : Context) (start : Nat) (items : Items Node)
    (element : Nat → Reply Node) : Reply Node :=
  bindReply (commaItemsTail src ctx items element) (fun done _ =>
    objectBindingFinish src ctx start done)

theorem objectBindingTail_committed :
    objectBindingTail src ctx start items element ≠ .fail .miss := by
  unfold objectBindingTail
  cases h : commaItemsTail src ctx items element with
  | fail why =>
    cases why <;> simp [bindReply]
    exact commaItemsTail_committed h
  | hit done stop tr =>
    cases hf : objectBindingFinish src ctx start done with
    | fail why =>
      cases why <;> simp [bindReply, hf]
      exact objectBindingFinish_committed hf
    | hit => simp [bindReply, hf]

theorem objectBindingTail_succ (progress : ArrayProgress src element) :
    objectBindingTail src ctx start items element =
      match element items.span.stop with
      | .fail .miss => objectBindingFinish src ctx start items
      | .fail why => .fail why
      | .hit value q first =>
        match commaAfterReply src ctx items value q with
        | .fail why => .fail why
        | .hit next _ more => prependReply (first.append more)
            (if next.trailingComma then objectBindingTail src ctx start next element
              else objectBindingFinish src ctx start next) := by
  exact commaCollect_step progress.comma (objectBindingFinish src ctx start)

def objectBindingReply (src : Read.Input) (ctx : Context) (pos : Nat)
    (element : Nat → Reply Node) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok left =>
    if left.kind = .leftBrace then
      markReply .object_binding_pattern "braces" pos
        (prependReply {tokens := [left]}
          (objectBindingTail src ctx left.span.start (emptyArrayItems left.span.stop) element))
    else .fail .miss

private theorem eval_objectClose :
    Doc.eval (owner := .object_binding_pattern) src.entry src.bytes call ctx pos (.cut (tok .rightBrace)) =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok right =>
        if right.kind = .rightBrace then .hit right right.span.stop {tokens := [right]}
        else .fail (.syntaxError pos) := by
  rw [Doc.eval_cut, tok, Doc.eval]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t => by_cases hk : t.kind = .rightBrace <;> simp [hk, cutReply]

theorem eval_objectBindingPattern :
    Doc.eval src.entry src.bytes call ctx pos objectBindingPattern =
      objectBindingReply src ctx pos (call .binding_property (ctx.enter .allowIn)) := by
  have active : enabled .object_binding_pattern ⟨"braces", by decide⟩ ctx = true := rfl
  rw [objectBindingPattern, Doc.eval_tag, ite_eq_left active, Doc.eval_mapWithContext,
    Form.delimited, Doc.eval, Doc.eval, tok, Doc.eval, objectBindingReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok left =>
    by_cases hk : left.kind = .leftBrace
    · have he : left.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
      rw [Doc.eval, Doc.eval_cut, Doc.eval_within, eval_commaItemsTail (src := src) _ (Context.enter_mode ctx .allowIn)]
      simp only [Doc.eval_ref, objectBindingTail]
      cases hi : commaItemsTail src ctx (emptyArrayItems left.span.stop)
          (call .binding_property (ctx.enter .allowIn)) with
      | fail why =>
        cases why
        case miss => exact False.elim (commaItemsTail_committed hi)
        all_goals rfl
      | hit done next body =>
        simp only [cutReply, eval_objectClose (src := src), bindReply, objectBindingFinish, commaItemsTail_span hi]
        cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes next .normal with
        | error => rfl
        | ok right =>
          by_cases ht : right.kind = .rightBrace <;> simp only [ht, ↓reduceIte] <;> rfl
    · simp [hk, markReply]

theorem run_incremental_object_binding_pattern (d : Nat)
    (he : extra .object_binding_pattern = true) :
    Read.run (incremental extra) src (d + 1) .object_binding_pattern ctx pos =
      objectBindingReply src ctx pos
        (Read.run (incremental extra) src d .binding_property (ctx.enter .allowIn)) := by
  rw [Read.incremental_step (body := objectBindingPattern) he rfl (by decide), Read.eval]
  exact eval_objectBindingPattern (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
