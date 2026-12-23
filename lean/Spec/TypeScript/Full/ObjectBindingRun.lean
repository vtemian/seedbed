import Spec.TypeScript.Full.ArrayBindingRun
import Spec.TypeScript.Full.CommaItemsRun

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos start : Nat}
  {element : Nat → Reply Node} {items : Items Node} {extra : Rule → Bool}

theorem bindingPropertiesProgress {d : Nat} :
    ArrayProgress src (run (incremental extra) src d .binding_property ctx) := by
  intro p v q first valid hit
  exact incremental_progress (r := .binding_property) rfl valid hit

def objectBindingFinish (src : Source) (ctx : Context) (start : Nat) (items : Items Node) :
    Reply Node :=
  match scan src items.span.stop .normal ctx.mode with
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

def objectBindingTail (src : Source) (ctx : Context) (start : Nat) (items : Items Node)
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
  rw [objectBindingTail, commaItemsTail_succ progress]
  cases element items.span.stop with
  | fail why =>
    cases why
    case miss => exact bindReply_pure items items.span.stop (fun done _ =>
      objectBindingFinish src ctx start done)
    all_goals rfl
  | hit value q first =>
    dsimp only
    cases commaAfterReply src ctx items value q with
    | fail => rfl
    | hit next stop more =>
      dsimp only
      rw [bind_prepend]
      split
      · rfl
      · rw [bindReply_pure]

def objectBindingReply (src : Source) (ctx : Context) (pos : Nat)
    (element : Nat → Reply Node) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok left =>
    if left.kind = .leftBrace then
      markReply .object_binding_pattern "braces" pos
        (prependReply {tokens := [left]}
          (objectBindingTail src ctx left.span.start (emptyArrayItems left.span.stop) element))
    else .fail .miss

private theorem eval_objectClose :
    eval (owner := .object_binding_pattern) src call ctx pos (.cut (tok .rightBrace)) =
      match scan src pos .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok right =>
        if right.kind = .rightBrace then .hit right right.span.stop {tokens := [right]}
        else .fail (.syntaxError pos) := by
  rw [eval_cut, tok, eval]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t => by_cases hk : t.kind = .rightBrace <;> simp [hk, cutReply]

theorem eval_objectBindingPattern :
    eval src call ctx pos objectBindingPattern =
      objectBindingReply src ctx pos (call .binding_property (ctx.enter .allowIn)) := by
  have active : enabled .object_binding_pattern ⟨"braces", by decide⟩ ctx = true := rfl
  rw [objectBindingPattern, eval_tag, ite_eq_left active, eval_mapWithContext,
    Form.delimited, eval, eval, tok, eval, objectBindingReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok left =>
    by_cases hk : left.kind = .leftBrace
    · have he : left.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
      rw [eval, eval_cut, eval_within, eval_commaItemsTail _ (Context.enter_mode ctx .allowIn)]
      simp only [eval_ref, objectBindingTail]
      cases hi : commaItemsTail src ctx (emptyArrayItems left.span.stop)
          (call .binding_property (ctx.enter .allowIn)) with
      | fail why =>
        cases why
        case miss => exact False.elim (commaItemsTail_committed hi)
        all_goals rfl
      | hit done next body =>
        simp only [cutReply, eval_objectClose, bindReply, objectBindingFinish, commaItemsTail_span hi]
        cases scan src next .normal ctx.mode with
        | error => rfl
        | ok right =>
          by_cases ht : right.kind = .rightBrace <;> simp only [ht, ↓reduceIte] <;> rfl
    · simp [hk, markReply]

theorem run_incremental_object_binding_pattern (d : Nat)
    (he : extra .object_binding_pattern = true) :
    run (incremental extra) src (d + 1) .object_binding_pattern ctx pos =
      objectBindingReply src ctx pos
        (run (incremental extra) src d .binding_property (ctx.enter .allowIn)) := by
  rw [run, incremental_step (body := objectBindingPattern) he rfl]
  exact eval_objectBindingPattern (call := run (incremental extra) src d)

end Spec.TypeScript.Full
