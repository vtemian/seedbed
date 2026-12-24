import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ArrayItemsRun

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos start fuel : Nat}
  {element : Nat → Reply Node} {items : Items Node} {extra : Rule → Bool}

def arrayBindingFinish (src : Read.Input) (ctx : Context) (start : Nat) (items : Items Node) :
    Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes items.span.stop .normal with
  | .error e => .fail (.lexical e)
  | .ok right =>
    if right.kind = .rightBracket then
      .hit (Node.inContext ctx ⟨start, right.span.stop⟩ .arrayBindingPattern (.many items .nil))
        right.span.stop {tokens := [right]}
    else .fail (.syntaxError items.span.stop)

theorem arrayBindingFinish_committed :
    arrayBindingFinish src ctx start items ≠ .fail .miss := by
  unfold arrayBindingFinish
  split
  · simp
  split <;> simp

def arrayBindingTail (src : Read.Input) (ctx : Context) (start : Nat) (items : Items Node)
    (element : Nat → Reply Node) (fuel : Nat) : Reply Node :=
  bindReply (arrayItemsRest src ctx.mode items element fuel)
    (fun done _ => arrayBindingFinish src ctx start done)

theorem arrayBindingTail_committed :
    arrayBindingTail src ctx start items element fuel ≠ .fail .miss := by
  unfold arrayBindingTail
  cases h : arrayItemsRest src ctx.mode items element fuel with
  | fail why =>
    cases why <;> simp [bindReply]
    exact arrayItemsRest_committed h
  | hit done stop tr =>
    cases hf : arrayBindingFinish src ctx start done with
    | fail why =>
      cases why <;> simp [bindReply, hf]
      exact arrayBindingFinish_committed hf
    | hit => simp [bindReply, hf]

theorem bind_prepend {α β : Type} (first : Derivation) (a : Reply α)
    (f : α → Nat → Reply β) :
    bindReply (prependReply first a) f = prependReply first (bindReply a f) := by
  cases a with
  | fail => rfl
  | hit v q rest =>
    cases h : f v q <;> simp [bindReply, prependReply, h, Derivation.append]

theorem arrayBindingTail_succ (progress : ArrayProgress src element)
    (valid : items.span.stop ≤ src.bytes.length) (fuel : Nat) :
    arrayBindingTail src ctx start items element (fuel + 1) =
      match arrayEntryReply src ctx.mode (element items.span.stop) with
      | .fail .miss => arrayBindingFinish src ctx start items
      | .fail why => .fail why
      | .hit (v, flag) q first => prependReply first
          (arrayBindingTail src ctx start (pushArray items v q (flag.getD true)) element fuel) := by
  rw [arrayBindingTail, arrayItemsRest_succ progress valid]
  cases arrayEntryReply src ctx.mode (element items.span.stop) with
  | fail why =>
    cases why
    case miss => exact bindReply_pure items items.span.stop (fun done _ =>
      arrayBindingFinish src ctx start done)
    all_goals rfl
  | hit pair q first =>
    cases pair
    exact bind_prepend ..

def arrayBindingReply (src : Read.Input) (ctx : Context) (pos : Nat)
    (element : Nat → Reply Node) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok left =>
    if left.kind = .leftBracket then
      markReply .array_binding_pattern "brackets" pos
        (prependReply {tokens := [left]}
          (arrayBindingTail src ctx left.span.start (emptyArrayItems left.span.stop)
            element (src.bytes.length - left.span.stop + 1)))
    else .fail .miss

private theorem eval_arrayClose :
    Doc.eval (owner := .array_binding_pattern) src.entry src.bytes call ctx pos (.cut (tok .rightBracket)) =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok right =>
        if right.kind = .rightBracket then .hit right right.span.stop {tokens := [right]}
        else .fail (.syntaxError pos) := by
  rw [Doc.eval_cut, tok, Doc.eval]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t => by_cases hk : t.kind = .rightBracket <;> simp [hk, cutReply]

theorem eval_arrayBindingPattern :
    Doc.eval src.entry src.bytes call ctx pos arrayBindingPattern =
      arrayBindingReply src ctx pos (call .binding_element (ctx.enter .allowIn)) := by
  have active : enabled .array_binding_pattern ⟨"brackets", by decide⟩ ctx = true := rfl
  rw [arrayBindingPattern, Doc.eval_tag, ite_eq_left active, Doc.eval_mapWithContext,
    Form.delimited, Doc.eval, Doc.eval, tok, Doc.eval, arrayBindingReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok left =>
    by_cases hk : left.kind = .leftBracket
    · have he : left.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
      rw [Doc.eval, Doc.eval_cut, Doc.eval_within, eval_arrayItems (src := src)]
      simp only [Context.enter_mode, Doc.eval_ref, arrayBindingTail]
      cases hi : arrayItemsRest src ctx.mode (emptyArrayItems left.span.stop)
          (call .binding_element (ctx.enter .allowIn)) (src.bytes.length - left.span.stop + 1) with
      | fail why =>
        cases why
        case miss => exact False.elim (arrayItemsRest_committed hi)
        all_goals rfl
      | hit done next body =>
        simp only [cutReply, eval_arrayClose (src := src), bindReply, arrayBindingFinish, arrayItemsRest_span hi]
        cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes next .normal with
        | error => rfl
        | ok right =>
          by_cases ht : right.kind = .rightBracket <;> simp only [ht, ↓reduceIte] <;> rfl
    · simp [hk, markReply]

theorem run_incremental_array_binding_pattern (d : Nat)
    (he : extra .array_binding_pattern = true) :
    Read.run (incremental extra) src (d + 1) .array_binding_pattern ctx pos =
      arrayBindingReply src ctx pos
        (Read.run (incremental extra) src d .binding_element (ctx.enter .allowIn)) := by
  rw [Read.incremental_step (body := arrayBindingPattern) he rfl (by decide), Read.eval]
  exact eval_arrayBindingPattern (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
