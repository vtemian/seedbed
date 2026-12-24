import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ArrayEntryRun

namespace Spec.TypeScript.Full

open Initial

theorem prependReply_append {α : Type} (a b : Derivation) (answer : Reply α) :
    prependReply a (prependReply b answer) = prependReply (a.append b) answer := by
  cases answer <;> simp [prependReply, Derivation.append]

def emptyArrayItems (pos : Nat) : Items Node := ⟨⟨pos, pos⟩, [], false⟩

def pushArray (items : Items Node) (v : Node) (stop : Nat) (trailing : Bool) : Items Node :=
  ⟨⟨items.span.start, stop⟩, items.values ++ [v], trailing⟩

private def extendArray (items : Items Node) (xs : List ArrayPart) (stop : Nat) : Items Node :=
  let trailing := match xs.getLast? with
    | none => items.trailingComma
    | some (_, flag) => flag.getD true
  ⟨⟨items.span.start, stop⟩, items.values ++ xs.map Prod.fst, trailing⟩

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop fuel : Nat}
  {tr : Derivation} {mode : Mode} {element : Nat → Reply Node} {items done : Items Node}

private theorem extendArray_cons (q : Nat) {v : Node} {flag : Option Bool} {xs : List ArrayPart} :
    extendArray items ((v, flag) :: xs) stop =
      extendArray (pushArray items v q (flag.getD true)) xs stop := by
  cases h : xs.getLast? <;> simp [extendArray, pushArray, List.getLast?_cons, h]

def arrayItemsRest (src : Read.Input) (mode : Mode) (items : Items Node)
    (element : Nat → Reply Node) (fuel : Nat) : Reply (Items Node) :=
  match gather (fun q => arrayEntryReply src mode (element q)) items.span.stop fuel with
  | .fail why => .fail why
  | .hit xs last tr => .hit (extendArray items xs last) last tr

theorem arrayItemsRest_span (hit : arrayItemsRest src mode items element fuel = .hit done stop tr) :
    done.span = ⟨items.span.start, stop⟩ := by
  unfold arrayItemsRest at hit
  split at hit
  · contradiction
  · cases hit
    rfl

theorem gather_committed {α : Type} {step : Nat → Reply α} :
    gather step pos fuel ≠ .fail .miss := by
  induction fuel generalizing pos with
  | zero => simp [gather]
  | succ fuel ih =>
    rw [gather]
    cases step pos with
    | fail why => cases why <;> simp
    | hit x q first =>
      dsimp only
      split
      · simp
      · cases hg : gather step q fuel with
        | hit => simp
        | fail why =>
          cases why <;> simp
          exact ih (pos := q) hg

theorem arrayItemsRest_committed : arrayItemsRest src mode items element fuel ≠ .fail .miss := by
  unfold arrayItemsRest
  cases hg : gather (fun q => arrayEntryReply src mode (element q)) items.span.stop fuel with
  | fail why =>
    cases why <;> simp
    exact gather_committed hg
  | hit => simp

theorem arrayItemsRest_succ (progress : ArrayProgress src element)
    (valid : items.span.stop ≤ src.bytes.length) (fuel : Nat) :
    arrayItemsRest src mode items element (fuel + 1) =
      match arrayEntryReply src mode (element items.span.stop) with
      | .fail .miss => .hit items items.span.stop {}
      | .fail why => .fail why
      | .hit (v, flag) q first => prependReply first
          (arrayItemsRest src mode (pushArray items v q (flag.getD true)) element fuel) := by
  rw [arrayItemsRest, gather]
  cases hs : arrayEntryReply src mode (element items.span.stop) with
  | fail why => cases why <;> simp [extendArray]
  | hit entry q first =>
    obtain ⟨v, flag⟩ := entry
    have lt := (arrayEntry_progress progress valid hs).1
    have cursor : (pushArray items v q (flag.getD true)).span.stop = q := rfl
    simp only [ite_eq_right (Nat.not_le_of_lt lt), arrayItemsRest, cursor]
    cases gather (fun p => arrayEntryReply src mode (element p)) q fuel with
    | fail => rfl
    | hit xs last rest => simp only [extendArray_cons q, prependReply]

theorem eval_arrayItems {r : Rule} (item : Body r Node) :
    Doc.eval src.entry src.bytes call ctx pos (arrayItems item) =
      arrayItemsRest src ctx.mode (emptyArrayItems pos) (fun q => Doc.eval src.entry src.bytes call ctx q item)
        (src.bytes.length - pos + 1) := by
  have step : (fun q => Doc.eval src.entry src.bytes call ctx q (arrayEntry item)) =
      (fun q => arrayEntryReply src ctx.mode (Doc.eval src.entry src.bytes call ctx q item)) := by
    funext q
    rw [eval_arrayEntry (src := src)]
  rw [arrayItems, Doc.eval, Doc.eval, Doc.eval_here]
  dsimp only
  rw [Doc.eval, Doc.eval_many, step]
  simp only [Doc.eval_here, arrayItemsRest, emptyArrayItems]
  cases gather (fun q => arrayEntryReply src ctx.mode (Doc.eval src.entry src.bytes call ctx q item)) pos
      (src.bytes.length - pos + 1) with
  | fail => rfl
  | hit xs last rest =>
    cases hx : xs.getLast? <;> simp [collectArray, extendArray, Derivation.append, hx]

end Spec.TypeScript.Full
