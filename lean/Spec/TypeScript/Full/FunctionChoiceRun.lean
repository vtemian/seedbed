import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.FunctionStarRun

namespace Spec.TypeScript.Full

open Initial

abbrev FunctionStart := Nat × Option (Items Node)

def functionPartReply (src : Read.Input) (ctx : Context) (pos d : Nat) (call : Call Value)
    (expression isAsync generator : Bool) (head : Reply FunctionStart) : Reply Node :=
  let inner := if expression then ctx.enter .expression else ctx
  markReply (functionRule expression) (functionLabel isAsync generator) pos
    (bindReply head fun first p =>
      bindReply (functionStarReply src inner p generator) fun star q =>
        functionTailReply src ctx q d call
          ⟨first.1, first.2, star, functionKind isAsync generator, expression⟩)

def functionRoute (src : Read.Input) (ctx : Context) (pos d : Nat) (call : Call Value)
    (expression isAsync : Bool) (head : Reply FunctionStart) : Reply Node :=
  bindReply head fun first p =>
    functionStarRead src ctx pos d call expression isAsync first.1 first.2 p

def FunctionUnmarked (head : Reply FunctionStart) : Prop :=
  ∀ v p tr, head = .hit v p tr → tr.marks = []

variable {src : Read.Input} {ctx : Context} {pos d : Nat} {call : Call Value}
  {expression isAsync : Bool} {head : Reply FunctionStart}

private theorem move_mark (r : Rule) (label : String) (p : Nat) {tr : Derivation}
    (empty : tr.marks = []) (a : Reply Node) :
    markReply r label p (prependReply tr a) = prependReply tr (markReply r label p a) := by
  cases a <;> simp [markReply, prependReply, Derivation.append, empty]

private theorem ordinary_wins (first : FunctionStart) (p : Nat) (tr : Derivation)
    (empty : tr.marks = [])
    (star : ∀ t q mt, importToken src (if expression then ctx.enter .expression else ctx) p .star ≠
      .hit t q mt) :
    choiceReply (functionPartReply src ctx pos d call expression isAsync false (.hit first p tr))
      (functionPartReply src ctx pos d call expression isAsync true (.hit first p tr)) =
    functionRoute src ctx pos d call expression isAsync (.hit first p tr) := by
  have neg : negativeReply p (importToken src (if expression then ctx.enter .expression else ctx)
      p .star) = .hit () p {} := by
    cases h : importToken src (if expression then ctx.enter .expression else ctx) p .star with
    | hit => exact False.elim (star _ _ _ h)
    | fail why =>
      unfold importToken at h
      split at h
      · cases h; rfl
      split at h <;> cases h
      rfl
  have skip : functionStarRead src ctx pos d call expression isAsync first.1 first.2 p =
      functionTagged src ctx pos d call expression isAsync false first.1 first.2 none p := by
    unfold functionStarRead
    dsimp only
    cases h : importToken src (if expression then ctx.enter .expression else ctx) p .star with
    | fail => rfl
    | hit => exact False.elim (star _ _ _ h)
  have plainStar : functionStarReply src (if expression then ctx.enter .expression else ctx)
      p false = .hit none p {} := by
    rw [functionStarReply, ite_eq_right (by decide), neg, bindReply_pure]
  simp only [functionPartReply, functionRoute, plainStar, import_bind_hit, move_mark _ _ _ empty,
    skip, functionTagged]
  rw [show ∀ x : Reply Node, prependReply {} x = x by
    intro x; cases x <;> simp [prependReply, Derivation.append]]
  cases h : functionTailReply src ctx p d call
      ⟨first.1, first.2, none, functionKind isAsync false, expression⟩ with
  | hit => rfl
  | fail why => cases why <;> first | rfl | exact False.elim (functionTailReply_committed _ h)

theorem function_pair (unmarked : FunctionUnmarked head) :
    choiceReply (functionPartReply src ctx pos d call expression isAsync false head)
      (functionPartReply src ctx pos d call expression isAsync true head) =
    functionRoute src ctx pos d call expression isAsync head := by
  cases h : head with
  | fail why => cases why <;> rfl
  | hit first p tr =>
    have empty := unmarked _ _ _ h
    cases hs : importToken src (if expression then ctx.enter .expression else ctx) p .star with
    | fail why => exact ordinary_wins first p tr empty (by intros; rw [hs]; simp)
    | hit item q mt =>
      have marks : mt.marks = [] := by
        unfold importToken at hs
        split at hs
        · cases hs
        split at hs <;> cases hs
        rfl
      let inner := if expression then ctx.enter .expression else ctx
      have positive : functionStarReply src inner p true =
          .hit (some (Node.inContext inner item.span .asteriskToken .nil)) q mt := by
        simp [inner, functionStarReply, hs, bindReply, Derivation.append]
      have negative : functionStarReply src inner p false = .fail .miss := by
        simp [inner, functionStarReply, hs, negativeReply, bindReply]
      have failed : functionPartReply src ctx pos d call expression isAsync false
          (.hit first p tr) = .fail .miss := by
        rw [functionPartReply, import_bind_hit, negative]
        rfl
      rw [failed, choiceReply, functionPartReply, functionRoute, import_bind_hit, import_bind_hit,
        positive, import_bind_hit, move_mark _ _ _ empty, move_mark _ _ _ marks, functionStarRead]
      rw [hs]
      rfl

theorem functionRoutes (plain asyncHead : Reply FunctionStart)
    (p : FunctionUnmarked plain) (a : FunctionUnmarked asyncHead) :
    choiceReply (functionPartReply src ctx pos d call expression false false plain)
      (choiceReply (functionPartReply src ctx pos d call expression false true plain)
        (choiceReply (functionPartReply src ctx pos d call expression true false asyncHead)
          (functionPartReply src ctx pos d call expression true true asyncHead))) =
    choiceReply (functionRoute src ctx pos d call expression false plain)
      (functionRoute src ctx pos d call expression true asyncHead) := by
  rw [← function_pair p, ← function_pair a]
  cases functionPartReply src ctx pos d call expression false false plain with
  | fail why => cases why <;> rfl
  | hit => rfl

theorem function_plain_first {other : Reply Node}
    (first : FunctionStart) (p : Nat) (tr : Derivation) :
    choiceReply (functionRoute src ctx pos d call expression isAsync (.hit first p tr)) other =
      functionRoute src ctx pos d call expression isAsync (.hit first p tr) := by
  rw [functionRoute, import_bind_hit]
  cases h : functionStarRead src ctx pos d call expression isAsync first.1 first.2 p with
  | fail why => cases why <;> first | rfl | exact False.elim (functionStarRead_committed h)
  | hit => rfl

end Spec.TypeScript.Full
