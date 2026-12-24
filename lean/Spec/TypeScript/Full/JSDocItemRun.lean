import Spec.TypeScript.Full.ReadGrowth
import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.Full.CommaCollect

namespace Spec.TypeScript.Full

open Initial

def jsdocPrefetch (src : Read.Input) (ctx : Context) (value : Node) (pos : Nat) : Reply Node :=
  if !ctx.flags.inJSDoc && !value.endsWithOptionalType then
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | .error e => .fail (.lexical e)
    | .ok t =>
      if t.kind = .star ∧ t.precedingLineBreak then
        .hit value t.span.stop {tokens := [t]}
      else .hit value pos {}
  else .hit value pos {}

def jsdocElement (src : Read.Input) (ctx : Context) (read : Nat → Reply Node)
    (pos : Nat) : Reply Node :=
  bindReply (read pos) (jsdocPrefetch src ctx)

variable {src : Read.Input} {ctx : Context} {pos stop : Nat} {call : Call Value}
  {v value : Node} {tr : Derivation} {read : Nat → Reply Node} {extra : Rule → Bool}

theorem eval_jsdocListItem :
    Doc.eval src.entry src.bytes call ctx pos jsdocListItem =
      jsdocElement src ctx (call .jsdoc_parameter ctx) pos := by
  rw [jsdocListItem, Doc.eval, Doc.eval, Doc.eval_ref, jsdocElement]
  cases call .jsdoc_parameter ctx pos with
  | fail => rfl
  | hit item q first =>
    simp only [bindReply, jsdocPrefetch]
    cases allow : (!ctx.flags.inJSDoc && !item.endsWithOptionalType) with
    | false => simp [Derivation.append]
    | true =>
      simp only [↓reduceIte, leadingAsterisk, Doc.eval, tok]
      cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal with
      | error => rfl
      | ok t =>
        by_cases star : t.kind = .star
        · cases br : t.precedingLineBreak <;> simp [star, br, Derivation.append]
        · simp [star, Derivation.append]

theorem jsdocPrefetch_bounds (hi : pos ≤ src.bytes.length)
    (hit : jsdocPrefetch src ctx v pos = .hit value stop tr) :
    value = v ∧ pos ≤ stop ∧ stop ≤ src.bytes.length := by
  unfold jsdocPrefetch at hit
  split at hit
  · split at hit
    · contradiction
    next t hs =>
      split at hit
      · cases hit
        exact ⟨rfl, (Read.scan_valid (src := src) hs).1.1.bounds⟩
      · cases hit
        exact ⟨rfl, Nat.le_refl _, hi⟩
  · cases hit
    exact ⟨rfl, Nat.le_refl _, hi⟩

theorem jsdocPrefetch_failure {why : Failure}
    (fail : jsdocPrefetch src ctx v pos = .fail why) : ∃ e, why = .lexical e := by
  unfold jsdocPrefetch at fail
  split at fail
  · split at fail
    · cases fail
      exact ⟨_, rfl⟩
    · split at fail <;> contradiction
  · contradiction

theorem jsdocElement_progress (child : ArrayProgress src read) :
    ArrayProgress src (jsdocElement src ctx read) := by
  intro p item q first hi hit
  unfold jsdocElement bindReply at hit
  split at hit
  · contradiction
  next v next body got =>
    have step := child hi got
    split at hit
    · contradiction
    next value stop tail ok =>
      cases hit
      have after := jsdocPrefetch_bounds step.2 ok
      exact ⟨Nat.lt_of_lt_of_le step.1 after.2.1, after.2.2⟩

theorem jsdocElementsProgress (d : Nat) :
    ArrayProgress src (jsdocElement src (ctx.enter .type)
      (Read.run (incremental extra) src d .jsdoc_parameter (ctx.enter .type))) := by
  apply jsdocElement_progress
  intro p v q first valid hit
  exact Read.incremental_progress (r := .jsdoc_parameter) rfl valid hit

theorem jsdocItems_initial {items : Items Node}
    (ready : items.values = [] ∨ items.trailingComma = true) : jsdocItems items = items := by
  rcases ready with empty | trailing
  · cases flag : items.trailingComma <;> simp [jsdocItems, empty, flag]
  · simp [jsdocItems, trailing]

theorem jsdocItems_push (items : Items Node) (item : Node) (q : Nat) :
    jsdocItems (pushArray items item q false) = pushArray items item item.span.stop false := by
  simp [jsdocItems, pushArray]

theorem jsdocItems_after {items done : Items Node}
    (hit : commaAfterReply src ctx items value pos = .hit done stop tr)
    (last : done.trailingComma = false) :
    jsdocItems done = { done with span := ⟨done.span.start, value.span.stop⟩ } := by
  unfold commaAfterReply at hit
  split at hit
  · cases hit
    exact jsdocItems_push _ _ _
  · contradiction
  · cases hit
    cases last

end Spec.TypeScript.Full
