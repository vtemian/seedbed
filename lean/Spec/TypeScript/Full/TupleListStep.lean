import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadNamedEntryRun
import Spec.TypeScript.Full.TupleListRun

namespace Spec.TypeScript.Full

open Initial

def tupleAfter (src : Read.Input) (ctx : Context) (child : Nat → Reply Node)
    (items : Items Node) (value : Node) (pos : Nat) : Reply (Items Node) :=
  match commaAfterReply src ctx items value pos with
  | .fail why => .fail why
  | .hit next _ more => prependReply more
      (if next.trailingComma || ctx.flags.typeProbe then tupleList src ctx child next
        else .hit next next.span.stop {})

def tupleRead (src : Read.Input) (ctx : Context) (child : Nat → Reply Node)
    (items : Items Node) : Reply (Items Node) :=
  match child items.span.stop with
  | .fail .miss => .hit items items.span.stop {}
  | .fail why => .fail why
  | .hit value q first => prependReply first (tupleAfter src ctx child items value q)

private def adjacentRest (src : Read.Input) (ctx : Context) (child : Nat → Reply Node)
    (items : Items Node) (value : Node) (pos : Nat) : Reply (Items Node) :=
  match gather (tupleNext src ctx child) pos (src.bytes.length - pos + 1) with
  | .fail why => .fail why
  | .hit vs q first =>
    prependReply first (tupleRest src ctx child items.span.start (items.values ++ value :: vs) q)

variable {src : Read.Input} {ctx : Context} {pos : Nat} {child : Nat → Reply Node}
  {items : Items Node} {value : Node}

private theorem adjacentBare (growth : ArrayProgress src child) (valid : pos ≤ src.bytes.length)
    (probe : ctx.flags.typeProbe = true) (absent : Read.namedCommaReply src ctx pos = .fail .miss)
    (slot : tupleSlot src ctx pos = .element) :
    adjacentRest src ctx child items value pos =
      tupleList src ctx child (pushArray items value pos false) := by
  rw [adjacentRest, gather, tupleList]
  have eq : tupleNext src ctx child = tupleOne src ctx child := by
    funext p
    simp [tupleNext, probe]
  simp only [pushArray, tupleChunk, slot, eq, tupleOne]
  cases hit : child pos with
  | fail why =>
    cases why <;> try rfl
    simp [tupleRest_step growth, absent, prependReply, Derivation.append]
  | hit v q first =>
    have step := growth valid hit
    have remaining := Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le step.1 step.2) step.1
    have rebased := tupleGather_rebase (tupleNextProgress (ctx := ctx) growth) step.2 remaining
    rw [eq] at rebased
    simp only [ite_eq_right (Nat.not_le_of_lt step.1), rebased]
    cases hg : gather (tupleOne src ctx child) q (src.bytes.length - q + 1) with
    | fail why => cases why <;> first | rfl | exact False.elim (gather_committed hg)
    | hit vs stop more => simp [List.append_assoc]

private theorem adjacentRest_eq (growth : ArrayProgress src child) (valid : pos ≤ src.bytes.length) :
    adjacentRest src ctx child items value pos = tupleAfter src ctx child items value pos := by
  have stop (miss : tupleNext src ctx child pos = .fail .miss) :
      adjacentRest src ctx child items value pos =
        tupleRest src ctx child items.span.start (items.values ++ [value]) pos := by
    rw [adjacentRest, gather, miss]
    dsimp only
    cases tupleRest src ctx child items.span.start (items.values ++ [value]) pos <;> rfl
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error e =>
    cases hp : ctx.flags.typeProbe
    · rw [stop (by simp [tupleNext, hp]), tupleRest_step growth]
      simp [tupleAfter, commaAfterReply, Read.namedCommaReply, Read.namedCommaToken, hs]
    · rw [adjacentRest, gather]
      simp [tupleNext, hp, tupleOne, tupleSlot, tupleAfter, commaAfterReply, Read.namedCommaReply,
        Read.namedCommaToken, hs]
  | ok t =>
    by_cases hk : t.kind = .comma
    · have miss : tupleNext src ctx child pos = .fail .miss := by
        cases hp : ctx.flags.typeProbe <;> simp [tupleNext, tupleOne, hp, tupleSlot, hs, hk]
      rw [stop miss, tupleRest_step growth]
      simp [tupleAfter, commaAfterReply, Read.namedCommaReply, Read.namedCommaToken, hs, hk, pushArray]
    · have absent : Read.namedCommaReply src ctx pos = .fail .miss := by
        simp [Read.namedCommaReply, Read.namedCommaToken, hs, hk]
      rw [tupleAfter, commaAfterReply, absent]
      cases hp : ctx.flags.typeProbe
      · rw [stop (by simp [tupleNext, hp]), tupleRest_step growth, absent]
        simp [prependReply, pushArray, Derivation.append]
      · simp only [pushArray, Bool.or_true, ↓reduceIte]
        have empty {α : Type} (x : Reply α) : prependReply {} x = x := by cases x <;> rfl
        rw [empty]
        cases ha : typeAheadAt src ctx t
        · have done : tupleSlot src ctx pos = .done := by simp [tupleSlot, hs, hk, ha]
          rw [stop (by simp [tupleNext, tupleOne, done]), tupleRest_step growth, absent]
          simp [tupleList, tupleChunk, tupleOne, done]
        · exact adjacentBare growth valid hp absent (by simp [tupleSlot, hs, hk, ha])

theorem tupleList_step (growth : ArrayProgress src child) (valid : items.span.stop ≤ src.bytes.length) :
    tupleList src ctx child items =
      match tupleSlot src ctx items.span.stop with
      | .lexical e => .fail (.lexical e)
      | .strict offset => .fail (.syntaxError offset)
      | .done => .hit items items.span.stop {}
      | .hole c => prependReply {tokens := [c]} (tupleList src ctx child
          (pushArray items (Node.missingType ctx items.span.stop) c.span.stop true))
      | .element => tupleRead src ctx child items := by
  rw [tupleList, tupleChunk, tupleOne]
  cases slot : tupleSlot src ctx items.span.stop with
  | lexical | strict | done => rfl
  | hole t =>
    obtain ⟨hs, hk⟩ := tupleSlot_hole slot
    have comma : Read.namedCommaReply src ctx items.span.stop = .hit t.span.stop t.span.stop
        { tokens := [t] } := by simp [Read.namedCommaReply, Read.namedCommaToken, hs, hk]
    simp only [tupleRest_step growth, comma, prependReply_append]
    rfl
  | element =>
    rw [tupleRead]
    cases hit : child items.span.stop with
    | fail why => cases why <;> rfl
    | hit v q first =>
      have bound := (growth valid hit).2
      simp only [← adjacentRest_eq growth bound, adjacentRest]
      cases hg : gather (tupleNext src ctx child) q (src.bytes.length - q + 1) with
      | fail why => cases why <;> first | rfl | exact False.elim (gather_committed hg)
      | hit => exact (prependReply_append ..).symm

end Spec.TypeScript.Full
