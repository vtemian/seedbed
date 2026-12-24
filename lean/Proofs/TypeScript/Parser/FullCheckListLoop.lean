import Proofs.TypeScript.Parser.FullRoleSearch
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript check_stack source_file

structure ListLoop (σ α : Type) where
  run : Usize → σ → Result α
  done : Usize → σ → Result α
  body : Usize → σ → Handle → Result α

namespace ListLoop

variable {σ α : Type} (loop : ListLoop σ α) {src : Source}
  {file : SourceFile} {h : Handle} {n : Full.Node} {slot : Usize} {role : String}

def Unroll (file : SourceFile) (h : Handle) (slot : Usize) : Prop :=
  ∀ i state, loop.run i state = (do
    let x ← child file h slot i
    match x with
    | none => loop.done i state
    | some c => loop.body i state c)

def Step (src : Source) (file : SourceFile)
    (inv : Usize → σ → List Full.Node → Prop) (post : α → Prop) : Prop :=
  ∀ i state key x xs, inv i state (x :: xs) → At src file key x → i.val < Usize.max →
    (∀ (j : Usize) next, j.val = i.val + 1 → inv j next xs → loop.run j next ⦃ out => post out ⦄) →
    loop.body i state key ⦃ out => post out ⦄

theorem correct (all : Complete src file) (incoming : At src file h n)
    (position : (n.kind.layout.map Full.Slot.name)[slot.val]? = some role)
    (unroll : loop.Unroll file h slot)
    (inv : Usize → σ → List Full.Node → Prop) (post : α → Prop)
    (done : ∀ i st, inv i st [] → loop.done i st ⦃ out => post out ⦄)
    (step : loop.Step src file inv post)
    (i : Usize) (st : σ) (ready : inv i st ((n.childrenAt role).drop i.val)) :
    loop.run i st ⦃ out => post out ⦄ := by
  rw [unroll]
  apply WP.spec_bind (roles.child_room_spec all incoming position i)
  rintro r ⟨rel, room⟩
  generalize found : (n.childrenAt role)[i.val]? = result at rel
  cases rel with
  | none =>
    rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp found)] at ready
    exact done i st ready
  | @some k x atChild =>
    obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp found
    rw [List.drop_eq_getElem_cons inside, eq] at ready
    apply step i st k x _ ready atChild (room k rfl)
    intro j next move nextReady
    apply loop.correct all incoming position unroll inv post done step j next
    rw [move]
    exact nextReady
termination_by (n.childrenAt role).length - i.val
decreasing_by scalar_decr_tac

end ListLoop

end seedbed_typescript.parser.full.check_view
