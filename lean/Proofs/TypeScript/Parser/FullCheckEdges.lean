import Proofs.TypeScript.Parser.FullCheckElement
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript
open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}

private theorem next_loop_spec (parent : At src x h n) (valid : FieldsOk src x h n) (c : Cursor) :
    next_loop x h c ⦃ r => (projection src x).EdgeRel h r (pending n c.slot.val c.item.val) ⦄ := by
  rw [next_loop]
  apply WP.spec_bind (valid c.slot)
  intro got hg
  generalize hs : (fields n)[c.slot.val]? = v at hg
  cases hg with
  | endOfSlots =>
    rw [Full.CheckView.done _ hs, WP.spec_ok]
    exact .nil
  | @cell f cell role value =>
    apply WP.spec_bind (element_spec value c.item)
    rintro picked ⟨rel, space⟩
    generalize hi : cell.value.children[c.item.val]? = result at rel
    cases rel with
    | none =>
      have room := (next_slot hs).2
      step as ⟨k, hk⟩
      rw [skip hs hi, ← hk]
      exact next_loop_spec parent valid ⟨k, 0#usize⟩
    | @some key child rep =>
      have room := space key rfl
      step as ⟨j, hj⟩
      rw [Full.CheckView.take hs hi]
      refine .cons ⟨rep, .child parent.2 (field_child hs hi)⟩ role ?_
      refine ⟨n, parent, ?_⟩
      exact congrArg (pending n c.slot.val) hj.symm
termination_by (fields n).length - c.slot.val
decreasing_by
  have inside := (next_slot hs).1
  scalar_decr_tac

theorem next_spec (all : Complete src x) {c : Cursor} {xs : Full.CheckCursor.Edges}
    (_parent : (projection src x).node h n) (suffix : (projection src x).suffix h c xs) :
    next x h c ⦃ r => (projection src x).EdgeRel h r xs ⦄ := by
  obtain ⟨v, atParent, rfl⟩ := suffix
  exact next_loop_spec atParent (all.fields atParent) c

theorem sound (all : Complete src x)
    (evaluate : Handle → Stack → Progress → Result Progress)
    (run : Full.Best → Full.Visit → Full.Best) (keep : alloc.vec.Vec Siblings → Prop)
    (hit : ∀ {h n s fs b a}, (projection src x).node h n → (projection src x).Path s fs →
      Winner b.best a → keep b.memo → evaluate h s b ⦃ r =>
        Winner r.best (run a ⟨n, Full.CheckCursor.path fs⟩) ∧ keep r.memo ⦄) :
    Sound ⟨next x, evaluate⟩ (projection src x) run keep :=
  ⟨fun p c => next_spec all p c, hit⟩

end seedbed_typescript.parser.full.check_view
