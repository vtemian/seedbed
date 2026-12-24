import Proofs.TypeScript.Parser.FullRoleSearch
import Spec.TypeScript.Full.CheckSlotReads
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript check_stack source_file

variable {src : Source} {file : SourceFile} {h : Handle} {n : Full.Node}

structure Finder (α : Type) where
  run : Usize → Result (Option α)
  test : Handle → Header → Result Bool
  out : Header → α

namespace Finder

variable {α : Type} (finder : Finder α) {slot : Usize} {role : String}

def Unroll (file : SourceFile) (h : Handle) (slot : Usize) : Prop :=
  ∀ i, finder.run i = (do
    let x ← child file h slot i
    match x with
    | none => ok none
    | some entry => do
      let found ← header file entry
      match found with
      | none =>
        let j ← i + 1#usize
        finder.run j
      | some info =>
        let hit ← finder.test entry info
        if hit then ok (some (finder.out info))
        else
          let j ← i + 1#usize
          finder.run j)

theorem spec (all : Complete src file) (incoming : At src file h n)
    (position : (n.kind.layout.map Full.Slot.name)[slot.val]? = some role)
    (unroll : finder.Unroll file h slot) (p : Full.Node → Bool)
    (tests : ∀ {k v info}, At src file k v → HeaderRel info v →
      finder.test k info ⦃ b => b = p v ⦄) (i : Usize) :
    finder.run i ⦃ r => ∃ got, r = got.map finder.out ∧
      roles.Viewed got (((n.childrenAt role).drop i.val).find? p) ⦄ := by
  rw [unroll]
  apply WP.spec_bind (roles.child_room_spec all incoming position i)
  rintro r ⟨rel, room⟩
  generalize found : (n.childrenAt role)[i.val]? = result at rel
  cases rel with
  | none =>
    rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp found)]
    exact (WP.spec_ok _).mpr ⟨none, rfl, .none⟩
  | @some k x present =>
    obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp found
    rw [List.drop_eq_getElem_cons inside, eq, List.find?_cons]
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    apply WP.spec_bind (tests present hdr)
    rintro _ rfl
    cases p x with
    | true => exact (WP.spec_ok _).mpr ⟨some info, rfl, .some hdr⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have fits := room k rfl
      step as ⟨j, move⟩
      rw [← move]
      exact spec all incoming position unroll p tests j
termination_by (n.childrenAt role).length - i.val
decreasing_by scalar_decr_tac

end Finder

theorem flag_of (all : Complete src file) (node : At src file h n) (slot : Usize) :
    field file h slot ⦃ r =>
      (r.any fun f => match f.value with | .Flag b => b | _ => false) = n.slotFlag slot.val ⦄ := by
  apply WP.spec_mono (all.fields node slot)
  intro r rel
  rw [Full.Node.slotFlag]
  generalize (Full.CheckView.fields n)[slot.val]? = value at rel ⊢
  cases rel with
  | endOfSlots => rfl
  | @cell f c _ data =>
    obtain ⟨role, v⟩ := f
    obtain ⟨key, w⟩ := c
    change DataRel src file v w at data
    cases data <;> rfl

theorem word_of (all : Complete src file) (node : At src file h n) (slot : Usize) :
    field file h slot ⦃ r =>
      (r.bind fun f => match f.value with | .Token k => k.map specTokenKind | _ => none) =
        n.slotToken slot.val ⦄ := by
  apply WP.spec_mono (all.fields node slot)
  intro r rel
  rw [Full.Node.slotToken]
  generalize (Full.CheckView.fields n)[slot.val]? = value at rel ⊢
  cases rel with
  | endOfSlots => rfl
  | @cell f c _ data =>
    obtain ⟨role, v⟩ := f
    obtain ⟨key, w⟩ := c
    change DataRel src file v w at data
    cases data <;> rfl

end seedbed_typescript.parser.full.check_view
