import Proofs.TypeScript.Parser.FullCheckRoles
import Spec.TypeScript.Full.CheckRoleSearch
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.roles

open Spec.TypeScript check_stack check_view source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}
  {key : Usize} {role : String}

inductive Position (n : Full.Node) (role : String) : Option Usize → Prop
  | none (absent : role ∉ n.kind.layout.map Full.Slot.name) : Position n role none
  | some {k : Usize} (pos : (n.kind.layout.map Full.Slot.name)[k.val]? = some role) :
      Position n role (some k)

private theorem locate_loop_spec (valid : FieldsOk src x h n)
    (known : roleKey key.val = some role) (i : Usize)
    (earlier : ∀ k < i.val, (n.kind.layout.map Full.Slot.name)[k]? ≠ some role) :
    locate_loop i x h key ⦃ r => Position n role r ⦄ := by
  rw [locate_loop]
  apply WP.spec_bind (valid i)
  intro got hg
  generalize hs : (fields n)[i.val]? = v at hg
  cases hg with
  | endOfSlots => exact (WP.spec_ok _).mpr (.none (role_end hs earlier))
  | @cell f c relation value =>
    have pos := role_at hs
    change roleKey f.role.val = some c.role at relation
    dsimp only
    split
    next eq =>
      have same : c.role = role := by
        rw [eq] at relation
        exact Option.some.inj (relation.symm.trans known)
      exact (WP.spec_ok _).mpr (.some (same ▸ pos))
    next ne =>
      have room := (next_slot hs).2
      step as ⟨j, hj⟩
      apply locate_loop_spec valid known j
      intro k lt
      rw [hj] at lt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with before | rfl
      · exact earlier _ before
      rw [pos]
      intro same
      have index := role_injective (relation.trans same) known
      exact ne (by scalar_tac)
termination_by (fields n).length - i.val
decreasing_by
  have inside := (next_slot hs).1
  scalar_decr_tac

theorem locate_spec (all : Complete src x) (incoming : At src x h n)
    (known : roleKey key.val = some role) :
    locate x h key ⦃ r => Position n role r ⦄ :=
  locate_loop_spec (all.fields incoming) known 0#usize (fun _ lt => False.elim (Nat.not_lt_zero _ lt))

theorem first_spec (all : Complete src x) (incoming : At src x h n)
    (known : roleKey key.val = some role) :
    first x h key ⦃ r => ChildView src x r (n.atRole role) ⦄ := by
  rw [first]
  apply WP.spec_bind (locate_spec all incoming known)
  intro r rel
  cases rel with
  | none absent =>
    rw [no_role absent]
    exact (WP.spec_ok _).mpr .none
  | some pos => exact at_spec all incoming pos

inductive Viewed : Option Header → Option Full.Node → Prop
  | none : Viewed none none
  | some {info v} (header : HeaderRel info v) : Viewed (some info) (some v)

theorem read_spec (all : Complete src x) (incoming : At src x h n)
    (known : roleKey key.val = some role) :
    read x h key ⦃ r => Viewed r (n.atRole role) ⦄ := by
  rw [read]
  apply WP.spec_bind (first_spec all incoming known)
  intro r rel
  generalize n.atRole role = answer at rel ⊢
  cases rel with
  | none => exact (WP.spec_ok _).mpr .none
  | some present =>
    apply WP.spec_mono (all.header present)
    rintro _ ⟨_, rfl, hdr⟩
    exact .some hdr

theorem child_room_spec (all : Complete src x) (incoming : At src x h n)
    {k : Usize} (pos : (n.kind.layout.map Full.Slot.name)[k.val]? = some role) (i : Usize) :
    child x h k i ⦃ r => ChildView src x r (n.childrenAt role)[i.val]? ∧
      ∀ p, r = some p → i.val < Usize.max ⦄ := by
  obtain ⟨v, atSlot⟩ := located_slot pos
  rw [child]
  apply WP.spec_bind (field_spec (all.fields incoming) atSlot)
  rintro _ ⟨entry, rfl, _, data⟩
  apply WP.spec_mono (element_spec data i)
  rintro r ⟨rel, room⟩
  refine ⟨?_, room⟩
  have eq : n.childrenAt role = v.children := (lookup atSlot).1
  rw [eq]
  change Child src x r v.children[i.val]? at rel
  generalize selected : v.children[i.val]? = answer at rel ⊢
  cases rel with
  | none => exact .none
  | some rep => exact .some ⟨rep, .child incoming.2 (field_child atSlot selected)⟩

end seedbed_typescript.parser.full.roles
