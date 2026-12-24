import Proofs.TypeScript.Parser.FullCheckElement
import Spec.TypeScript.Full.CheckSlotsLookup
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript
open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}
  {k : Usize} {c : Cell}

theorem field_spec (ok : FieldsOk src x h n) (slot : (fields n)[k.val]? = some c) :
    field x h k ⦃ r => ∃ f : Field, r = some f ∧ RoleRel f.role c.role ∧ DataRel src x f.value c.value ⦄ := by
  apply WP.spec_mono (ok k)
  intro r hr
  rw [slot] at hr
  cases hr with
  | cell role value => exact ⟨_, rfl, role, value⟩

inductive Group : Option ListMeta → Option (Initial.Items Full.Node) → Prop
  | none : Group none none
  | some {xs : ListMeta} {ns : Initial.Items Full.Node} (span : specSpan xs.span = ns.span)
      (count : xs.count.val = ns.values.length) (trailing : xs.trailing_comma = ns.trailingComma) :
      Group (some xs) (some ns)

theorem Many.size {xs : Items} {ns : Initial.Items Full.Node} (good : Many src x xs ns) :
    xs.values.val.length = ns.values.length := by
  apply Nat.le_antisymm
  · by_contra h
    have gt := Nat.lt_of_not_ge h
    have got := good.index ns.values.length
    rw [List.getElem?_eq_getElem gt, Option.map_some, List.getElem?_eq_none (Nat.le_refl _)] at got
    cases got
  · by_contra h
    have gt := Nat.lt_of_not_ge h
    have got := good.index xs.values.val.length
    rw [List.getElem?_eq_none (Nat.le_refl _), Option.map_none, List.getElem?_eq_getElem gt] at got
    cases got

theorem items_spec (ok : FieldsOk src x h n) (slot : (fields n)[k.val]? = some c) :
    items x h k ⦃ r => Group r (n.itemsAt c.role) ⦄ := by
  rw [items, (Full.CheckView.lookup slot).2]
  apply WP.spec_bind (field_spec ok slot)
  rintro _ ⟨⟨role, value⟩, rfl, _, hv⟩
  obtain ⟨key, v⟩ := c
  change DataRel src x value v at hv
  cases hv with
  | many good => exact (WP.spec_ok _).mpr (.some good.span good.size good.trailing)
  | ambient good => exact (WP.spec_ok _).mpr (.some good.span (by simpa using good.size) good.trailing)
  | singleton _ last =>
    apply (WP.spec_ok _).mpr
    exact .some (by simp [specSpan, Full.arrowSingleton, last]) rfl rfl
  | one | absent | token | flag | derived => exact (WP.spec_ok _).mpr .none

inductive ChildView (src : Source) (x : SourceFile) : Option Handle → Option Full.Node → Prop
  | none : ChildView src x none none
  | some {key v} (present : At src x key v) : ChildView src x (some key) (some v)

theorem child_spec (all : Complete src x) (parent : At src x h n)
    (slot : (fields n)[k.val]? = some c) (i : Usize) :
    child x h k i ⦃ r => ChildView src x r (n.childrenAt c.role)[i.val]? ⦄ := by
  rw [child, (Full.CheckView.lookup slot).1]
  apply WP.spec_bind (field_spec (all.fields parent) slot)
  rintro _ ⟨entry, rfl, _, data⟩
  apply WP.spec_mono (element_spec data i)
  rintro found ⟨rel, _⟩
  generalize he : c.value.children[i.val]? = wanted at rel ⊢
  cases rel with
  | none => exact .none
  | some rep => exact .some ⟨rep, .child parent.2 (field_child slot he)⟩

theorem atRole_spec (all : Complete src x) (parent : At src x h n)
    (slot : (fields n)[k.val]? = some c) :
    child x h k 0#usize ⦃ r => ChildView src x r (n.atRole c.role) ⦄ := by
  rw [atRole_eq]
  have read := child_spec all parent slot 0#usize
  generalize n.childrenAt c.role = values at read ⊢
  cases values <;> exact read

end seedbed_typescript.parser.full.check_view
