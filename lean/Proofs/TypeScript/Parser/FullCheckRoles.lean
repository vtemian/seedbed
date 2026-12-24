import Proofs.TypeScript.Parser.FullCheckLookup
import Spec.TypeScript.Full.CheckRoleSlots
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript check_stack source_file

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}
  {k : Usize} {role : String}

theorem at_spec (all : Complete src x) (incoming : At src x h n)
    (position : (n.kind.layout.map Full.Slot.name)[k.val]? = some role) :
    child x h k 0#usize ⦃ r => ChildView src x r (n.atRole role) ⦄ := by
  obtain ⟨value, got⟩ := Full.CheckView.located_slot position
  exact atRole_spec (k := k) (c := ⟨role, value⟩) all incoming got

theorem children_spec (all : Complete src x) (incoming : At src x h n)
    (position : (n.kind.layout.map Full.Slot.name)[k.val]? = some role) (i : Usize) :
    child x h k i ⦃ r => ChildView src x r (n.childrenAt role)[i.val]? ⦄ := by
  obtain ⟨value, got⟩ := Full.CheckView.located_slot position
  exact child_spec (k := k) (c := ⟨role, value⟩) all incoming got i

theorem group_spec (all : Complete src x) (incoming : At src x h n)
    (position : (n.kind.layout.map Full.Slot.name)[k.val]? = some role) :
    items x h k ⦃ r => Group r (n.itemsAt role) ⦄ := by
  obtain ⟨value, got⟩ := Full.CheckView.located_slot position
  exact items_spec (k := k) (c := ⟨role, value⟩) (all.fields incoming) got

theorem many_spec (all : Complete src x) (incoming : At src x h n)
    (position : n.kind.layout[k.val]? = some (.many role)) :
    items x h k ⦃ r => ∃ (m : ListMeta) (vs : Initial.Items Full.Node), r = some m ∧
      n.itemsAt role = some vs ∧ n.childrenAt role = vs.values ∧ specSpan m.span = vs.span ∧
      m.count.val = (n.childrenAt role).length ∧ m.trailing_comma = vs.trailingComma ⦄ := by
  obtain ⟨vs, hit, seq⟩ := Full.CheckView.many_at position
  have lookup := group_spec (k := k) (role := role) all incoming
    (by rw [List.getElem?_map, position]; rfl)
  rw [hit] at lookup
  apply WP.spec_mono lookup
  intro r rel
  cases rel with
  | some span count trailing =>
    exact ⟨_, vs, rfl, hit, seq, span, by rwa [seq], trailing⟩

private theorem comma_tag_eq (tag : Tag) : comma_tag tag = ok (tag.view == .commaToken) := by
  cases tag <;> rfl

theorem is_comma_token_spec (all : Complete src x) (incoming : At src x h n) :
    is_comma_token x h ⦃ b => b = (n.kind == .commaToken) ⦄ := by
  unfold is_comma_token
  apply WP.spec_bind (all.header incoming)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [comma_tag_eq, hdr.tag]
  exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.parser.full.check_view
