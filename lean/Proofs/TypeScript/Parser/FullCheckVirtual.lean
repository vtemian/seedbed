import Proofs.TypeScript.Parser.FullCheckDecoded
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript
open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}

def ghost (owner : NodeId) (part : Usize) (s : Option text.Span) : Option Handle :=
  s.map fun _ => .Virtual owner part

theorem virtual_child_eq (owner : NodeId) (k : Usize) (s : Option text.Span) :
    part.virtual_child owner k s = ok (ghost owner k s) := by
  cases s <;> rfl

theorem borrowed_eq (xs : Option Items) : part.borrowed xs = ok xs := by
  cases xs <;> rfl

private theorem synthetic_header {k : Usize} {m : Full.Node}
    (d : Decoded src x i raw v) (notAmbient : k.val ≠ 1)
    (view : part.virtual_header raw k ⦃ r => ∃ h, r = some h ∧ HeaderRel h m ⦄) :
    HeaderOk x (.Virtual i k) m := by
  have ne : k ≠ 1#usize := by scalar_tac
  simp only [HeaderOk, header, ite_eq_right ne]
  step with SourceFile.node_spec x i as ⟨entry, eq⟩
  rw [eq, d.look]
  exact view

theorem synthetic_token {k : Usize} {span : Option text.Span} {f : text.Span → Full.Node}
    (d : Decoded src x i raw v) (large : 1 < k.val)
    (proved : ∀ s, span = some s → (fields (f s) = [] ∧
      part.virtual_header raw k ⦃ r => ∃ h, r = some h ∧ HeaderRel h (f s) ⦄)) :
    Child src x (ghost i k span) (span.map f) := by
  cases span with
  | none => exact .none
  | some s =>
    obtain ⟨empty, good⟩ := proved s rfl
    exact .some (.synthetic (synthetic_header d (Nat.ne_of_gt large) good) (.inr ⟨large, empty⟩))

theorem synthetic_name {n : Full.Node} (d : Decoded src x i raw v)
    (view : part.virtual_header raw 0#usize ⦃ r => ∃ h, r = some h ∧ HeaderRel h n ⦄)
    (shape : fields n = [⟨"escapedText", .derived .identifier⟩]) :
    Rep src x (.Virtual i 0#usize) n :=
  .synthetic (synthetic_header d (by decide) view) (.inl ⟨rfl, shape⟩)

theorem synthetic_fields {part : Usize}
    (shape : (part.val = 0 ∧ fields v = [⟨"escapedText", .derived .identifier⟩]) ∨
      (1 < part.val ∧ fields v = [])) :
    FieldsOk src x (.Virtual i part) v := by
  intro k
  rcases shape with ⟨zero, nameFields⟩ | ⟨large, empty⟩
  · have eq : part = 0#usize := UScalar.eq_of_val_eq zero
    rw [eq, nameFields]
    exact identifier_spec src x k
  · have nz : part ≠ 0#usize := by scalar_tac
    have ne : part ≠ 1#usize := by scalar_tac
    simp only [field, empty, List.getElem?_nil, ite_eq_right nz, ite_eq_right ne]
    exact (WP.spec_ok _).mpr .endOfSlots

end seedbed_typescript.parser.full.check_view
