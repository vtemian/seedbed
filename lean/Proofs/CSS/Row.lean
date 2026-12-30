import Proofs.CSS.Forest
import Proofs.CSS.Token
import Spec.CSS.Row
open Aeneas Aeneas.Std Result

namespace seedbed_css

def specBranch : row.CssBranch → Spec.CSS.Branch
  | .Stylesheet => .stylesheet
  | .AtRule => .atRule
  | .QualifiedRule => .qualifiedRule
  | .Block => .block
  | .Declaration => .declaration
  | .Value => .value
  | .Important => .important
  | .FunctionValue => .functionValue
  | .Parens => .parens
  | .Brackets => .brackets
  | .Curly => .curly
  | .Invalid => .invalid

def specNodeKind : row.CssNodeKind → Spec.CSS.NodeKind
  | .Leaf k => .leaf (specKind k)
  | .Branch k => .branch (specBranch k)

def specRow (n : row.Row) : Spec.CSS.Row :=
  ⟨specNodeKind n.kind, n.start.val, n.stop.val, n.first.val⟩

namespace row

@[step]
theorem boundary_spec (rows : Slice Row) (i : Usize) (le : i.val ≤ rows.length) :
    boundary rows i ⦃ r => r.val = Spec.CSS.boundary (rows.val.map specRow) i.val ⦄ := by
  unfold boundary
  split
  next zero => subst i; simp [Spec.CSS.boundary]
  · step as ⟨p, hp⟩
    step as ⟨n, hn⟩
    have eq : i.val = p.val + 1 := by scalar_tac
    have live : p.val < rows.val.length :=
      Nat.lt_of_lt_of_le (by rw [eq]; exact Nat.lt_succ_self _) le
    rw [eq, Spec.CSS.boundary, List.getElem?_map, List.getElem?_eq_getElem live, ← hn]
    rfl

theorem usize_eq (x y : Usize) : x = y ↔ x.val = y.val :=
  ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩

@[step]
theorem shape_spec (n : Row) (i cursor : Usize) :
    shape n i cursor ⦃ b => b = true ↔ (specRow n).Shape i.val cursor.val ⦄ := by
  obtain ⟨k, a, b, j⟩ := n
  cases k with
  | Leaf k =>
    cases k <;> simp [shape, specRow, specNodeKind, specKind, Spec.CSS.Row.Shape, usize_eq]
    all_goals split <;> simp_all
  | Branch k =>
    cases k <;> simp [shape, specRow, specNodeKind, specBranch, Spec.CSS.Row.Shape, usize_eq]
    all_goals split_ifs <;> simp_all

@[step]
theorem valid_body_row_spec (rows : Slice Row) (size i : Usize) :
    valid_body_row rows size i ⦃ b =>
      b = true ↔ Spec.CSS.ValidBodyRow (rows.val.map specRow) size.val i.val ⦄ := by
  unfold valid_body_row Spec.CSS.ValidBodyRow
  dsimp only
  split
  · simp [List.getElem?_eq_none (show (rows.val.map specRow).length ≤ i.val by
      rw [List.length_map]; scalar_tac)]
  step as ⟨n, hn⟩
  have live : i.val < rows.val.length := by scalar_tac
  rw [List.getElem?_map, List.getElem?_eq_getElem live, ← hn]
  simp only [Option.map_some, Option.some.injEq, Spec.CSS.BodyRow, specRow]
  split
  case isFalse => simp; scalar_tac
  split
  case isFalse => simp; scalar_tac
  step as ⟨a, ha⟩
  rw [← ha]
  split
  case isFalse ne => simp [← usize_eq, ne]
  step as ⟨b, hb⟩
  rw [← hb]
  step as ⟨ok, hok⟩
  simp only [hok, specRow]
  scalar_tac

end row
end seedbed_css
