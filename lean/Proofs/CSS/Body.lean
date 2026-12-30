import Proofs.CSS.Row
import Spec.CSS.Body
open Aeneas Aeneas.Std Result

namespace Spec.CSS

theorem Layout.before {rows : List Row} {hi i : Nat} (h : Layout rows hi) (le : i ≤ hi) :
    Layout rows i := fun j n lt => h j n (Nat.lt_of_lt_of_le lt le)

theorem Layout.children {rows : List Row} {lo pos i : Nat} {n : Row} (h : Layout rows pos)
    (live : lo < pos) (prev : pos = i + 1) (hit : rows[i]? = some n) :
    n.first < pos ∧
      (Forest rows lo pos ↔ lo ≤ n.first ∧ Forest rows lo n.first) := by
  subst pos
  obtain ⟨le, children⟩ := h i n (Nat.lt_succ_self _) hit
  refine ⟨Nat.lt_succ_of_le le, ?_, ?_⟩
  · intro forest
    obtain ⟨left, _, before, _⟩ := forest.peel (Nat.le_of_lt_succ live) hit
    exact ⟨left, before⟩
  · rintro ⟨left, before⟩
    exact .extend hit left le before children

end Spec.CSS

namespace seedbed_css.body

theorem row_hit (rows : Slice row.Row) (i : Usize) (n : row.Row)
    (live : i.val < rows.length) (eq : n = rows.val[i.val]) :
    (rows.val.map specRow)[i.val]? = some (specRow n) := by
  rw [List.getElem?_map, List.getElem?_eq_getElem live, ← eq]
  rfl

theorem children_loop_spec (rows : Slice row.Row) (lo pos : Usize)
    (le : lo.val ≤ pos.val) (bound : pos.val ≤ rows.length)
    (layout : Spec.CSS.Layout (rows.val.map specRow) pos.val) :
    children_loop rows lo pos ⦃ b =>
      b = true ↔ Spec.CSS.Forest (rows.val.map specRow) lo.val pos.val ⦄ := by
  unfold children_loop
  split
  case isFalse =>
    have eq : pos.val = lo.val := by scalar_tac
    rw [eq]
    simp [Spec.CSS.Forest.empty]
  step as ⟨i, hi⟩
  step as ⟨n, hn⟩
  have hit := row_hit rows i n (by scalar_tac) hn
  obtain ⟨lt, iff⟩ := layout.children (show lo.val < pos.val by scalar_tac) (by scalar_tac) hit
  change n.first.val < pos.val at lt
  rw [iff]
  split
  · have below : ¬lo.val ≤ (specRow n).first := by simp [specRow]; scalar_tac
    simp [below]
  · have left : lo.val ≤ (specRow n).first := by simp [specRow]; scalar_tac
    rw [and_iff_right left]
    exact children_loop_spec rows lo n.first left (Nat.le_trans lt.le bound) (layout.before lt.le)
termination_by pos.val
decreasing_by exact lt

@[step]
theorem children_spec (rows : Slice row.Row) (lo pos : Usize)
    (le : lo.val ≤ pos.val) (bound : pos.val ≤ rows.length)
    (layout : Spec.CSS.Layout (rows.val.map specRow) pos.val) :
    children rows lo pos ⦃ b =>
      b = true ↔ Spec.CSS.Forest (rows.val.map specRow) lo.val pos.val ⦄ :=
  children_loop_spec rows lo pos le bound layout

theorem check_body_loop_spec (rows : Slice row.Row) (size stop i : Usize)
    (bound : stop.val ≤ rows.length) (le : i.val ≤ stop.val)
    (prior : Spec.CSS.BodyPrefix (rows.val.map specRow) size.val i.val) :
    check_body_loop rows size stop i ⦃ b =>
      b = true ↔ Spec.CSS.BodyPrefix (rows.val.map specRow) size.val stop.val ⦄ := by
  unfold check_body_loop
  split
  case isFalse =>
    have eq : stop.val = i.val := by scalar_tac
    simp [eq, prior]
  have live : i.val < stop.val := by scalar_tac
  step as ⟨b, hb⟩
  split
  case isFalse bad =>
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    intro full
    have hit := List.getElem?_eq_getElem (Nat.lt_of_lt_of_le live full.1)
    exact bad (hb.mpr ⟨_, hit, (full.2 _ _ live hit).1⟩)
  next good =>
    step as ⟨n, hn⟩
    have hit := row_hit rows i n (Nat.lt_of_lt_of_le live bound) hn
    obtain ⟨_, found, valid⟩ := hb.mp good
    cases Option.some.inj (hit.symm.trans found)
    step with children_spec rows n.first i valid.1 (by scalar_tac) prior.layout as ⟨ok, hok⟩
    split
    next inside =>
      have more := prior.step hit valid (hok.mp inside)
      step as ⟨j, hj⟩
      rw [← hj] at more
      exact check_body_loop_spec rows size stop j bound (by scalar_tac) more
    next bad =>
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      exact fun full => bad (hok.mpr (full.2 _ _ live hit).2)
termination_by stop.val - i.val
decreasing_by scalar_decr_tac

@[step]
theorem check_body_spec (rows : Slice row.Row) (size stop : Usize) :
    check_body rows size stop ⦃ b =>
      b = true ↔ Spec.CSS.BodyPrefix (rows.val.map specRow) size.val stop.val ⦄ := by
  unfold check_body
  dsimp only
  split
  · simp [Spec.CSS.BodyPrefix]; scalar_tac
  · exact check_body_loop_spec rows size stop 0#usize (by scalar_tac)
      (Nat.zero_le _) (.empty _ _)

end seedbed_css.body
