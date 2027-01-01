import Proofs.CSS.Forest
import Spec.CSS.Build

namespace Spec.CSS

variable {rows : List Row} {size p i : Nat} {n : Row}

theorem boundary_append (more : List Row) (le : i ≤ rows.length) :
    boundary (rows ++ more) i = boundary rows i := by
  cases i with
  | zero => rfl
  | succ j => rw [boundary, boundary, List.getElem?_append_left (show j < rows.length from le)]

theorem boundary_push (rows : List Row) (n : Row) :
    boundary (rows ++ [n]) (rows ++ [n]).length = n.stop := by
  simp [boundary]

theorem BodyRow.append (h : BodyRow rows size i n) (more : List Row) (le : i ≤ rows.length) :
    BodyRow (rows ++ more) size i n := by
  rw [BodyRow, boundary_append more (Nat.le_trans h.1 le), boundary_append more le]
  exact h

theorem BodyPrefix.append (h : BodyPrefix rows size i) (more : List Row) :
    BodyPrefix (rows ++ more) size i := by
  refine ⟨by rw [List.length_append]; exact Nat.le_trans h.1 (Nat.le_add_right _ _), ?_⟩
  intro j m live hit
  have lt := Nat.lt_of_lt_of_le live h.1
  rw [List.getElem?_append_left lt] at hit
  obtain ⟨valid, inside⟩ := h.2 j m live hit
  exact ⟨valid.append more (Nat.le_of_lt lt), inside.append more⟩

namespace Build

variable {s : Build} {ms : List Mark} {k : Branch} {t : Token}

theorem Layers.append (h : Layers rows ms i) (more : List Row) (le : i ≤ rows.length) :
    Layers (rows ++ more) ms i := by
  induction h with
  | base forest => exact .base (forest.append more)
  | push kind start first inside _ ih =>
    have bound := Nat.le_trans first le
    exact .push kind (start.trans (boundary_append more bound).symm) first
      (inside.append more) (ih bound)

theorem Layers.emit (h : Layers rows ms n.first) (le : n.first ≤ rows.length)
    (inside : Forest rows n.first rows.length) :
    Layers (rows ++ [n]) ms (rows ++ [n]).length := by
  rw [List.length_append, List.length_singleton]
  cases h with
  | base forest => exact .base (Forest.push (Nat.zero_le _) le forest inside)
  | push kind start first forest parents =>
    have bound := Nat.le_trans first le
    exact .push kind (start.trans (boundary_append _ bound).symm) (Nat.le_succ_of_le bound)
      (Forest.push first le forest inside) (parents.append _ bound)

theorem Built.empty (size : Nat) : Built empty size 0 :=
  ⟨Nat.zero_le _, .empty _ _, rfl, .base .empty, by simp [Build.empty]⟩

theorem Built.beginMark (h : Built s size p) (kind : k ≠ .stylesheet) :
    Built (s.beginMark k p) size p :=
  ⟨h.bound, h.body, h.cursor, .push kind h.cursor.symm (Nat.le_refl _) .empty h.layers,
    List.forall_mem_cons.mpr ⟨Nat.le_refl _, h.starts⟩⟩

theorem Built.emit (h : Built s size p) (valid : BodyRow s.rows size s.rows.length n)
    (parents : Layers s.rows ms n.first) (inside : Forest s.rows n.first s.rows.length) :
    (∀ m ∈ ms, m.start ≤ n.stop) → Built ⟨ms, s.rows ++ [n]⟩ size n.stop := by
  intro starts
  refine ⟨valid.2.1, ?_, boundary_push _ _, parents.emit valid.1 inside, starts⟩
  simp only [List.length_append, List.length_singleton]
  exact (h.body.append [n]).step (by simp) (valid.append _ (Nat.le_refl _)) (inside.append _)

theorem Built.leaf (h : Built s size p) (live : t.Advances size p) :
    Full (s.leaf t) size t.stop := by
  have strict : ∀ m ∈ s.pending, m.start < t.stop :=
    fun m mem => Nat.lt_of_le_of_lt (h.starts m mem) live.2.1
  refine ⟨h.emit (n := ⟨.leaf t.kind, t.start, t.stop, s.rows.length⟩) ?_ h.layers .empty
    (fun m mem => Nat.le_of_lt (strict m mem)), strict⟩
  exact ⟨Nat.le_refl _, live.2.2.1, live.1.trans h.cursor.symm, live.2.2.2, rfl,
    live.1.symm ▸ live.2.1⟩

theorem Built.finish {m : Mark} (h : Built ⟨m :: ms, rows⟩ size p) (block : Bool)
    (width : m.start < p ∨ (m.kind = .value ∧ m.first = rows.length ∧ 0 < m.start)) :
    Built ⟨ms, rows ++ [m.finish p block]⟩ size p := by
  have cursor : boundary rows rows.length = p := h.cursor
  cases h.layers with
  | push kind start first inside parents =>
    refine h.emit (n := m.finish p block) ?_ parents inside (List.forall_mem_cons.mp h.starts).2
    refine ⟨first, h.bound, start, ?_⟩
    simp only [Mark.finish, Row.Shape, cursor]
    by_cases eq : m.first = rows.length
    · have atEnd : m.start = p := start.trans (by rw [eq]; exact cursor)
      obtain ⟨value, _, positive⟩ := width.resolve_left (by rw [atEnd]; exact Nat.lt_irrefl _)
      simp [value, positive, eq]
    · have lt := width.resolve_right (fun rest => eq rest.2.1)
      split <;> simp [kind, lt]

theorem Full.ready (h : Full s size p) : Ready s size p := by
  refine ⟨h.toBuilt, ?_⟩
  intro m ms eq
  have strict := h.strict
  rw [eq, List.forall_mem_cons] at strict
  exact ⟨.inl strict.1, strict.2⟩

theorem Ready.empty (size : Nat) : Ready empty size 0 :=
  Full.ready ⟨.empty _, by simp [Build.empty]⟩

theorem Full.value (h : Full s size p) (positive : 0 < p) :
    Ready (s.beginMark .value p) size p := by
  refine ⟨h.toBuilt.beginMark (by decide), ?_⟩
  intro m ms eq
  cases eq
  exact ⟨.inr ⟨rfl, rfl, positive⟩, h.strict⟩

theorem Ready.endMark (h : Ready s size p) (block : Bool) : Full (s.endMark p block) size p := by
  obtain ⟨pending, rows⟩ := s
  cases pending with
  | nil => exact ⟨h.toBuilt, by simp [Build.endMark]⟩
  | cons m ms =>
    obtain ⟨width, strict⟩ := h.widths m ms rfl
    exact ⟨h.toBuilt.finish block width, strict⟩

@[simp]
theorem count_beginMark (s : Build) (k : Branch) (p : Nat) :
    (s.beginMark k p).count = s.count + 1 := by simp [beginMark, count, Nat.succ_add]

@[simp]
theorem count_leaf (s : Build) (t : Token) : (s.leaf t).count = s.count + 1 := by
  simp [leaf, count, Nat.add_assoc]

@[simp]
theorem count_endMark (s : Build) (p : Nat) (block : Bool) :
    (s.endMark p block).count = s.count := by
  cases s with
  | mk ms rows => cases ms <;> simp [endMark, count, Nat.succ_add, Nat.add_assoc]

@[simp]
theorem tokens_beginMark (s : Build) (k : Branch) (p : Nat) :
    (s.beginMark k p).tokens = s.tokens := rfl

@[simp]
theorem tokens_leaf (s : Build) (t : Token) : (s.leaf t).tokens = s.tokens ++ [t] := by
  simp [tokens, leaf, Row.tokens]

@[simp]
theorem tokens_endMark (s : Build) (p : Nat) (block : Bool) :
    (s.endMark p block).tokens = s.tokens := by
  cases s with
  | mk ms rows => cases ms <;> simp [endMark, tokens, Mark.finish, Row.tokens]

end Build
end Spec.CSS
