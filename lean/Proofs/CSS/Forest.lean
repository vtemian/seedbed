import Spec.CSS.Forest

namespace Spec.CSS

variable {rows : List Row} {lo hi i : Nat} {n : Row} {v w : View}

theorem Means.unique (h : Means rows lo hi v) (other : Means rows lo hi w) : v = w := by
  induction h generalizing w with
  | empty =>
    cases other with
    | empty => rfl
    | snoc _ l u _ _ => exact False.elim (Nat.not_succ_le_self _ (Nat.le_trans l u))
  | snoc hit l u _ _ before inside =>
    cases other with
    | empty => exact False.elim (Nat.not_succ_le_self _ (Nat.le_trans l u))
    | snoc found _ _ siblings children =>
      cases Option.some.inj (hit.symm.trans found)
      rw [before siblings, inside children]

theorem Means.encode (h : Means rows lo hi v) :
    lo + (v.rows lo).length = hi ∧ rows.take hi = rows.take lo ++ v.rows lo := by
  induction h with
  | empty => simp [View.rows]
  | @snoc lo i n siblings children hit _ _ _ _ before inside =>
    obtain ⟨len, left⟩ := before
    obtain ⟨size, right⟩ := inside
    simp only [View.rows, len]
    constructor
    · rw [List.length_append, List.length_append, ← Nat.add_assoc, ← Nat.add_assoc,
        len, size, List.length_singleton]
    · simp [List.take_add_one, hit, right, left, List.append_assoc]

theorem View.rows_tokens (v : View) (lo : Nat) :
    (v.rows lo).flatMap Row.tokens = v.tokens := by
  induction v generalizing lo with
  | nil => rfl
  | add siblings k a b children before inside =>
    simp only [View.rows, List.flatMap_append, before, inside, View.tokens, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Row.tokens]

theorem Means.full (h : Means rows 0 rows.length v) :
    rows = v.rows 0 ∧ rows.flatMap Row.tokens = v.tokens := by
  have eq := h.encode.2
  rw [List.take_length, List.take_zero, List.nil_append] at eq
  exact ⟨eq, eq ▸ v.rows_tokens 0⟩

theorem Means.append (h : Means rows lo hi v) (more : List Row) : Means (rows ++ more) lo hi v := by
  induction h with
  | empty => exact .empty
  | snoc hit l u _ _ before inside =>
    have bound := (List.getElem?_eq_some_iff.mp hit).choose
    exact .snoc ((List.getElem?_append_left bound).trans hit) l u before inside

theorem Forest.empty : Forest rows i i := ⟨_, .empty⟩

theorem Forest.append (h : Forest rows lo hi) (more : List Row) : Forest (rows ++ more) lo hi := by
  obtain ⟨_, hv⟩ := h
  exact ⟨_, hv.append more⟩

theorem Forest.peel (h : Forest rows lo (i + 1)) (l : lo ≤ i) (hit : rows[i]? = some n) :
    lo ≤ n.first ∧ n.first ≤ i ∧ Forest rows lo n.first ∧ Forest rows n.first i := by
  obtain ⟨_, hv⟩ := h
  cases hv with
  | empty => exact False.elim (Nat.not_succ_le_self _ l)
  | snoc found a b before inside =>
    cases Option.some.inj (hit.symm.trans found)
    exact ⟨a, b, ⟨_, before⟩, ⟨_, inside⟩⟩

theorem Forest.extend (hit : rows[i]? = some n) (l : lo ≤ n.first) (u : n.first ≤ i)
    (before : Forest rows lo n.first) (inside : Forest rows n.first i) : Forest rows lo (i + 1) := by
  obtain ⟨_, siblings⟩ := before
  obtain ⟨_, children⟩ := inside
  exact ⟨_, .snoc hit l u siblings children⟩

theorem Forest.push (l : lo ≤ n.first) (u : n.first ≤ rows.length)
    (before : Forest rows lo n.first) (inside : Forest rows n.first rows.length) :
    Forest (rows ++ [n]) lo (rows.length + 1) :=
  Forest.extend (by simp) l u (before.append _) (inside.append _)

theorem Layout.forest (h : Layout rows hi) (bound : hi ≤ rows.length) : Forest rows 0 hi := by
  induction hi using Nat.strongRecOn with
  | ind hi ih =>
    cases hi with
    | zero => exact .empty
    | succ i =>
      have hit := List.getElem?_eq_getElem (show i < rows.length from bound)
      obtain ⟨le, children⟩ := h i _ (Nat.lt_succ_self _) hit
      exact Forest.extend hit (Nat.zero_le _) le
        (ih _ (Nat.lt_succ_of_le le)
          (fun j m lt => h j m (Nat.lt_trans lt (Nat.lt_succ_of_le le)))
          (Nat.le_trans le (Nat.le_of_lt bound))) children

example : ¬Forest [⟨.leaf .ident, 0, 1, 0⟩, ⟨.leaf .comma, 1, 2, 1⟩,
    ⟨.branch .invalid, 0, 2, 0⟩] 1 3 := by
  intro h
  have bad := h.peel (by decide) (n := ⟨.branch .invalid, 0, 2, 0⟩) rfl
  exact Nat.not_succ_le_zero _ bad.1

end Spec.CSS
