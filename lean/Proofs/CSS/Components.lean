import Spec.CSS.Components

namespace Spec.CSS

def EndBounds (size : Nat) (ends : List Nat) : Prop :=
  ∀ i stop, ends[i]? = some stop → i < stop ∧ stop ≤ size

variable {size : Nat} {xs : List Nat} {p : Pairing}

theorem EndBounds.push {stop : Nat} (h : EndBounds size xs)
    (lt : xs.length < stop) (le : stop ≤ size) : EndBounds size (xs ++ [stop]) := by
  intro i n hit
  rcases Nat.lt_or_ge i xs.length with before | after
  · rw [List.getElem?_append_left before] at hit
    exact h i n hit
  · have bound := (List.getElem?_eq_some_iff.mp hit).choose
    rw [List.length_append, List.length_singleton] at bound
    obtain rfl := Nat.le_antisymm (Nat.le_of_lt_succ bound) after
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hit
    cases Option.some.inj (show some stop = some n from hit)
    exact ⟨lt, le⟩

theorem EndBounds.close (h : EndBounds size xs) (live : xs.length < size) (j : Nat) :
    EndBounds size (xs.set j (xs.length + 1)) := by
  intro i n hit
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  rw [List.length_set] at lt
  by_cases eq : i = j
  · subst j
    rw [List.getElem?_set_self lt] at hit
    cases Option.some.inj hit
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_lt lt), live⟩
  · rw [List.getElem?_set_ne (Ne.symm eq)] at hit
    exact h i n hit

theorem Pairing.advance_bounds (h : EndBounds size p.ends) (live : p.ends.length < size)
    (t : Token) : (advance size p t).ends.length = p.ends.length + 1 ∧
      EndBounds size (advance size p t).ends := by
  unfold advance
  dsimp only
  split
  · exact ⟨by simp, h.push live (Nat.le_refl _)⟩
  · split
    · split
      · exact ⟨by simp, (h.close live _).push (by simp) live⟩
      · exact ⟨by simp, h.push (Nat.lt_succ_self _) live⟩
    · exact ⟨by simp, h.push (Nat.lt_succ_self _) live⟩

theorem Pairing.run_bounds (ts : List Token) (h : EndBounds size p.ends)
    (len : p.ends.length + ts.length = size) :
    (p.run size ts).ends.length = size ∧ EndBounds size (p.run size ts).ends := by
  induction ts generalizing p with
  | nil => exact ⟨len, h⟩
  | cons t ts ih =>
    rw [List.length_cons, Nat.add_comm ts.length, ← Nat.add_assoc] at len
    have live : p.ends.length < size := len ▸ Nat.le_add_right _ _
    obtain ⟨next, bounds⟩ := advance_bounds h live t
    exact ih bounds (by rw [next, len])

theorem componentEnds_bounds (ts : List Token) :
    (componentEnds ts).length = ts.length ∧ EndBounds ts.length (componentEnds ts) :=
  Pairing.run_bounds (p := .empty) ts (by simp [EndBounds, Pairing.empty]) (Nat.zero_add _)

namespace Pairing

def decodeEnd (size i link : Nat) : Nat := if i < link then link else size

def project (size : Nat) (links : List Nat) : List Nat := links.mapIdx (decodeEnd size)

inductive Linked (ts : List Token) (links : List Nat) :
    Nat → Nat → List (Nat × Kind) → Prop where
  | empty {i} : Linked ts links i ts.length []
  | cons {i j top rest t close} :
      j < i → ts[j]? = some t → closeFor t.kind = some close →
      links[j]? = some top → Linked ts links j top rest →
      Linked ts links i j ((j, close) :: rest)

structure Represents (ts : List Token) (links : List Nat) (top : Nat) (p : Pairing) : Prop where
  stack : Linked ts links links.length top p.pending
  ends : p.ends = project ts.length links

variable {ts : List Token} {links : List Nat} {top i : Nat} {pending : List (Nat × Kind)}

theorem project_length : (project size links).length = links.length := by simp [project]

theorem project_push (size : Nat) (links : List Nat) (n : Nat) :
    project size (links ++ [n]) = project size links ++ [decodeEnd size links.length n] := by
  simp [project, List.mapIdx_append]

theorem project_close (size : Nat) (links : List Nat) (j : Nat) (lt : j < links.length) :
    project size (links.set j (links.length + 1)) =
      (project size links).set j (links.length + 1) := by
  apply List.ext_getElem (by simp [project])
  intro i left right
  by_cases eq : i = j
  · subst i
    simp [project, decodeEnd, Nat.lt_succ_of_le (Nat.le_of_lt lt)]
  · simp [project, Ne.symm eq]

theorem Linked.extend {more : List Nat} {stop : Nat} (h : Linked ts links i top pending)
    (le : i ≤ stop) (same : ∀ j, j < i → more[j]? = links[j]?) :
    Linked ts more stop top pending := by
  induction h generalizing stop with
  | empty => exact .empty
  | cons lt hit kind prev _ ih =>
    exact .cons (Nat.lt_of_lt_of_le lt le) hit kind ((same _ lt).trans prev)
      (ih (Nat.le_refl _) (fun _ l => same _ (Nat.lt_trans l lt)))

theorem Linked.unfinished (h : Linked ts links i top pending) :
    decodeEnd ts.length i top = ts.length := by
  cases h with
  | empty => simp [decodeEnd]
  | cons lt _ _ _ _ => simp [decodeEnd, Nat.not_lt_of_ge (Nat.le_of_lt lt)]

theorem Linked.inactive (h : Linked ts links i top pending) (ge : i ≤ top) :
    pending = [] := by
  cases h with
  | empty => rfl
  | cons lt _ _ _ _ => exact False.elim (Nat.not_lt_of_ge ge lt)

theorem Linked.active {t : Token} (h : Linked ts links i top pending)
    (hit : ts[top]? = some t) :
    ∃ close rest, closeFor t.kind = some close ∧ pending = (top, close) :: rest := by
  cases h with
  | empty => simp at hit
  | cons _ found kind _ _ =>
    cases Option.some.inj (hit.symm.trans found)
    exact ⟨_, _, kind, rfl⟩

theorem Represents.length (h : Represents ts links top p) : p.ends.length = links.length := by
  rw [h.ends, project_length]

theorem Represents.empty (ts : List Token) : Represents ts [] ts.length .empty :=
  ⟨.empty, rfl⟩

theorem Represents.opening {t : Token} {close : Kind} (h : Represents ts links top p)
    (hit : ts[links.length]? = some t) (kind : closeFor t.kind = some close) :
    Represents ts (links ++ [top]) links.length (advance ts.length p t) := by
  simp only [advance, kind, h.ends, project_length]
  refine ⟨.cons (top := top) (by simp) hit kind (by simp) ?_, ?_⟩
  · exact h.stack.extend (Nat.le_refl _) (fun _ lt => List.getElem?_append_left lt)
  · rw [project_push, h.stack.unfinished]

theorem Represents.plain {t : Token} (h : Represents ts links top p) (kind : closeFor t.kind = none)
    (keep : ∀ j close rest, p.pending = (j, close) :: rest → t.kind ≠ close) :
    Represents ts (links ++ [links.length + 1]) top (advance ts.length p t) := by
  have eq : advance ts.length p t = ⟨p.pending, p.ends ++ [p.ends.length + 1]⟩ := by
    simp only [advance, kind]
    split
    next j close rest he => rw [ite_eq_right (keep j close rest he)]
    next he => rw [he]
  rw [eq]
  refine ⟨h.stack.extend (by simp) (fun _ lt => List.getElem?_append_left lt), ?_⟩
  simp [h.ends, project_push, project_length, decodeEnd]

theorem Represents.closing {j prev : Nat} {rest : List (Nat × Kind)} {t : Token}
    (h : Represents ts links j p) (kind : closeFor t.kind = none)
    (matchTop : p.pending = (j, t.kind) :: rest) (parent : links[j]? = some prev) :
    Represents ts (links.set j (links.length + 1) ++ [links.length + 1]) prev
      (advance ts.length p t) := by
  have stack := h.stack
  rw [matchTop] at stack
  cases stack with
  | cons lt _ _ hit tail =>
    cases Option.some.inj (hit.symm.trans parent)
    simp only [advance, kind, matchTop, ite_true, h.ends, project_length]
    constructor
    · apply tail.extend (by simp; exact Nat.le_succ_of_le (Nat.le_of_lt lt))
      intro k before
      rw [List.getElem?_append_left (by rw [List.length_set]; exact Nat.lt_trans before lt),
        List.getElem?_set_ne (Nat.ne_of_gt before)]
    · simp [project_push, project_close _ _ _ lt, decodeEnd]

end Pairing

end Spec.CSS
