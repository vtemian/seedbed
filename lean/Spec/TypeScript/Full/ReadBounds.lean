import Spec.TypeScript.Full.ReadRun

namespace Spec.TypeScript.Initial.Doc

private theorem leading_length_le {n p q : Nat} {xs : List Trivia} {span : Span}
    (cov : Covers n p q (xs.map Trivia.span ++ [span]))
    (grow : ∀ x ∈ xs, x.span.start < x.span.stop) :
    p + xs.length ≤ q := by
  induction xs generalizing p with
  | nil => exact cov.bounds.1
  | cons x xs ih =>
    have step := grow x (List.mem_cons_self ..)
    rw [cov.1] at step
    have tail := ih cov.2.2 (fun t ht => grow t (List.mem_cons_of_mem _ ht))
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
    exact Nat.le_trans (Nat.add_le_add_right step _) tail

theorem Reader.leading_bound {src : Source} {d : Reader} {p : Nat} {g : Goal} {x : Packet}
    (h : d.read src p g = .ok x) :
    x.logical.leading.length ≤ src.length := by
  obtain ⟨pre, hs⟩ := Reader.read_hit h
  have raw := (scan_valid hs).1
  have bound := Nat.le_trans (leading_length_le raw.1 raw.2.1) raw.1.bounds.2
  rcases x with ⟨_ | t, tail⟩
  · exact Nat.le_trans (Nat.le_add_left _ _) bound
  change some t = _ at pre
  split at pre
  · contradiction
  have star := (scan_valid (Reader.star_hit pre.symm).1).1
  change (t.leading ++ tail.leading).length ≤ src.length
  rw [List.length_append]
  have length := Nat.le_trans (Nat.le_add_left _ _) (leading_length_le star.1 star.2.1)
  exact Nat.le_trans (Nat.add_le_add_right length _) bound

theorem Reader.scanned_bounds {src : Source} {d : Reader} {p : Nat} {g : Goal} {t : Token}
    (h : d.scan src p g = .ok t) :
    t.span.start ≤ t.span.stop ∧ t.span.stop ≤ src.length := by
  unfold Reader.scan at h
  split at h
  · contradiction
  next x got =>
    cases h
    have hv := (scan_valid (Reader.read_hit got).2).1
    rw [x.observable.2.1]
    refine ⟨?_, hv.1.bounds.2⟩
    have size := hv.2.2
    split at size
    · simp [size]
    · exact Nat.le_of_lt size

end Spec.TypeScript.Initial.Doc
