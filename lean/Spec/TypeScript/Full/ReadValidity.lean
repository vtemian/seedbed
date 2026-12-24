import Spec.TypeScript.Full.ReadInput

namespace Spec.TypeScript.Full.Read

open Initial

structure Extent (n p : Nat) (t : Token) : Prop where
  bounds : p ≤ t.span.stop ∧ t.span.stop ≤ n
  leading : p ≤ t.span.start

def ValidAt (n p : Nat) (t : Token) : Prop :=
  Extent n p t ∧
  (∀ a ∈ t.leading, a.span.start < a.span.stop) ∧
  if t.kind = .eof then t.span = ⟨n, n⟩ else t.span.start < t.span.stop

private theorem leading_bound {n p : Nat} {t : Token} (hv : t.ValidAt n p) :
    p ≤ t.span.start := by
  have cov := hv.1
  unfold Token.spans at cov
  generalize t.leading.map Trivia.span = ls at cov
  clear hv
  induction ls generalizing p with
  | nil => exact Nat.le_of_eq cov.1.symm
  | cons _ _ ih => exact Nat.le_trans cov.2.1 (ih cov.2.2)

private theorem read_valid {d : Doc.Reader} {src : Source} {pos : Nat} {goal : Goal}
    {x : Doc.Packet} (h : d.read src pos goal = .ok x) :
    ValidAt src.length pos x.logical ∧ x.logical.goal = goal ∧
      (x.logical.kind ≠ .eof → pos < x.logical.span.stop) := by
  obtain ⟨pre, hs⟩ := Doc.Reader.read_hit h
  obtain ⟨raw, g, adv⟩ := Initial.scan_valid hs
  rcases x with ⟨_ | star, t⟩
  · exact ⟨⟨⟨raw.1.bounds, leading_bound raw⟩, raw.2⟩, g, adv⟩
  have noChild : goal ≠ .jsxChild := by
    intro yes
    simp [yes] at pre
  have present : d.star src pos = some star := (pre.trans (ite_eq_right noChild)).symm
  have front := (Initial.scan_valid (Doc.Reader.star_hit present).1).1
  have le : pos ≤ star.span.stop := front.1.bounds.1
  have start : star.span.stop ≤ t.span.start := leading_bound raw
  have stop : star.span.stop ≤ t.span.stop := raw.1.bounds.1
  refine ⟨⟨⟨⟨Nat.le_trans le stop, raw.1.bounds.2⟩, Nat.le_trans le start⟩, ?_, raw.2.2⟩,
    g, fun hn => Nat.lt_of_le_of_lt le (adv hn)⟩
  intro a ha
  change a ∈ star.leading ++ t.leading at ha
  exact (List.mem_append.mp ha).elim (front.2.1 a) (raw.2.1 a)

theorem scan_valid {src : Input} {pos : Nat} {goal : Goal} {t : Token} {mode : Mode}
    (h : scan src pos goal mode = .ok t) :
    ValidAt src.length pos t ∧ t.goal = goal ∧ (t.kind ≠ .eof → pos < t.span.stop) := by
  unfold scan Doc.Reader.scan at h
  split at h
  · contradiction
  next x got => cases h; exact read_valid got

theorem scan_progress {src : Input} {pos : Nat} {goal : Goal} {t : Token} {mode : Mode}
    (h : scan src pos goal mode = .ok t) (hn : t.kind ≠ .eof) :
    pos < t.span.stop ∧ t.span.stop ≤ src.length :=
  ⟨(scan_valid h).2.2 hn, (scan_valid h).1.1.bounds.2⟩

theorem scan_eof_iff {src : Input} {pos : Nat} {goal : Goal} {t : Token} {mode : Mode}
    (h : scan src pos goal mode = .ok t) : t.kind = .eof ↔ t.span.start = src.length := by
  have hv := (scan_valid h).1
  constructor
  · intro he
    have hh : t.span = ⟨src.length, src.length⟩ := by simpa [he] using hv.2.2
    exact congrArg Span.start hh
  · intro hs
    by_cases he : t.kind = .eof
    · exact he
    have hl : t.span.start < t.span.stop := by simpa [he] using hv.2.2
    exact False.elim (Nat.not_lt_of_ge hv.1.bounds.2 (hs ▸ hl))

theorem scan_jsx_child {src : Input} {pos : Nat} {t : Token} {mode : Mode}
    (h : scan src pos .jsxChild mode = .ok t) : t.span.start = pos ∧ t.leading = [] := by
  rw [scan, Doc.scan_child] at h
  exact Initial.scan_jsx_child h

theorem scan_at_end (src : Input) (goal : Goal) (mode : Mode) :
    scan src src.length goal mode = .ok ⟨.eof, ⟨src.length, src.length⟩, [], goal, .plain⟩ := by
  have star : (Doc.Reader.mk mode src.entry).star src.bytes src.bytes.length = none := by
    cases src.entry <;> simp [Doc.Reader.star, Initial.scan_at_end, Doc.takeStar]
  change Doc.Reader.scan ⟨mode, src.entry⟩ src.bytes src.bytes.length goal = _
  rw [Doc.Reader.scan, Doc.Reader.read]
  simp only [star, ite_self, Doc.shifted, Initial.scan_at_end]
  rfl

end Spec.TypeScript.Full.Read
