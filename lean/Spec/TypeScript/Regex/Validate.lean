import Spec.TypeScript.Regex.Pattern

namespace Spec.TypeScript.Regex

abbrev Located := Fault × Span

def reports (src : Source) (r : RegexpLiteral) : List Located :=
  let suffix := flags src r
  let input := body src r
  let f := readFlags suffix
  f.issues.map (Issue.locate suffix) ++ (pattern input f.value).map (Issue.locate input)

def distinctStarts (prev : Option Nat) : List Located → List Located
  | [] => []
  | x :: xs =>
    let next := some x.2.start
    let tail := distinctStarts next xs
    if next == prev then tail else x :: tail

def diagnostics (src : Source) (span : Span) : List Located :=
  match regexpLiteral src span.start with
  | .ok (some r) =>
    if r.span == span then distinctStarts none (reports src r) else []
  | _ => []

theorem distinctStarts_mem {x : Located} {xs : List Located} {prev : Option Nat}
    (h : x ∈ distinctStarts prev xs) : x ∈ xs := by
  induction xs generalizing prev with
  | nil => simp [distinctStarts] at h
  | cons y ys ih =>
    rw [distinctStarts] at h
    split at h
    · exact List.mem_cons.mpr (.inr (ih h))
    · exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right fun hh => ih hh)

theorem reports_bounds {src : Source} {pos : Nat} {r : RegexpLiteral}
    (hit : regexpLiteral src pos = .ok (some r)) {x : Located} (h : x ∈ reports src r) :
    x.2.start ≤ x.2.stop ∧
      (r.span.start < x.2.start ∧ x.2.stop ≤ r.close ∨
       r.close < x.2.start ∧ x.2.stop ≤ r.span.stop) := by
  obtain ⟨hb, hf⟩ := views_valid hit
  rcases List.mem_append.mp h with flagsError | bodyError
  · obtain ⟨issue, _, rfl⟩ := List.mem_map.mp flagsError
    obtain ⟨lo, step, hi⟩ := View.range_bounds hf issue.start issue.stop
    exact ⟨step, .inr ⟨lo, hi⟩⟩
  · obtain ⟨issue, _, rfl⟩ := List.mem_map.mp bodyError
    obtain ⟨lo, step, hi⟩ := View.range_bounds hb issue.start issue.stop
    exact ⟨step, .inl ⟨lo, hi⟩⟩

theorem diagnostics_bounds {src : Source} {span : Span} {x : Located}
    (h : x ∈ diagnostics src span) :
    span.start < x.2.start ∧ x.2.start ≤ x.2.stop ∧ x.2.stop ≤ span.stop := by
  unfold diagnostics at h
  split at h
  next r hit =>
    split at h
    next same =>
      rw [← beq_iff_eq.mp same]
      obtain ⟨hs, hb, hf, _⟩ := regexpLiteral_valid hit
      obtain ⟨step, bodyError | flagsError⟩ := reports_bounds hit (distinctStarts_mem h)
      · exact ⟨bodyError.1, step, Nat.le_trans bodyError.2 (Nat.le_trans (Nat.le_succ _) hf)⟩
      · rw [hs]
        exact ⟨Nat.lt_trans (Nat.lt_trans (Nat.lt_succ_self _) hb) flagsError.1, step, flagsError.2⟩
    · contradiction
  · contradiction

private def sample (s : String) : List Located :=
  let src := s.toList.map Char.toNat
  diagnostics src ⟨0, src.length⟩

example : sample "/a{3,2}/gg" =
    [(.duplicateFlag, ⟨9, 10⟩), (.countOrder, ⟨3, 6⟩)] := by decide +kernel
example : sample "/((/g" = [(.expected, ⟨3, 3⟩)] := by decide +kernel
example : sample "/(?<>x)/" = [(.groupName, ⟨4, 4⟩)] := by decide +kernel
example : sample "/\\k<a>(?<a>x)/u" = [] := by decide +kernel
example : sample "/[z-a]/" = [(.reversedRange, ⟨2, 5⟩)] := by decide +kernel
example : sample "/[\\q{ab|cd}]/v" = [] := by decide +kernel
example : diagnostics [47, 240, 159, 141, 144, 47, 240, 144, 144, 128] ⟨0, 10⟩ =
    [(.unknownFlag, ⟨6, 10⟩)] := by decide +kernel

end Spec.TypeScript.Regex
