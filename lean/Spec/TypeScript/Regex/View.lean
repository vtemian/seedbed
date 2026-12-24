import Spec.TypeScript.Lexical.RegexpLiteralValid
import Spec.TypeScript.Lexical.ScalarBounds
import Spec.TypeScript.Lexical.StringUnit

namespace Spec.TypeScript.Regex

structure UnitAt where
  unit : Nat
  point : Nat
  width : Nat
  span : Span
  deriving DecidableEq, Repr

private def encode (n : Nat) (s : Span) : List UnitAt :=
  match utf16 n with
  | [hi, lo] => [⟨hi, n, 2, s⟩, ⟨lo, lo, 1, s⟩]
  | _ => [⟨n, n, 1, s⟩]

private def collect (src : Source) (limit pos : Nat) : List UnitAt :=
  if _h : pos < limit then
    match _read : sourceCharacter src pos with
    | .scalar n next =>
      if next ≤ limit then encode n ⟨pos, next⟩ ++ collect src limit next else []
    | _ => []
  else []
termination_by limit - pos
decreasing_by exact Nat.sub_lt_sub_left _h (sourceCharacter_bounds _read).1

private theorem encode_span {u : UnitAt} {n : Nat} {s : Span} (h : u ∈ encode n s) :
    u.span = s := by
  unfold encode at h
  split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;> grind

private theorem collect_bounds {u : UnitAt} {src : Source} {limit pos : Nat}
    (h : u ∈ collect src limit pos) :
    pos ≤ u.span.start ∧ u.span.start < u.span.stop ∧ u.span.stop ≤ limit := by
  rw [collect.eq_def] at h
  split at h
  next hp =>
    split at h
    next n nextByte hr =>
      split at h
      next hq =>
        rcases List.mem_append.mp h with hu | hu
        · rw [encode_span hu]
          exact ⟨Nat.le_refl _, (sourceCharacter_bounds hr).1, hq⟩
        · have hstep := (sourceCharacter_bounds hr).1
          have htail := collect_bounds hu
          exact ⟨Nat.le_trans (Nat.le_of_lt hstep) htail.1, htail.2⟩
      · contradiction
    · contradiction
  · contradiction
termination_by limit - pos
decreasing_by
  apply Nat.sub_lt_sub_left
  · assumption
  · assumption

structure View where
  span : Span
  units : Array UnitAt
  deriving DecidableEq, Repr

def view (src : Source) (lo hi : Nat) : View :=
  ⟨⟨lo, hi⟩, (collect src hi lo).toArray⟩

def body (src : Source) (r : RegexpLiteral) : View :=
  view src (r.span.start + 1) r.close

def flags (src : Source) (r : RegexpLiteral) : View :=
  view src (r.close + 1) r.span.stop

def View.Valid (v : View) : Prop :=
  v.span.start ≤ v.span.stop ∧ ∀ u ∈ v.units,
    v.span.start ≤ u.span.start ∧ u.span.start < u.span.stop ∧ u.span.stop ≤ v.span.stop

theorem view_valid (src : Source) {lo hi : Nat} (h : lo ≤ hi) : (view src lo hi).Valid := by
  refine ⟨h, fun u hu => collect_bounds (src := src) ?_⟩
  simpa [view] using hu

theorem views_valid {src : Source} {pos : Nat} {r : RegexpLiteral}
    (h : regexpLiteral src pos = .ok (some r)) :
    (body src r).Valid ∧ (flags src r).Valid := by
  obtain ⟨hs, hb, hf, _⟩ := regexpLiteral_valid h
  exact ⟨view_valid src (hs.symm ▸ Nat.le_of_lt hb), view_valid src hf⟩

def beyond : Nat := 0x110000

def View.size (v : View) : Nat := v.units.size

def View.code (v : View) (i : Nat) : Nat :=
  (v.units[i]?.map UnitAt.unit).getD beyond

def View.point (v : View) (i : Nat) : Nat :=
  (v.units[i]?.map UnitAt.point).getD beyond

def View.width (v : View) (i : Nat) : Nat :=
  (v.units[i]?.map UnitAt.width).getD 1

def View.slice (v : View) (i j : Nat) : List Nat :=
  ((v.units.extract i j).toList.map UnitAt.unit)

def View.range (v : View) (i j : Nat) : Span :=
  let start := (v.units[i]?.map (·.span.start)).getD v.span.stop
  if i < j then
    let stop := (v.units[j - 1]?.map (·.span.stop)).getD v.span.stop
    ⟨start, max start stop⟩
  else ⟨start, start⟩

theorem View.range_bounds {v : View} (valid : v.Valid) (i j : Nat) :
    v.span.start ≤ (v.range i j).start ∧ (v.range i j).start ≤ (v.range i j).stop ∧
      (v.range i j).stop ≤ v.span.stop := by
  have left : v.span.start ≤ (v.units[i]?.map (·.span.start)).getD v.span.stop ∧
      (v.units[i]?.map (·.span.start)).getD v.span.stop ≤ v.span.stop := by
    cases h : v.units[i]? with
    | none => exact ⟨valid.1, Nat.le_refl _⟩
    | some u =>
      obtain ⟨a, b, c⟩ := valid.2 u (Array.mem_of_getElem? h)
      exact ⟨a, Nat.le_trans (Nat.le_of_lt b) c⟩
  have right : (v.units[j - 1]?.map (·.span.stop)).getD v.span.stop ≤ v.span.stop := by
    cases h : v.units[j - 1]? with
    | none => exact Nat.le_refl _
    | some u => exact (valid.2 u (Array.mem_of_getElem? h)).2.2
  unfold range
  split
  · exact ⟨left.1, Nat.le_max_left _ _, Nat.max_le.mpr ⟨left.2, right⟩⟩
  · exact ⟨left.1, Nat.le_refl _, left.2⟩

theorem body_before_slash {src : Source} {pos : Nat} {r : RegexpLiteral}
    (h : regexpLiteral src pos = .ok (some r)) {u : UnitAt} (hu : u ∈ (body src r).units) :
    pos < u.span.start ∧ u.span.start < u.span.stop ∧ u.span.stop ≤ r.close := by
  obtain ⟨lo, step, hi⟩ := (views_valid h).1.2 u hu
  rw [← (regexpLiteral_valid h).1]
  exact ⟨lo, step, hi⟩

private def sample := view [47, 240, 159, 141, 144, 120, 47, 117] 1 6

example : sample.slice 0 3 = [0xD83C, 0xDF50, 120] := by decide +kernel
example : sample.point 0 = 0x1F350 ∧ sample.width 0 = 2 := by decide +kernel
example : sample.range 0 1 = ⟨1, 5⟩ ∧ sample.range 1 2 = ⟨1, 5⟩ := by decide +kernel
example : sample.range 3 3 = ⟨6, 6⟩ ∧ sample.code 3 = beyond := by decide +kernel
example : (view [240, 159, 141, 144] 0 3).size = 0 := by decide +kernel

end Spec.TypeScript.Regex
