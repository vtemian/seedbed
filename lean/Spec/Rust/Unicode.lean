import Spec.Lexical.SourceCharacter
import Spec.Rust.UnicodeData

namespace Spec.Rust

def inRanges (code : Nat) (rs : List (Nat × Nat)) : Bool :=
  rs.any fun (lo, hi) => lo ≤ code && code ≤ hi

def xidStart (code : Nat) : Bool := inRanges code xidStartRanges

def xidContinue (code : Nat) : Bool := inRanges code xidContinueRanges

def validRanges (lower : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (lo, hi) :: rest =>
    lower ≤ lo && lo ≤ hi && hi ≤ 0x10FFFF &&
      (hi < 0xD800 || 0xDFFF < lo) && validRanges (hi + 2) rest

theorem xidStart_valid : validRanges 0 xidStartRanges = true := by decide +kernel

theorem xidContinue_valid : validRanges 0 xidContinueRanges = true := by decide +kernel

theorem inRanges_iff {code : Nat} {rs : List (Nat × Nat)} :
    inRanges code rs = true ↔ ∃ r ∈ rs, r.1 ≤ code ∧ code ≤ r.2 := by
  simp only [inRanges, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]

theorem inRanges_scalar {rs : List (Nat × Nat)} {lower code : Nat}
    (valid : validRanges lower rs = true) (hit : inRanges code rs = true) :
    Lexical.scalar_value code = true := by
  rw [inRanges_iff] at hit
  obtain ⟨r, mem, hlo, hhi⟩ := hit
  induction rs generalizing lower with
  | nil => cases mem
  | cons s rs ih =>
    obtain ⟨lo, hi⟩ := s
    simp only [validRanges, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at valid
    obtain ⟨⟨⟨_, top⟩, side⟩, rest⟩ := valid
    rcases List.mem_cons.mp mem with rfl | tail
    · have bounded : code ≤ 0x10FFFF := Nat.le_trans hhi top
      rcases side with left | right
      · have h : ¬ 0xD800 ≤ code := Nat.not_le_of_lt (Nat.lt_of_le_of_lt hhi left)
        simp [Lexical.scalar_value, bounded, h]
      · have h : ¬ code ≤ 0xDFFF := Nat.not_le_of_lt (Nat.lt_of_lt_of_le right hlo)
        simp [Lexical.scalar_value, bounded, h]
    · exact ih rest tail

private def covered : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], _ => true
  | r :: rs, ss =>
    let remaining := ss.dropWhile (fun s => s.2 < r.1)
    remaining.any (fun s => s.1 ≤ r.1 && r.2 ≤ s.2) && covered rs remaining

private theorem covered_subset {rs ss : List (Nat × Nat)} (h : covered rs ss = true) :
    ∀ r ∈ rs, ∃ s ∈ ss, s.1 ≤ r.1 ∧ r.2 ≤ s.2 := by
  induction rs generalizing ss with
  | nil => simp
  | cons r rs ih =>
    simp only [covered, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
    rw [List.forall_mem_cons]
    constructor
    · obtain ⟨s, hs, hit⟩ := h.1
      exact ⟨s, List.dropWhile_subset _ hs, hit⟩
    · intro t ht
      obtain ⟨s, hs, hit⟩ := ih h.2 t ht
      exact ⟨s, List.dropWhile_subset _ hs, hit⟩

theorem xidStart_subset :
    ∀ r ∈ xidStartRanges, ∃ s ∈ xidContinueRanges, s.1 ≤ r.1 ∧ r.2 ≤ s.2 :=
  covered_subset (by decide +kernel)

theorem xidContinue_of_start {code : Nat} (hit : xidStart code = true) :
    xidContinue code = true := by
  obtain ⟨r, hr, lo, hi⟩ := inRanges_iff.mp hit
  obtain ⟨s, hs, left, right⟩ := xidStart_subset r hr
  exact inRanges_iff.mpr ⟨s, hs, Nat.le_trans left lo, Nat.le_trans hi right⟩

private def size (rs : List (Nat × Nat)) : Nat :=
  (rs.map fun (lo, hi) => hi - lo + 1).sum

example : unicodeVersion = "17.0.0" := by decide +kernel
example : xidStartRanges.length = 691 ∧ size xidStartRanges = 145893 := by decide +kernel
example : xidContinueRanges.length = 806 ∧ size xidContinueRanges = 149221 := by decide +kernel

example : [0x41, 0x3BB, 0x11DB0].all xidStart = true := by decide +kernel

example : [0x30, 0x5F, 0x301, 0x200C, 0x200D].all
    (fun c => !xidStart c && xidContinue c) = true := by decide +kernel

example : [0x24, 0x309B, 0xD800, 0x110000].all (fun c => !xidContinue c) = true := by
  decide +kernel

end Spec.Rust
