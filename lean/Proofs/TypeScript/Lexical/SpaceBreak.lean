import Proofs.TypeScript.Lexical.SpaceRun
import Spec.TypeScript.Lexical.Run

namespace Spec.TypeScript

private def ExcludesLines (bytes : Source) : Prop :=
  ∀ k ∈ List.range bytes.length, ∀ t ∈ lineTerminators,
    ¬ (bytes.drop k <+: t.2 ∨ t.2 <+: bytes.drop k)

private theorem space_excludes_lines : ∀ c ∈ whiteSpaceCodes, ExcludesLines (Lexical.utf8 c) := by
  unfold ExcludesLines
  decide +kernel

private theorem no_line_of_prefix {src bytes : Source} {pos i : Nat}
    (hs : ExcludesLines bytes) (hp : bytes <+: src.drop pos)
    (lo : pos ≤ i) (hi : i < pos + bytes.length) : lineTerminatorSequence src i = none := by
  have hk : i - pos ∈ List.range bytes.length := List.mem_range.mpr (by scalar_tac)
  have hd : bytes.drop (i - pos) <+: src.drop i := by
    rw [List.prefix_iff_eq_take.mp hp, List.drop_take, List.drop_drop, Nat.add_sub_of_le lo]
    exact List.take_prefix _ _
  apply (lineTerminatorSequence_none src i).mpr
  intro label bs hb
  rw [← Option.not_isSome_iff_eq_none, matchBytes_suffix, List.isPrefixOf_iff_prefix]
  intro hm
  exact hs _ hk _ hb (List.prefix_or_prefix_of_prefix hd hm)

theorem SpacePrefix.no_line {src : Source} {pos stop i : Nat} (h : SpacePrefix src pos stop)
    (lo : pos ≤ i) (hi : i < stop) : lineTerminatorSequence src i = none := by
  induction h with
  | empty => exact False.elim (Nat.not_lt_of_ge lo hi)
  | @cons p q stop first rest ih =>
    rcases Nat.lt_or_ge i q with hq | hq
    · obtain ⟨c, hs, hc⟩ := matchScalar_some_iff.mp first
      obtain ⟨_, hp, rfl⟩ := sourceCharacter_scalar.mp hs
      exact no_line_of_prefix (space_excludes_lines c hc) hp lo hq
    · exact ih hq hi

private theorem no_line_of_match {src bytes : Source} {pos stop i : Nat}
    (hs : ExcludesLines bytes) (hm : matchBytes src pos bytes = some stop)
    (lo : pos ≤ i) (hi : i < stop) : lineTerminatorSequence src i = none := by
  have hp : bytes <+: src.drop pos := by
    rw [← List.isPrefixOf_iff_prefix, ← matchBytes_suffix, hm]
    rfl
  rw [(matchBytes_bounds hm).1] at hi
  exact no_line_of_prefix hs hp lo hi

theorem delimiter_no_line {src : Source} {pos stop i a b : Nat}
    (ha : a = 47 ∨ a = 42) (hb : b = 47 ∨ b = 42)
    (hm : matchBytes src pos [a, b] = some stop) (lo : pos ≤ i) (hi : i < stop) :
    lineTerminatorSequence src i = none := by
  refine no_line_of_match ?_ hm lo hi
  unfold ExcludesLines
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide +kernel

theorem hashbang_no_line {src : Source} {pos stop i : Nat}
    (hm : matchBytes src pos [35, 33] = some stop) (lo : pos ≤ i) (hi : i < stop) :
    lineTerminatorSequence src i = none :=
  no_line_of_match (by unfold ExcludesLines; decide +kernel) hm lo hi

theorem bom_no_line {src : Source} {pos stop i : Nat}
    (hm : matchBytes src pos [239, 187, 191] = some stop) (lo : pos ≤ i) (hi : i < stop) :
    lineTerminatorSequence src i = none :=
  no_line_of_match (by unfold ExcludesLines; decide +kernel) hm lo hi

end Spec.TypeScript
