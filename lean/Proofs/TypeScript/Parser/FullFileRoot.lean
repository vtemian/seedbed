import Proofs.TypeScript.Parser.FullFileBase
import Proofs.TypeScript.Lexical.SpaceClass
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_name

open Spec.TypeScript file_text

private theorem slash_loop_spec (xs : Slice Glyph) {cs : List Char} (h : Represents xs cs) :
    slash_loop xs ⦃ r => r = cs.contains '/' ⦄ := by
  unfold slash_loop
  step as ⟨entry, he⟩
  cases entry with
  | none => rw [h.empty he, WP.spec_ok]; rfl
  | some pair =>
    obtain ⟨x, ys⟩ := pair
    obtain ⟨c, rest, rfl, key, tail⟩ := h.nonempty he
    have eq : x.code = 47#u32 ↔ c = '/' := by
      rw [scanner.space.u32_eq_iff, key]
      exact Char.toNat_inj
    simp only [eq]
    split
    · simp [‹c = '/'›]
    · simpa [List.contains_cons, ‹c ≠ '/'›] using slash_loop_spec ys tail
termination_by cs.length
decreasing_by simp

theorem declaration_spec (xs : Slice Glyph) {cs : List Char} (h : Represents xs cs) :
    declaration_loop xs ⦃ r => r = FileKind.declarationMarker cs ⦄ := by
  unfold declaration_loop
  step as ⟨entry, he⟩
  cases entry with
  | none => rw [h.empty he, WP.spec_ok]; rfl
  | some pair =>
    obtain ⟨x, ys⟩ := pair
    obtain ⟨c, rest, rfl, _, tail⟩ := h.nonempty he
    simp only [lift, Std.bind_ok]
    step as ⟨m, hm⟩
    rw [adjusted_false, adjusted_false] at hm
    have eq : m = true ↔ (c :: rest).take 3 = ['.', 'd', '.'] := by
      rw [hm, h]
      exact (congrArg (· = true) (code_take (c :: rest) ['.', 'd', '.'] 3)).to_iff.trans beq_iff_eq
    rw [FileKind.marker_cons, ← eq]
    split
    · simp
    · exact declaration_spec ys tail
termination_by cs.length
decreasing_by simp

private theorem authority_spec (xs : Slice Glyph) {cs : List Char} (h : Represents xs cs) :
    authority_loop xs ⦃ r => r = FileKind.urlAuthority cs ⦄ := by
  unfold authority_loop
  step as ⟨entry, he⟩
  cases entry with
  | none => rw [h.empty he, WP.spec_ok]; rfl
  | some pair =>
    obtain ⟨x, ys⟩ := pair
    obtain ⟨c, rest, rfl, _, tail⟩ := h.nonempty he
    simp only [lift, Std.bind_ok]
    step as ⟨m, hm⟩
    rw [adjusted_false, adjusted_false] at hm
    have eq : m = true ↔ (c :: rest).take 3 = [':', '/', '/'] := by
      rw [hm, h]
      exact (congrArg (· = true) (code_take (c :: rest) [':', '/', '/'] 3)).to_iff.trans beq_iff_eq
    rw [FileKind.authority_cons, ← eq]
    split
    · step as ⟨after, ha⟩
      step with slash_loop_spec after (h.drop ha) as ⟨b, hb⟩
      rw [WP.spec_ok, hb]
      rfl
    · exact authority_spec ys tail
termination_by cs.length
decreasing_by simp

private theorem alpha (c : Char) :
    c.isAlpha = true ↔ (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 122) := by
  simp only [Char.isAlpha, Char.isUpper, Char.isLower, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, ge_iff_le, UInt32.le_iff_toNat_le]
  rfl

theorem root_spec (xs : Slice Glyph) {cs : List Char} (h : Represents xs cs) :
    root xs ⦃ r => r = FileKind.rootOnly cs ⦄ := by
  unfold root
  step as ⟨entry, he⟩
  cases entry with
  | none => rw [h.empty he, WP.spec_ok]; rfl
  | some pair =>
    obtain ⟨x, ys⟩ := pair
    obtain ⟨c, rest, rfl, key, tail⟩ := h.nonempty he
    have eq : x.code = 47#u32 ↔ c = '/' := by
      rw [scanner.space.u32_eq_iff, key]
      exact Char.toNat_inj
    rw [FileKind.root_cons]
    simp only [eq, lift, Std.bind_ok]
    split
    · step as ⟨okSlash, yes⟩
      rw [adjusted_false, adjusted_false, tail] at yes
      have hh : okSlash = (rest.take 1 == ['/']) := yes.trans (code_take rest ['/'] 1)
      rw [← hh]
      split
      · step as ⟨remain, hr⟩
        step with slash_loop_spec remain (tail.drop hr) as ⟨b, no⟩
        simp [no, ‹okSlash = true›]
      · simp_all
    have test := alpha c
    have result := authority_spec xs h
    split
    · have drive : c.isAlpha = true := test.mpr (by scalar_tac)
      step as ⟨colon, yes⟩
      rw [adjusted_false, adjusted_false, tail] at yes
      have hh : colon = (rest.take 2 == [':', '/']) := yes.trans (code_take rest [':', '/'] 2)
      cases colon <;> simp only [← hh, drive, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      · exact result
      · rfl
    · have drive : c.isAlpha ≠ true := fun h => by have := test.mp h; scalar_tac
      simpa [drive, authority] using result

end seedbed_typescript.parser.full.file_name
