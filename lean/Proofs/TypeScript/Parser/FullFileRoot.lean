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
      exact @Char.toNat_inj c '/'
    change (if x.code = 47#u32 then ok true else slash_loop ys) ⦃ r => r = (c :: rest).contains '/' ⦄
    simp only [eq]
    split
    · simp [‹c = '/'›]
    · simpa [List.contains_cons, Ne.symm ‹c ≠ '/'›] using slash_loop_spec ys tail
termination_by cs.length
decreasing_by simp_all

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
    simp only [FileKind.marker_cons, ← eq]
    split
    · simp
    · exact declaration_spec ys tail
termination_by cs.length
decreasing_by simp_all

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
    simp only [FileKind.authority_cons, ← eq]
    split
    · step as ⟨after, ha⟩
      step with slash_loop_spec after (h.drop ha) as ⟨b, hb⟩
      simp [hb]
    · exact authority_spec ys tail
termination_by cs.length
decreasing_by simp_all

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
      exact @Char.toNat_inj c '/'
    rw [FileKind.root_cons]
    dsimp only
    simp only [lift, Std.bind_ok]
    conv => lhs; change ite (x.code = 47#u32) _ _
    simp only [eq]
    split
    · step as ⟨okSlash, yes⟩
      rw [adjusted_false, adjusted_false, tail] at yes
      have hh : okSlash = (rest.take 1 == ['/']) := yes.trans (code_take rest ['/'] 1)
      rw [← hh]
      split
      · step as ⟨remain, hr⟩
        step with slash_loop_spec remain (tail.drop hr) as ⟨b, no⟩
        simp [no, ‹okSlash = true›]
      · simp [‹¬okSlash = true›]
    have result := authority_spec xs h
    apply WP.spec_bind (Pₘ := fun b => b = c.isAlpha)
    · split_ifs <;> rw [WP.spec_ok, Bool.eq_iff_iff, alpha] <;> scalar_tac
    rintro _ rfl
    split
    · rename_i drive
      step as ⟨colon, yes⟩
      rw [adjusted_false, adjusted_false, tail] at yes
      have hh : colon = (rest.take 2 == [':', '/']) := yes.trans (code_take rest [':', '/'] 2)
      cases colon <;> simp only [← hh, drive, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      · exact result
      · rw [WP.spec_ok]
    · simpa [‹¬c.isAlpha = true›, authority] using result

end seedbed_typescript.parser.full.file_name
