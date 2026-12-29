import Proofs.TypeScript.Parser.FullFileRelation
import Proofs.TypeScript.Parser.FullFileRoot
import Proofs.TypeScript.Parser.Parse
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_name

open Spec.TypeScript file_text

theorem classify_spec (xs : Slice Glyph) {cs : List Char} (h : Represents xs cs) :
    classify xs ⦃ r => r.map file.FileKind.spec = FileKind.classify cs ⦄ := by
  simp only [classify, FileKind.classify, lift, Std.bind_ok]
  step with basename_spec xs h as ⟨base, baseEq⟩
  step as ⟨b0, hb0⟩
  have e0 : b0 = ".d.mts".toList.isSuffixOf (FileKind.basename cs) := by
    rw [hb0, baseEq]
    exact code_suffix _ ".d.mts".toList
  rw [← e0]
  split
  · rw [WP.spec_ok]; rfl
  step as ⟨b1, hb1⟩
  have e1 : b1 = ".d.cts".toList.isSuffixOf (FileKind.basename cs) := by
    rw [hb1, baseEq]
    exact code_suffix _ ".d.cts".toList
  rw [← e1]
  split
  · rw [WP.spec_ok]; rfl
  step as ⟨b2, hb2⟩
  have e2 : b2 = ".d.ts".toList.isSuffixOf (FileKind.basename cs) := by
    rw [hb2, baseEq]
    exact code_suffix _ ".d.ts".toList
  rw [← e2]
  split
  · rw [WP.spec_ok]; rfl
  step as ⟨b3, hb3⟩
  have e3 : b3 = ".ts".toList.isSuffixOf (FileKind.basename cs) := by
    rw [hb3, baseEq]
    exact code_suffix _ ".ts".toList
  rw [← e3]
  split
  · have hm := declaration_spec base baseEq
    have hr := root_spec xs h
    obtain ⟨_, md, rfl⟩ := parser.file.result_of_spec hm
    obtain ⟨_, rt, rfl⟩ := parser.file.result_of_spec hr
    simp only [declaration, md, rt, Std.bind_ok]
    cases FileKind.declarationMarker (FileKind.basename cs) <;> cases FileKind.rootOnly cs <;>
      simp [file.FileKind.spec]
  step as ⟨b4, hb4⟩
  have e4 : b4 = ".tsx".toList.isSuffixOf (FileKind.basename cs) := by
    rw [hb4, baseEq]
    exact code_suffix _ ".tsx".toList
  rw [← e4]
  split
  · rw [WP.spec_ok]; rfl
  step as ⟨b5, hb5⟩
  have e5 : b5 = ".mts".toList.isSuffixOf (FileKind.basename cs) := by
    rw [hb5, baseEq]
    exact code_suffix _ ".mts".toList
  rw [← e5]
  split
  · rw [WP.spec_ok]; rfl
  step as ⟨b6, hb6⟩
  have e6 : b6 = ".cts".toList.isSuffixOf (FileKind.basename cs) := by
    rw [hb6, baseEq]
    exact code_suffix _ ".cts".toList
  rw [← e6]
  split
  · rw [WP.spec_ok]; rfl
  rw [WP.spec_ok]
  rfl

private theorem valid_scalar (c : Char) : Spec.Lexical.scalar_value c.toNat = true := by
  have valid : c.toNat < 0xd800 ∨ (0xdfff < c.toNat ∧ c.toNat < 0x110000) := by
    exact c.valid
  rcases valid with lo | ⟨hi, bound⟩
  · have le : c.toNat ≤ 0x10ffff := le_trans lo.le (by decide)
    simp [Spec.Lexical.scalar_value, le, Nat.not_le.mpr lo]
  · have le : c.toNat ≤ 0x10ffff := Nat.le_of_lt_succ bound
    simp [Spec.Lexical.scalar_value, le, Nat.not_le.mpr hi]

theorem codes_of_text (cs : List Char) (p : Nat) :
    let data := cs.flatMap fun c => Spec.Lexical.utf8 c.toNat
    let decoded := Spec.Lexical.characters data
    (decoded.map Prod.snd).sum = data.length ∧
      ((Full.pragmaChars p decoded).map (convert true)).map Full.PragmaChar.code =
        (cs.map fun c => if c = '\\' then '/' else c).map Char.toNat ∧
      (decoded.map fun x => Char.ofNat x.1) = cs := by
  induction cs generalizing p with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons c cs ih =>
    let bytes := Spec.Lexical.utf8 c.toNat
    let tail := cs.flatMap fun d => Spec.Lexical.utf8 d.toNat
    have dec := Spec.Lexical.decode_of_prefix (bytes ++ tail) c.toNat (valid_scalar c) ⟨tail, rfl⟩
    have charEq := Spec.Lexical.characters_of_decode _ _ _ dec
    have first : (convert true ⟨c.toNat, p⟩).code = (if c = '\\' then '/' else c).toNat := by
      have eq : c.toNat = 92 ↔ c = '\\' := @Char.toNat_inj c '\\'
      by_cases h : c = '\\' <;> simp [convert, eq, h]
    have rest := ih (p + bytes.length)
    dsimp only at rest ⊢
    rw [show (c :: cs).flatMap (fun d => Spec.Lexical.utf8 d.toNat) = bytes ++ tail from rfl,
      charEq]
    simp only [show Spec.Lexical.utf8 c.toNat = bytes from rfl, List.drop_left,
      Full.pragmaChars, List.map_cons, first, List.sum_cons, List.length_append]
    rw [rest.1, rest.2.1, rest.2.2, Char.ofNat_toNat]
    exact ⟨rfl, rfl, rfl⟩

theorem of_name_spec (src : Slice U8) (path : String) (enc : specSource src = Spec.Lexical.utf8_text path) :
    of_name src ⦃ kind => kind.map file.FileKind.spec = FileKind.ofName path ⦄ := by
  have text := codes_of_text path.toList 0
  have valid : validateUtf8 (specSource src) 0 = none := by
    unfold validateUtf8 utf8End
    rw [enc]
    simp [Spec.Lexical.utf8_text, text.1]
  unfold of_name
  step as ⟨r, hr⟩
  rw [valid] at hr
  cases r with
  | Err => contradiction
  | Ok _ =>
    step with units_spec src ⟨0#usize, Slice.len src⟩ true (Nat.zero_le _)
      (by simp [specSource]) as ⟨xs, _, eq⟩
    have rel : Represents (alloc.vec.Vec.deref xs) (FileKind.pathChars path) := by
      have deref : (alloc.vec.Vec.deref xs).val = xs.val := by simp [alloc.vec.Vec.deref]
      have zero : (0#usize).val = 0 := rfl
      simp only [Represents, codes, letters, deref, eq, specSpan, Span.bytes, zero,
        List.drop_zero, Nat.sub_zero]
      have len : (Slice.len src).val = (specSource src).length := by simp [specSource]
      rw [len, List.take_length, enc]
      exact text.2.1
    rw [FileKind.ofName_eq]
    exact classify_spec _ rel

end seedbed_typescript.parser.full.file_name
