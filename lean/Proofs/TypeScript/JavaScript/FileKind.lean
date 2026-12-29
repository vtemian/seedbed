import Proofs.TypeScript.Parser.FullFileName
import Spec.TypeScript.JavaScript.FileKind
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.javascript

open Spec.TypeScript file_text file_name

def FileKind.spec : FileKind → JavaScript.FileKind
  | .Js => .js
  | .Mjs => .mjs
  | .Cjs => .cjs
  | .Jsx => .jsx

def SourceType.spec : SourceType → JavaScript.SourceType
  | .Script => .script
  | .Module => .module

theorem javascript_source_type_spec (kind : FileKind) (base : SourceType) :
    kind.source_type base ⦃ r => r.spec = kind.spec.sourceType base.spec ⦄ := by
  cases kind <;> cases base <;> rw [FileKind.source_type, WP.spec_ok] <;> rfl

theorem javascript_scanner_mode_spec (kind : FileKind) :
    kind.scanner_mode ⦃ r => specMode r = kind.spec.scannerMode ⦄ := by
  cases kind <;> rw [FileKind.scanner_mode, WP.spec_ok] <;> rfl

private theorem classify_spec (xs : Slice Glyph) {cs : List Char} (h : Represents xs cs) :
    classify xs ⦃ r => r.map FileKind.spec = JavaScript.FileKind.classify cs ⦄ := by
  simp only [classify, JavaScript.FileKind.classify, lift, Std.bind_ok]
  step with basename_spec xs h as ⟨base, baseEq⟩
  step as ⟨b0, hb0⟩
  have e0 : b0 = ".js".toList.isSuffixOf (Spec.TypeScript.FileKind.basename cs) := by
    rw [hb0, baseEq]
    exact code_suffix _ ".js".toList
  rw [← e0]
  split
  · rw [WP.spec_ok]; rfl
  step as ⟨b1, hb1⟩
  have e1 : b1 = ".mjs".toList.isSuffixOf (Spec.TypeScript.FileKind.basename cs) := by
    rw [hb1, baseEq]
    exact code_suffix _ ".mjs".toList
  rw [← e1]
  split
  · rw [WP.spec_ok]; rfl
  step as ⟨b2, hb2⟩
  have e2 : b2 = ".cjs".toList.isSuffixOf (Spec.TypeScript.FileKind.basename cs) := by
    rw [hb2, baseEq]
    exact code_suffix _ ".cjs".toList
  rw [← e2]
  split
  · rw [WP.spec_ok]; rfl
  step as ⟨b3, hb3⟩
  have e3 : b3 = ".jsx".toList.isSuffixOf (Spec.TypeScript.FileKind.basename cs) := by
    rw [hb3, baseEq]
    exact code_suffix _ ".jsx".toList
  rw [← e3]
  split <;> rw [WP.spec_ok] <;> rfl

private theorem codes_of_bytes (src : Source) (fuel p : Nat) :
    let decoded := Spec.Lexical.characters.go fuel src
    ((Full.pragmaChars p decoded).map (convert true)).map Full.PragmaChar.code =
      (decoded.map fun x => if Char.ofNat x.1 = '\\' then '/' else Char.ofNat x.1).map Char.toNat := by
  induction fuel generalizing src p with
  | zero => rfl
  | succ fuel ih =>
    dsimp only [Spec.Lexical.characters.go]
    cases h : Spec.Lexical.decode src with
    | none => rfl
    | some pair =>
      obtain ⟨c, width⟩ := pair
      have scalar := (Spec.Lexical.decode_sound _ _ _ h).1
      have valid : c.isValidChar := by
        simp [Spec.Lexical.scalar_value] at scalar
        unfold Nat.isValidChar
        scalar_tac
      have raw : (Char.ofNat c).toNat = c := by
        simp [Char.ofNat, valid, Char.toNat, Char.ofNatAux]
      have slash : Char.ofNat c = '\\' ↔ c = 92 := by
        rw [← Char.toNat_inj, raw]
        rfl
      have rest := ih (src.drop width) (p + width)
      dsimp only at rest
      simp only [Full.pragmaChars, List.map_cons, rest]
      by_cases eq : c = 92 <;> simp [convert, slash, eq, raw]

theorem javascript_of_name_spec (src : Slice U8) :
    of_name src ⦃ kind => kind.map FileKind.spec = JavaScript.FileKind.ofBytes (specSource src) ⦄ := by
  unfold of_name JavaScript.FileKind.ofBytes
  step as ⟨r, hr⟩
  rw [← hr]
  cases r with
  | Err => rw [WP.spec_ok]; rfl
  | Ok _ =>
    step with units_spec src ⟨0#usize, Slice.len src⟩ true (Nat.zero_le _)
      (by simp [specSource]) as ⟨xs, _, eq⟩
    let path := String.ofList ((Spec.Lexical.characters (specSource src)).map fun x => Char.ofNat x.1)
    have rel : Represents (alloc.vec.Vec.deref xs) (Spec.TypeScript.FileKind.pathChars path) := by
      have deref : (alloc.vec.Vec.deref xs).val = xs.val := by simp [alloc.vec.Vec.deref]
      have len : (Slice.len src).val = (specSource src).length := by simp [specSource]
      simp only [Represents, codes, letters, deref, eq, specSpan, Span.bytes, len,
        show (0#usize).val = 0 from rfl, List.drop_zero, Nat.sub_zero, List.take_length,
        Spec.TypeScript.FileKind.pathChars, path, String.toList_ofList]
      simpa only [Spec.Lexical.characters, List.map_map, Function.comp_def] using
        codes_of_bytes (specSource src) (specSource src).length 0
    exact classify_spec _ rel

theorem of_bytes_text (path : String) :
    JavaScript.FileKind.ofBytes (Spec.Lexical.utf8_text path) = JavaScript.FileKind.ofName path := by
  have text := codes_of_text path.toList 0
  simp [JavaScript.FileKind.ofBytes, validateUtf8, utf8End, Spec.Lexical.utf8_text, text.1, text.2.2]

theorem javascript_disjoint_spec (src : Slice U8) (path : String)
    (enc : specSource src = Spec.Lexical.utf8_text path) :
    of_name src ⦃ js => file_name.of_name src ⦃ ts => js ≠ none → ts = none ⦄ ⦄ := by
  apply WP.spec_mono (javascript_of_name_spec src)
  intro js hj
  apply WP.spec_mono (file_name.of_name_spec src path enc)
  intro ts ht hit
  rw [enc, of_bytes_text] at hj
  have accepted : JavaScript.FileKind.ofName path ≠ none := by simpa [← hj] using hit
  rw [JavaScript.FileKind.disjoint path accepted] at ht
  simpa using ht

end seedbed_typescript.parser.full.javascript
