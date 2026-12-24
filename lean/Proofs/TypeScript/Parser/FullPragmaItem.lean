import Proofs.TypeScript.Parser.FullPragmaValue
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.pragma.entry

open Spec.TypeScript file_text lexeme

private theorem module_spec (src : Source) (item : token.Trivia) (xs : Slice Glyph)
    (line : Line src item xs) :
    amd_module xs item.span ⦃ r => r.map Pragma.view =
      (Full.pragmaArgument src (specTrivia item) "name").map fun value =>
        Full.Pragma.amd (specTrivia item).span (.moduleName value) ⦄ := by
  simp only [amd_module, lift, Std.bind_ok]
  step with argument_spec line "name"
    (Array.to_slice (Array.make 4#usize [110#u8, 97#u8, 109#u8, 101#u8])) rfl as ⟨value, hv⟩
  rw [← hv]
  cases value <;> simp [Pragma.view, Amd.view, specTrivia]

private theorem dependency_spec (src : Source) (item : token.Trivia) (xs : Slice Glyph)
    (line : Line src item xs) :
    amd_dependency xs item.span ⦃ r => r.map Pragma.view =
      (Full.pragmaArgument src (specTrivia item) "path").map fun path =>
        Full.Pragma.amd (specTrivia item).span
          (.dependency path (Full.pragmaArgument src (specTrivia item) "name")) ⦄ := by
  simp only [amd_dependency, lift, Std.bind_ok]
  step with argument_spec line "path"
    (Array.to_slice (Array.make 4#usize [112#u8, 97#u8, 116#u8, 104#u8])) rfl as ⟨path, hp⟩
  rw [← hp]
  cases path with
  | none => simp
  | some value =>
    step with argument_spec line "name"
      (Array.to_slice (Array.make 4#usize [110#u8, 97#u8, 109#u8, 101#u8])) rfl as ⟨key, hk⟩
    simp [Pragma.view, Amd.view, specTrivia, ← hk]

theorem one_spec (src : Slice U8) (item : token.Trivia)
    (lo : item.span.start.val ≤ item.span.stop.val)
    (hi : item.span.stop.val ≤ (specSource src).length) :
    one src item ⦃ r => r.map Pragma.view =
      Full.pragma (specSource src) (specTrivia item) ⦄ := by
  rw [Full.pragma_value]
  by_cases line : item.kind = .LineComment
  case neg =>
    have absent : Full.pragmaName (specSource src) (specTrivia item) = none := by
      cases eq : Full.pragmaName (specSource src) (specTrivia item) with
      | none => rfl
      | some v =>
        have := Full.pragmaName_line eq
        cases h : item.kind <;> simp_all [specTrivia, specTriviaKind]
    rw [absent]
    cases h : item.kind <;> simp_all [one]
  simp only [one, line, Std.bind_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  step with units_spec src item.span false lo hi as ⟨chars, safe, textEq⟩
  let xs := alloc.vec.Vec.deref chars
  have deref : xs.val = chars.val := by simp [xs, alloc.vec.Vec.deref]
  have same : letters xs = Full.pragmaText (specSource src) (specTrivia item) := by
    have idConvert : convert false = id := by funext x; simp [convert]
    simp [letters, deref, textEq, idConvert, Full.pragmaText, specTrivia, specSpan]
  have kind : (specTrivia item).kind = .lineComment := by simp [specTrivia, specTriviaKind, line]
  have valid : Line (specSource src) item xs := ⟨kind, hi, deref.symm ▸ safe, same⟩
  simp only [lift, Std.bind_ok]
  step with directive_spec (specSource src) (specTrivia item) xs kind same as ⟨d, hd⟩
  rw [hd]
  cases Full.pragmaName (specSource src) (specTrivia item) with
  | none => simp [lexeme.select]
  | some k =>
    cases k with
    | reference =>
      step with reference_spec src item xs valid as ⟨r, hr⟩
      simp [Pragma.view, hr, specTrivia]
    | amdModule => exact module_spec (specSource src) item xs valid
    | amdDependency => exact dependency_spec (specSource src) item xs valid

end seedbed_typescript.parser.full.pragma.entry
