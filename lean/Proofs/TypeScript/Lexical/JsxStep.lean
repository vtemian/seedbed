import Proofs.TypeScript.Lexical.ScanConflict
import Proofs.TypeScript.Lexical.SpaceClass
import Spec.TypeScript.Lexical.JsxText
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.jsx

open Spec.TypeScript

def specSpace : JsxSpace → Spec.TypeScript.JsxSpace
  | .Horizontal => .horizontal
  | .Multiline => .multiline
  | .Text => .text

def specStep (s : utf8.ScalarStep) := (s.value.val, s.next.val)

@[step]
theorem add_space_spec (state : JsxSpace) (pos : Usize) (value : U32) :
    add_space state pos value ⦃ r => specSpace r = (specSpace state).add pos.val value.val ⦄ := by
  unfold add_space
  cases state <;> simp [specSpace, Spec.TypeScript.JsxSpace.add, lineTerminatorCodes]
  all_goals split <;> simp_all [space.u32_eq_iff] <;> try (intros; contradiction)
  all_goals
    have hn : ¬ (value.val = 10 ∨ value.val = 13 ∨ value.val = 8232 ∨ value.val = 8233) := by
      simp only [not_or]
      exact ⟨by assumption, by assumption, by assumption, by assumption⟩
    rw [ite_eq_right hn]
    step as ⟨white, hw⟩
    split_ifs <;> simp_all [UScalar.eq_equiv]
    scalar_tac

@[step]
theorem text_step_spec (src : Slice U8) (pos : Usize) :
    text_step src pos ⦃ r => specLex (Option.map specStep) r =
      jsxTextStep (specSource src) pos.val ⦄ := by
  unfold text_step jsxTextStep
  step as ⟨entry, he⟩
  rw [← he]
  rcases entry with ((_ | s) | err) <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      specLex, specLexError, utf8.specCharacter, space.u32_eq_iff]
  split
  · simp
  split
  · step as ⟨marker, hm⟩
    rw [← hm]
    cases marker <;> simp
  · split_ifs <;> simp [specStep]

end seedbed_typescript.scanner.jsx
