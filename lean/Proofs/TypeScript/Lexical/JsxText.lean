import Proofs.TypeScript.Lexical.JsxBoundary
import Proofs.TypeScript.Lexical.JsxStep
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.jsx

open Spec.TypeScript

def specText (t : JsxText) : Spec.TypeScript.JsxText :=
  ⟨specSpan t.span, t.all_white_spaces⟩

private theorem text_run_loop_spec (src : Slice U8) (pos : Usize) (state : JsxSpace) :
    text_run_loop src pos state ⦃ r => specLex (fun p => (p.1.val, specSpace p.2)) r =
      jsxTextRun (specSource src) pos.val (specSpace state) ⦄ := by
  rw [text_run_loop, jsxTextRun]
  step as ⟨entry, he⟩
  rw [← he]
  rcases entry with (_ | unit) | err <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      specLex, specStep]
  have hv := jsxTextStep_valid he.symm
  step as ⟨next, hn⟩
  rw [← hn]
  exact text_run_loop_spec src unit.next next
termination_by (specSource src).length - pos.val
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hv.1 hv.2) hv.1

@[step]
theorem scan_jsx_text_spec (src : Slice U8) (pos : Usize) :
    scan_jsx_text src pos ⦃ r => specLex (Option.map specText) r =
      jsxText (specSource src) pos.val ⦄ := by
  unfold scan_jsx_text jsxText
  step as ⟨delim, hd⟩
  rw [← hd]
  cases delim with
  | some => simp [specLex]
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Option.map_none, text_run]
    step with text_run_loop_spec src pos .Horizontal as ⟨entry, he⟩
    erw [← he]
    rcases entry with ⟨stop, state⟩ | err <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        specLex, UScalar.eq_equiv]
    split <;> cases state <;> simp [specSpace, specText, specSpan]

theorem jsx_text_boundary (src : Slice U8) (pos : Usize) :
    scan_jsx_text src pos ⦃ r => ∀ t, r = .Ok (some t) →
      t.span.start = pos ∧ pos.val < t.span.stop.val ∧ t.span.stop.val ≤ (specSource src).length ∧
        jsxTextStep (specSource src) t.span.stop.val = .ok none ⦄ := by
  apply WP.spec_mono (scan_jsx_text_spec src pos)
  rintro _ h t rfl
  obtain ⟨hs, hp⟩ := jsxText_valid h.symm
  exact ⟨UScalar.eq_of_val_eq hs, hp⟩

theorem jsx_text_whitespace (src : Slice U8) (pos : Usize) (hp : 0 < pos.val) :
    scan_jsx_text src pos ⦃ r => ∀ t, r = .Ok (some t) →
      ∃ final vs, JsxSteps (specSource src) pos.val .horizontal t.span.stop.val final vs ∧
        (t.all_white_spaces = true ↔
          (∀ v ∈ vs, v ∈ whiteSpaceCodes ∨ v ∈ lineTerminatorCodes.map Prod.snd) ∧
          ∃ v ∈ vs, v ∈ lineTerminatorCodes.map Prod.snd) ⦄ := by
  apply WP.spec_mono (scan_jsx_text_spec src pos)
  rintro _ h t rfl
  exact jsxText_whitespace hp h.symm

theorem jsx_text_error (src : Slice U8) (pos : Usize) :
    scan_jsx_text src pos ⦃ r => ∀ e, r = .Err e →
      jsxDelimiter (specSource src) pos.val = none ∧
      ∃ last s vs, JsxSteps (specSource src) pos.val .horizontal last s vs ∧
        jsxTextStep (specSource src) last = .error (specLexError e) ⦄ := by
  apply WP.spec_mono (scan_jsx_text_spec src pos)
  rintro _ h e rfl
  exact jsxText_error.mp h.symm

end seedbed_typescript.scanner.jsx
