import Proofs.TypeScript.Parser.FullHintExtra
import Proofs.TypeScript.Parser.FullSignalHints
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_hints

open Spec.TypeScript

theorem hints_spec : ItemSpec := by
  intro src batch x table d s e h32 seen log valid
  rw [hints, slice_hints (log := batch.log) (span := x.tokens) e.item valid.observed]
  apply WP.spec_bind (candidates_spec batch.log x.tokens log valid.bound)
  intro found eq
  rw [eq, Full.hintFinish]
  simp only [flags, Bool.false_or]
  cases word : (trace.report (slice batch.log x.tokens)).tokens.any (fun t => t.kind == .kwImport) with
  | false =>
    simp [empty_eq, HintPost, Hints.view]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (file.mode_spec batch.kind)
    intro mode hm
    apply WP.spec_bind (file_module.hints_spec (s := s) seen valid.node.2.2 mode)
    intro direct found
    rw [← hm] at found
    rw [← found]
    cases direct with
    | mk dynamic metaHint =>
      cases dynamic with
      | true => exact (WP.spec_ok _).mpr rfl
      | false =>
        cases angle : (trace.report (slice batch.log x.tokens)).tokens.any
            (fun t => t.kind == .less || t.kind == .leftShift) with
        | false => exact (WP.spec_ok _).mpr rfl
        | true =>
          apply WP.spec_bind (extra_spec src batch x d (s := s) h32 log valid)
          intro answer post
          cases answer with
          | Err => exact (WP.spec_ok _).mpr post
          | Ok result =>
            rw [WP.spec_ok]
            change result = (trace.stops (slice batch.log x.tokens)).any
              (testAt src batch x e.item.pass) at post
            simp [HintPost, Hints.view, Full.ImportHints.merge, post, testAt]

end seedbed_typescript.parser.full.file_hints
