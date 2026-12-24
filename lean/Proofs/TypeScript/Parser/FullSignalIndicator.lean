import Proofs.TypeScript.Parser.FullSignalChoice
import Proofs.TypeScript.Parser.FullSignalInspect
import Proofs.TypeScript.Parser.FullItems
import Spec.TypeScript.Full.SourceFile
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_module

open Spec.TypeScript
open Spec.TypeScript.Full.FileSignal (selectedIndicator selectedIndicator_cons
  selectedIndicator_nil selectedIndicator_initial)

variable {src : Source} {s : Parser} {t : Table}

private theorem roots_steps (xs : Items) (i : Usize) (prior : Option NodeId)
    (seen : Scanned src s t) {ns : List Full.Node}
    (read : Resolved src s (xs.values.val.drop i.val) ns) :
    roots_loop t xs i prior ⦃ r =>
      r.map (resolve (decode src s.nodes.val)) =
        selectedIndicator src (prior.map (resolve (decode src s.nodes.val))) ns ⦄ := by
  unfold roots_loop
  simp only []
  split
  · have hi : i.val < xs.values.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons hi] at read
    obtain ⟨v, vs, head, tail, rfl⟩ := resolved_cons read
    step as ⟨id, hid⟩
    rw [← hid] at head
    rw [get_eq, Std.bind_ok, selectedIndicator_cons, ← seen id v head]
    simp only [Row.view]
    by_cases h : (lookup t id).explicit = true
    · simp only [h, ↓reduceIte, WP.spec_ok, Option.map_some, head]
    · simp only [ite_eq_right h, first_eq, Std.bind_ok]
      step as ⟨j, hj⟩
      rw [← hj] at tail
      apply WP.spec_mono (roots_steps xs j (prior <|> (lookup t id).tree.meta) seen tail)
      intro result eq
      rw [view_first] at eq
      simpa [h, Flow.view] using eq
  · rw [List.drop_eq_nil_of_le (by scalar_tac)] at read
    cases read
    simp only [WP.spec_ok, List.reverse_nil, selectedIndicator_nil]
termination_by xs.values.val.length - i.val
decreasing_by scalar_decr_tac

theorem roots_spec (seen : Scanned src s t) (statements : Items) {ns : List Full.Node}
    (read : Resolved src s statements.values.val ns) :
    roots t statements ⦃ answer =>
      resolveOptional (decode src s.nodes.val) answer =
        some (Full.fileModuleIndicator src ns) ⦄ := by
  apply WP.spec_mono (roots_steps statements 0#usize none seen read)
  intro answer eq
  apply resolves
  exact eq.trans (selectedIndicator_initial _ _)

theorem indicator_spec (src : Slice U8) (s : Parser) (statements : Items)
    {ns : List Full.Node} (read : Resolved (specSource src) s statements.values.val ns) :
    indicator src s statements ⦃ answer =>
      resolveOptional (decode (specSource src) s.nodes.val) answer =
        some (Full.fileModuleIndicator (specSource src) ns) ⦄ := by
  unfold indicator
  step with scan_spec inspect_spec inspect_total src s as ⟨t, seen⟩
  exact roots_spec seen statements read

theorem source_indicator_spec (src : Slice U8) (s : Parser) (statements : Items)
    {kind : Spec.TypeScript.FileKind} (f : Full.SourceFile (specSource src) kind)
    (read : Resolved (specSource src) s statements.values.val f.statements) :
    indicator src s statements ⦃ answer =>
      resolveOptional (decode (specSource src) s.nodes.val) answer = some f.indicator ⦄ :=
  indicator_spec src s statements read

end seedbed_typescript.parser.full.file_module
