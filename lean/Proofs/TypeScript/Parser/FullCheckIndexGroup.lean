import Proofs.TypeScript.Parser.FullCheckPair
import Proofs.TypeScript.Check.FullIndex
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.checked

open Spec.TypeScript check_stack source_file

private theorem pair_spec {report : check.index.Report} {d : Full.IndexCheck.Report}
    (read : report.Rel d) :
    pair 202#usize report.problem report.comma ⦃ r => r.Rel d.pair ⦄ := by
  obtain ⟨problem, comma⟩ := report
  obtain ⟨first, last⟩ := d
  obtain ⟨main, extra⟩ := read
  change check.index.Diagnostic problem first at main
  cases main with
  | none => exact (WP.spec_ok _).mpr ⟨extra, .none⟩
  | @some issue s k rank span =>
    have rel : Winner (some issue) (some (k.issue s)) := by
      refine .some ⟨rank, span, ?_⟩
      rw [rank]
      exact Full.IndexCheck.priority_key k
    rw [pair, Full.IndexCheck.Report.pair]
    split
    · have lt : k.priority < 202 := by scalar_tac
      simp only [ite_eq_left lt]
      exact (WP.spec_ok _).mpr ⟨rel, extra⟩
    · have ge : ¬ k.priority < 202 := by scalar_tac
      simp only [ite_eq_right ge]
      exact (WP.spec_ok _).mpr ⟨extra, rel⟩

variable {src : Source} {file : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

theorem index_candidates_spec (all : check_view.Complete src file)
    (incoming : check_view.At src file h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n)
    (path : (check_view.projection src file).Path s fs)
    (env : Full.CheckEnv) :
    index_candidates file h info s ⦃ r => r.Exact
      (Full.IndexCheck.ranks.filterMap (Full.SyntaxCheck.issue env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ := by
  rw [index_candidates, Full.IndexCheck.ordered]
  apply WP.spec_bind (check.index.check_index_check_using all incoming hdr path)
  intro report good
  apply WP.spec_mono (pair_spec good)
  intro pair rel
  exact ⟨_, rel, rfl⟩

theorem indices_spec {env : Full.CheckEnv} {v : Full.Visit} {hits : Pair}
    (exactHits : hits.Exact (Full.IndexCheck.ranks.filterMap (Full.SyntaxCheck.issue env v))) :
    Implements env v Full.IndexCheck.ranks (indices hits) := by
  intro b a previous
  rw [indices]
  have fold := implements_pair (env := env) (v := v) (entries := Full.IndexCheck.ranks)
    (hits := ok hits) ((WP.spec_ok _).mpr exactHits) previous
  simp only [Std.bind_ok] at fold
  exact fold

end seedbed_typescript.parser.full.checked
