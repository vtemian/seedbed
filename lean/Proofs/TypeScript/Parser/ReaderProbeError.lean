import Proofs.TypeScript.Parser.ParserProbe
import Spec.TypeScript.Full.ReadProbe
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.reader

open Spec.TypeScript

theorem probe_error_spec (src : Input) [src.Fresh] (pos : Usize) (mode : token.Mode)
    {m : Mode} {e : Diagnostic} (hm : m = specMode mode) (hp : pos.val ≤ (specSource src.src).length)
    (hs : Full.Read.scan src.spec pos.val .normal m = .error e) :
    probe src pos mode ⦃ next => next.val = Full.Read.probe src.spec pos.val m ∧
      next.val ≤ (specSource src.src).length ∧
      Initial.scan (specSource src.src) next.val .normal m = .error e ⦄ := by
  subst m
  apply WP.spec_mono (probe_spec src pos mode)
  intro next he
  refine ⟨he, ?_, ?_⟩
  · rw [he]
    exact (Full.Read.probe_bounds (src := src.spec) (specMode mode) hp).2
  · rw [he]
    exact Full.Read.scan_error_probed (src := src.spec) (goal := .normal)
      (mode := specMode mode) (by decide) hs

end seedbed_typescript.parser.reader
