import Proofs.TypeScript.Parser.TokenEq
import Proofs.TypeScript.Parser.Parse
import Proofs.TypeScript.Lexical.Scan
import Spec.TypeScript.Full.ImportHints
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_hints

open Spec.TypeScript

def Hints.view (x : Hints) : Full.ImportHints := ⟨x.dynamic, x.import_meta⟩

def Hints.combine (x y : Hints) : Hints :=
  ⟨x.dynamic || y.dynamic, x.import_meta || y.import_meta⟩

theorem merge_eq (x y : Hints) : merge x y = ok (x.combine y) := by
  cases x with
  | mk d m => cases d <;> cases m <;> simp [merge, Hints.combine]

theorem Hints.view_combine (x y : Hints) :
    (x.combine y).view = x.view.merge y.view := rfl

theorem empty_eq : empty = ok ⟨false, false⟩ := rfl

theorem defer_spec (src : Slice U8) (mode : token.Mode) (stop : Usize) :
    «defer» src mode stop ⦃ r => r = Full.deferCall (specSource src) (specMode mode) stop.val ⦄ := by
  unfold «defer» Full.deferCall
  apply WP.spec_bind (scanner.scan_correct src stop .Normal mode)
  intro x hs
  simp only [specGoal] at hs
  rw [← hs]
  cases x with
  | Err => exact (WP.spec_ok _).mpr rfl
  | Ok x =>
    simp only [specScan, specToken]
    cases x.kind <;> exact (WP.spec_ok _).mpr rfl

theorem defer_eq (src : Slice U8) (mode : token.Mode) (stop : Usize) :
    «defer» src mode stop = ok (Full.deferCall (specSource src) (specMode mode) stop.val) := by
  obtain ⟨_, eq, rfl⟩ := parser.file.result_of_spec (defer_spec src mode stop)
  exact eq

end seedbed_typescript.parser.full.file_hints
