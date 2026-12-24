import Proofs.TypeScript.Parser.Parse
import Proofs.TypeScript.Check.Correct
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.checked

theorem parse_checked_ok_iff (src : Slice U8) (mode : token.Mode) (h32 : U32.max < Usize.max)
    (file : tree.Tree) :
    parse_checked src mode = ok (.Ok file) ↔
      parser.file.parse src mode = ok (.Ok file) ∧ check.check src file = ok (.Ok ()) := by
  obtain ⟨r, hr, hp⟩ := parser.file.result_of_spec (parser.file.parse_spec src mode h32)
  unfold parse_checked
  rw [hr, Std.bind_ok]
  cases r with
  | Err e => simp
  | Ok raw =>
    obtain ⟨_, _, _, _, hm, _⟩ := hp
    obtain ⟨result, hc, _⟩ := parser.file.result_of_spec (check.check_correct src raw hm)
    simp only
    rw [hc, Std.bind_ok]
    cases result <;> simp <;> rintro rfl <;> simp [hc]

theorem checked_trace_rebuilds_source (src : Slice U8) (mode : token.Mode)
    (h32 : U32.max < Usize.max) (file : tree.Tree) (h : parse_checked src mode = ok (.Ok file)) :
    Spec.TypeScript.rebuild (specSource src) (file.log.tokens.map specToken) = specSource src :=
  parser.file.trace_rebuilds_source src mode h32 file ((parse_checked_ok_iff src mode h32 file).mp h).1

end seedbed_typescript.checked
