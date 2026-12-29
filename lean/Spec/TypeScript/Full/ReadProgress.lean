import Spec.TypeScript.Full.ReadRun
import Spec.TypeScript.JSDocGrowth

namespace Spec.TypeScript.Full.Read

open Initial
open JavaScript (specialize)

variable {Out : Rule → Type} {g : Grammar Out} {src : Input} {depth : Nat}
  {r : Rule} {ctx : Context} {pos stop : Nat} {tr : Derivation}

def Input.physical (src : Input) (mode : Mode) (tr : Derivation) : Derivation :=
  match src.entry with
  | none => tr
  | some _ => Doc.expandTrace src.bytes mode tr

theorem run_hit {v : Out r} (hit : run g src depth r ctx pos = .hit v stop tr) :
    runFrom (specialize src.language g) src.bytes depth src.entry r ctx pos =
      .hit v stop (src.physical ctx.mode tr) := by
  rcases src with ⟨bytes, _ | start, lang⟩
  · rw [run_plain] at hit
    exact hit
  · rw [run_some] at hit
    exact Doc.run_hit hit

theorem run_fail_iff {why : Failure} :
    runFrom (specialize src.language g) src.bytes depth src.entry r ctx pos = .fail why ↔
      run g src depth r ctx pos = .fail why := by
  rcases src with ⟨bytes, _ | start, lang⟩
  · rw [run_plain]
    rfl
  · rw [run_some]
    exact Doc.run_fail_iff

theorem run_hit_le {v : Out r} (hit : run g src depth r ctx pos = .hit v stop tr) : pos ≤ stop :=
  Initial.runFrom_hit_le (run_hit hit)

theorem run_progress {d : Ranks} {v : Out r} (valid : ∀ s, d.checked g s = true)
    (strict : d.strict r = true) (le : pos ≤ src.length)
    (hit : run g src depth r ctx pos = .hit v stop tr) :
    pos < stop ∧ stop ≤ src.length :=
  Doc.run_progress (fun s => (JavaScript.specialize_checked src.language d g s).trans (valid s))
    strict le (run_hit hit)

end Spec.TypeScript.Full.Read
