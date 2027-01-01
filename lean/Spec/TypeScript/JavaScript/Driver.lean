import Spec.TypeScript.Full.DriverComplete
import Spec.TypeScript.JavaScript.AngleExamples

namespace Spec.TypeScript.JavaScript

open Full (driverRules incremental)

theorem driver_run (lang : Language) (src : Source) (depth : Nat) :
    Full.Read.run (incremental driverRules) ⟨src, none, lang⟩ depth =
      Initial.run (grammar lang) src depth := by
  rw [Full.driver_grammar, Full.Read.run_plain]
  rfl

theorem driver_typescript (src : Source) (depth : Nat) :
    Full.Read.run (incremental driverRules) ⟨src, none, .typescript⟩ depth =
      Initial.run Full.grammar src depth := by
  rw [driver_run, typescript]

theorem driver_comparisons (goal : SourceType) (mode : Mode) :
    Angle.view (Full.Read.run (incremental driverRules)
      ⟨Initial.ascii "f<T>(x)", none, .javascript goal⟩ 96 .expression (.root mode) 0) =
      some Angle.comparisons := by
  rw [driver_run]
  exact Angle.javascript_comparisons goal mode

end Spec.TypeScript.JavaScript
