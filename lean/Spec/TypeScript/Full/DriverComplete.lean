import Spec.TypeScript.Full.DriverClosure

namespace Spec.TypeScript.Full

theorem driver_covers_grammar : CoversGrammar driverRules := by
  intro r
  cases r <;> rfl

theorem driver_grammar : incremental driverRules = grammar :=
  driver_covers_grammar.eq

theorem driver_graph_closed : Initial.Graph.closed grammar (activeRules driverRules) = true :=
  driver_covers_grammar.closed

end Spec.TypeScript.Full
