import Spec.TypeScript.Grammar
import Spec.TypeScript.GraphStable

namespace Spec.TypeScript.Initial

theorem grammar_closed : Graph.closed grammar (fun r => (grammar r).isSome) = true := by
  decide +kernel

theorem typeGrammar_closed : Graph.closed typeGrammar (fun r => (typeGrammar r).isSome) = true := by
  decide +kernel

theorem run_typeGrammar (src : Source) (depth : Nat) (r : Rule) (h : (typeGrammar r).isSome = true) :
    run typeGrammar src depth r = run grammar src depth r := by
  apply Graph.run_congr typeGrammar_closed _ depth h
  intro s hs
  cases s <;> first | rfl | contradiction

theorem runFile_extension (g : Grammar Value) (same : ∀ s, (grammar s).isSome = true → grammar s = g s)
    (src : Source) (depth : Nat) (ctx : Context) :
    runFile grammar src ctx depth = runFile g src ctx depth :=
  Graph.runFile_congr grammar_closed same depth (by decide +kernel) ctx

end Spec.TypeScript.Initial
