import Spec.TypeScript.NoPending
import Spec.TypeScript.Full.DriverRun

namespace Spec.TypeScript.Full

open Initial

def activeRules (extra : Rule → Bool) (r : Rule) : Bool := available r || extra r

def CoversGrammar (extra : Rule → Bool) : Prop :=
  ∀ r, activeRules extra r = (grammar r).isSome

variable {extra : Rule → Bool} {src : Source} {depth : Nat} {entry : Option Nat}
  {r : Rule} {ctx : Context} {pos : Nat}

theorem CoversGrammar.closed (covers : CoversGrammar extra) :
    Graph.closed grammar (activeRules extra) = true := by
  have same : activeRules extra = fun s => (grammar s).isSome := funext covers
  rw [same]
  exact grammar_closed

theorem CoversGrammar.eq (covers : CoversGrammar extra) : incremental extra = grammar := by
  funext s
  change (if activeRules extra s then grammar s else none) = grammar s
  rw [covers s]
  cases grammar s <;> rfl

theorem runFrom_incremental_closed
    (closed : Graph.closed grammar (activeRules extra) = true)
    (active : activeRules extra r = true) :
    runFrom (incremental extra) src depth entry r = runFrom grammar src depth entry r := by
  have same : ∀ s, activeRules extra s = true → grammar s = incremental extra s := by
    intro s on
    change grammar s = if activeRules extra s then grammar s else none
    rw [ite_eq_left on]
  exact (Graph.runFrom_congr closed same depth entry active).symm

theorem grammar_never_pending (present : (grammar r).isSome = true) :
    NeverPending (runFrom grammar src depth entry r ctx pos) :=
  Ranks.runFrom_never_pending grammar_checked depth entry present ctx pos

theorem closed_never_pending
    (closed : Graph.closed grammar (activeRules extra) = true)
    (active : activeRules extra r = true) :
    NeverPending (runFrom (incremental extra) src depth entry r ctx pos) := by
  rw [runFrom_incremental_closed closed active]
  obtain ⟨body, _, someBody, _⟩ := Graph.closedAt_sound (Graph.closed_iff.mp closed r active)
  apply grammar_never_pending
  rw [someBody]
  rfl

theorem CoversGrammar.never_pending (covers : CoversGrammar extra)
    (present : (grammar r).isSome = true) :
    NeverPending (runFrom (incremental extra) src depth entry r ctx pos) := by
  rw [covers.eq]
  exact grammar_never_pending present

theorem CoversGrammar.file_never_pending (covers : CoversGrammar extra) :
    NeverPending (runFile (incremental extra) src ctx depth) := by
  rw [covers.eq, runFile]
  have ok : NeverPending (run grammar src depth .file ctx 0) :=
    grammar_never_pending (r := .file) rfl
  cases h : run grammar src depth .file ctx 0 with
  | fail why => rw [h] at ok; cases why <;> exact ok
  | hit v q tr =>
    simp only
    split
    · exact True.intro
    · split <;> exact True.intro

end Spec.TypeScript.Full
