import Spec.TypeScript.EvalStability

namespace Spec.TypeScript.Initial

def Stable {α : Type} (x y : Reply α) : Prop := x = .fail .exhausted ∨ x = y

private theorem depthException {α : Type} {x y : Reply α} :
    StableExcept (· = .exhausted) x y ↔ Stable x y := by
  constructor
  · rintro (⟨_, _, rfl, he⟩ | he)
    · exact .inl he
    · exact .inr he
  · rintro (he | he)
    · exact .inl ⟨_, .exhausted, rfl, he⟩
    · exact .inr he

theorem gather_stable {α : Type} {step step' : Nat → Reply α} (h : ∀ p, Stable (step p) (step' p))
    (pos fuel : Nat) : Stable (gather step pos fuel) (gather step' pos fuel) :=
  depthException.mp (gather_stableExcept (fun p => depthException.mpr (h p)) pos fuel)

theorem gatherThrough_stable {α : Type} {step step' : Nat → Reply α} (done : α → Bool)
    (h : ∀ p, Stable (step p) (step' p)) (pos fuel : Nat) :
    Stable (gatherThrough done step pos fuel) (gatherThrough done step' pos fuel) :=
  depthException.mp (gatherThrough_stableExcept done (fun p => depthException.mpr (h p)) pos fuel)

theorem eval_stable {Out owner α} (src : Source) {call call' : Call Out}
    (h : ∀ r ctx p, Stable (call r ctx p) (call' r ctx p))
    (ctx : Context) (pos : Nat) (term : Form Out owner α) :
    Stable (eval src call ctx pos term) (eval src call' ctx pos term) :=
  depthException.mp (eval_stableExcept src
    (fun r c p => depthException.mpr (h r c p)) ctx pos term)

theorem runFrom_stable {Out} (grammar : Grammar Out) (src : Source) (depth extra : Nat)
    (entry : Option Nat) (r : Rule) (ctx : Context) (pos : Nat) :
    Stable (runFrom grammar src depth entry r ctx pos)
      (runFrom grammar src (depth + extra) entry r ctx pos) :=
  depthException.mp (runFrom_stableExcept (allow := (· = .exhausted))
    (g := grammar) (g' := grammar)
    (fun _ _ h => h) (fun _ h => .inr h) src depth extra (.inr rfl) entry r ctx pos)

theorem run_stable {Out} (grammar : Grammar Out) (src : Source) (depth extra : Nat)
    (r : Rule) (ctx : Context) (pos : Nat) :
    Stable (run grammar src depth r ctx pos) (run grammar src (depth + extra) r ctx pos) :=
  runFrom_stable grammar src depth extra none r ctx pos

theorem run_mono {Out} {grammar : Grammar Out} {src : Source} {depth more : Nat}
    {r : Rule} {ctx : Context} {pos : Nat} (hd : depth ≤ more)
    (h : run grammar src depth r ctx pos ≠ .fail .exhausted) :
    run grammar src more r ctx pos = run grammar src depth r ctx pos := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hd
  exact ((run_stable grammar src depth extra r ctx pos).resolve_left h).symm

theorem runFile_mono {Out} {grammar : Grammar Out} {src : Source} {ctx : Context} {depth more : Nat}
    (hd : depth ≤ more) (h : runFile grammar src ctx depth ≠ .fail .exhausted) :
    runFile grammar src ctx more = runFile grammar src ctx depth := by
  have hn : run grammar src depth .file ctx 0 ≠ .fail .exhausted := by
    intro he
    exact h (by rw [runFile, he])
  rw [runFile, runFile, run_mono hd hn]

end Spec.TypeScript.Initial
