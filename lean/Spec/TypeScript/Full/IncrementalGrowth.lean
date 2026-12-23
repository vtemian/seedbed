import Spec.TypeScript.EvalStability
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Initial

def PendingStable {α : Type} (x y : Reply α) : Prop :=
  (∃ r, x = .fail (.pending r)) ∨ x = y

theorem PendingStable.fixed {α : Type} {x y : Reply α}
    (h : PendingStable x y) (done : ∀ r, x ≠ .fail (.pending r)) : x = y :=
  Or.resolve_left h (fun ⟨r, hr⟩ => done r hr)

private theorem pendingException {α : Type} {x y : Reply α} :
    StableExcept (fun e => ∃ r, e = .pending r) x y ↔ PendingStable x y := by
  constructor
  · rintro (⟨_, _, ⟨r, rfl⟩, he⟩ | he)
    · exact .inl ⟨r, he⟩
    · exact .inr he
  · rintro (⟨r, he⟩ | he)
    · exact .inl ⟨_, .pending r, ⟨r, rfl⟩, he⟩
    · exact .inr he

theorem gather_pendingStable {α : Type} {step step' : Nat → Reply α}
    (h : ∀ p, PendingStable (step p) (step' p)) (pos fuel : Nat) :
    PendingStable (gather step pos fuel) (gather step' pos fuel) :=
  pendingException.mp (gather_stableExcept (fun p => pendingException.mpr (h p)) pos fuel)

theorem gatherThrough_pendingStable {α : Type} {step step' : Nat → Reply α} (done : α → Bool)
    (h : ∀ p, PendingStable (step p) (step' p)) (pos fuel : Nat) :
    PendingStable (gatherThrough done step pos fuel) (gatherThrough done step' pos fuel) :=
  pendingException.mp (gatherThrough_stableExcept done (fun p => pendingException.mpr (h p)) pos fuel)

theorem eval_pendingStable {Out owner α} (src : Source) {call call' : Call Out}
    (h : ∀ r ctx p, PendingStable (call r ctx p) (call' r ctx p))
    (ctx : Context) (pos : Nat) (term : Form Out owner α) :
    PendingStable (eval src call ctx pos term) (eval src call' ctx pos term) :=
  pendingException.mp (eval_stableExcept src
    (fun r c p => pendingException.mpr (h r c p)) ctx pos term)

variable {Out : Rule → Type} {g g' : Grammar Out}

def Fills (g g' : Grammar Out) : Prop := ∀ r body, g r = some body → g' r = some body

theorem Fills.runFrom_stable (h : Fills g g') (src : Source) (depth : Nat) (entry : Option Nat)
    (r : Rule) (ctx : Context) (pos : Nat) :
    PendingStable (runFrom g src depth entry r ctx pos) (runFrom g' src depth entry r ctx pos) :=
  pendingException.mp (runFrom_stableExcept (allow := fun e => ∃ r, e = .pending r)
    (g := g) (g' := g') h
    (fun r _ => .inl ⟨r, rfl⟩) src depth 0 (.inl rfl) entry r ctx pos)

theorem Fills.run_stable (h : Fills g g') (src : Source) (depth : Nat) (r : Rule)
    (ctx : Context) (pos : Nat) :
    PendingStable (run g src depth r ctx pos) (run g' src depth r ctx pos) :=
  h.runFrom_stable src depth none r ctx pos

theorem Fills.runFile_stable (h : Fills g g') (src : Source) (ctx : Context) (depth : Nat) :
    PendingStable (runFile g src ctx depth) (runFile g' src ctx depth) := by
  rw [runFile, runFile]
  rcases h.run_stable src depth .file ctx 0 with ⟨r, hp⟩ | he
  · rw [hp]; exact .inl ⟨r, rfl⟩
  · rw [he]; exact .inr rfl

theorem Graph.fills_restrict (g : Grammar Out) (mask : Rule → Bool) :
    Fills (Graph.restrict g mask) g := by
  intro r body h
  unfold Graph.restrict at h
  split at h
  · exact h
  · contradiction

theorem Graph.fills_widen (g : Grammar Out) {small large : Rule → Bool}
    (sub : ∀ r, small r = true → large r = true) :
    Fills (Graph.restrict g small) (Graph.restrict g large) := by
  intro r body h
  unfold Graph.restrict at h ⊢
  split at h
  next hr => rw [ite_eq_left (sub r hr)]; exact h
  · contradiction

end Spec.TypeScript.Initial

namespace Spec.TypeScript.Full

open Initial

variable {small large : Rule → Bool} {src : Source} {depth : Nat}
  {r : Rule} {ctx : Context} {pos : Nat}

theorem incremental_widen (sub : ∀ r, small r = true → large r = true) :
    Fills (incremental small) (incremental large) := by
  unfold incremental
  apply Graph.fills_widen
  intro s hs
  rcases Bool.or_eq_true_iff.mp hs with ha | he
  · exact Bool.or_eq_true_iff.mpr (.inl ha)
  · exact Bool.or_eq_true_iff.mpr (.inr (sub s he))

theorem incremental_unrestrict (small : Rule → Bool) : Fills (incremental small) grammar :=
  Graph.fills_restrict grammar (fun r => available r || small r)

theorem incremental_growth (sub : ∀ r, small r = true → large r = true)
    (done : ∀ s, run (incremental small) src depth r ctx pos ≠ .fail (.pending s)) :
    run (incremental small) src depth r ctx pos = run (incremental large) src depth r ctx pos :=
  ((incremental_widen sub).run_stable src depth r ctx pos).fixed done

theorem incremental_full (done : ∀ s, run (incremental small) src depth r ctx pos ≠ .fail (.pending s)) :
    run (incremental small) src depth r ctx pos = run grammar src depth r ctx pos :=
  ((incremental_unrestrict small).run_stable src depth r ctx pos).fixed done

theorem incremental_progress {v : Value r} {stop : Nat} {tr : Derivation}
    (strict : ranks.strict r = true) (le : pos ≤ src.length)
    (hit : run (incremental small) src depth r ctx pos = .hit v stop tr) :
    pos < stop ∧ stop ≤ src.length := by
  have done : ∀ s, run (incremental small) src depth r ctx pos ≠ .fail (.pending s) := by
    intro s
    rw [hit]
    intro eq
    cases eq
  rw [incremental_full done] at hit
  exact Ranks.run_progress grammar_checked strict le hit

theorem incremental_file_growth (sub : ∀ r, small r = true → large r = true)
    (done : ∀ s, runFile (incremental small) src ctx depth ≠ .fail (.pending s)) :
    runFile (incremental small) src ctx depth = runFile (incremental large) src ctx depth :=
  ((incremental_widen sub).runFile_stable src ctx depth).fixed done

theorem incremental_file_full (done : ∀ s, runFile (incremental small) src ctx depth ≠ .fail (.pending s)) :
    runFile (incremental small) src ctx depth = runFile grammar src ctx depth :=
  ((incremental_unrestrict small).runFile_stable src ctx depth).fixed done

end Spec.TypeScript.Full
