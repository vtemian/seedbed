import Spec.TypeScript.Full.IncrementalGrowth
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadProgress

namespace Spec.TypeScript.Full.Read

open Initial

theorem eval_pendingStable {Out owner α} (src : Input) {call call' : Call Out}
    (h : ∀ r ctx p, PendingStable (call r ctx p) (call' r ctx p))
    (ctx : Context) (pos : Nat) (term : Form Out owner α) :
    PendingStable (Doc.eval src.entry src.bytes call ctx pos term)
      (Doc.eval src.entry src.bytes call' ctx pos term) := by
  induction term generalizing ctx pos with
  | here | context | source | peek | numberAhead | stringAhead | malformedToken | tok | name => exact .inr rfl
  | ref r => exact h r ctx pos
  | within scope _ ih => exact ih (ctx.enter scope) pos
  | many a ih => exact gather_pendingStable (ih ctx) pos _
  | through done a ih => exact gatherThrough_pendingStable done (ih ctx) pos _
  | seq a b ia ib =>
    rw [Doc.eval, Doc.eval]
    rcases ia ctx pos with ⟨r, hr⟩ | he
    · rw [hr]; exact .inl ⟨r, rfl⟩
    rw [he]
    split
    · exact .inr rfl
    next x next first hstep =>
      rcases ib ctx next with ⟨r, hr⟩ | eq
      · rw [hr]; exact .inl ⟨r, rfl⟩
      · rw [eq]; exact .inr rfl
  | scopedSeq scope a b ia ib =>
    rw [Doc.eval, Doc.eval]
    rcases ia ctx pos with ⟨r, hr⟩ | he
    · rw [hr]; exact .inl ⟨r, rfl⟩
    rw [he]
    split
    · exact .inr rfl
    next x next first hstep =>
      rcases ib (ctx.enter (scope x)) next with ⟨r, hr⟩ | eq
      · rw [hr]; exact .inl ⟨r, rfl⟩
      · rw [eq]; exact .inr rfl
  | suffix _ _ _ ia ib =>
    rw [Doc.eval, Doc.eval]
    rcases ia ctx pos with ⟨r, hr⟩ | he
    · rw [hr]; exact .inl ⟨r, rfl⟩
    rw [he]
    split
    · exact .inr rfl
    next x next first hstep =>
      split
      · rcases ib ctx next with ⟨r, hr⟩ | eq
        · rw [hr]; exact .inl ⟨r, rfl⟩
        · rw [eq]; exact .inr rfl
      · exact .inr rfl
  | choice a b ia ib =>
    rw [Doc.eval, Doc.eval]
    rcases ia ctx pos with ⟨r, hr⟩ | he
    · rw [hr]; exact .inl ⟨r, rfl⟩
    rw [he]
    split
    · exact ib ctx pos
    · exact .inr rfl
  | tag label a ih =>
    rw [Doc.eval, Doc.eval]
    split
    · rcases ih ctx pos with ⟨r, hr⟩ | he
      · rw [hr]; exact .inl ⟨r, rfl⟩
      · rw [he]; exact .inr rfl
    · exact .inr rfl
  | map _ _ ih | guard _ _ ih | validate _ _ ih | attempt _ ih | look _ ih | observe _ ih | cut _ ih =>
    rw [Doc.eval, Doc.eval]
    rcases ih ctx pos with ⟨r, hr⟩ | he
    · rw [hr]; exact .inl ⟨r, rfl⟩
    · rw [he]; exact .inr rfl

variable {Out : Rule → Type} {g g' : Grammar Out} {src : Input} {depth : Nat}
  {r : Rule} {ctx : Context} {pos stop : Nat} {small large : Rule → Bool} {tr : Derivation}

theorem specialize_fills (lang : JavaScript.Language) (h : Fills g g') :
    Fills (JavaScript.specialize lang g) (JavaScript.specialize lang g') := by
  intro r body hb
  cases hg : g r with
  | none => simp [JavaScript.specialize, hg] at hb
  | some b =>
    unfold JavaScript.specialize at hb ⊢
    rw [h r b hg, ← hg]
    exact hb

theorem run_stable (h : Fills g g') (src : Input) (depth : Nat) (r : Rule)
    (ctx : Context) (pos : Nat) :
    PendingStable (run g src depth r ctx pos) (run g' src depth r ctx pos) := by
  rcases src with ⟨bytes, _ | start, lang⟩
  · rw [run_plain, run_plain]
    exact (specialize_fills lang h).run_stable bytes depth r ctx pos
  rw [run_some, run_some]
  have fills := specialize_fills lang h
  induction depth generalizing r ctx pos with
  | zero => exact .inr rfl
  | succ depth ih =>
    simp only [Doc.run]
    cases hg : JavaScript.specialize lang g r with
    | none => exact .inl ⟨r, rfl⟩
    | some body =>
      rw [fills r body hg]
      exact eval_pendingStable ⟨bytes, some start, lang⟩ ih ctx pos body

theorem incremental_growth (sub : ∀ r, small r = true → large r = true)
    (done : ∀ s, run (incremental small) src depth r ctx pos ≠ .fail (.pending s)) :
    run (incremental small) src depth r ctx pos = run (incremental large) src depth r ctx pos :=
  (run_stable (incremental_widen sub) src depth r ctx pos).fixed done

theorem incremental_full (done : ∀ s, run (incremental small) src depth r ctx pos ≠ .fail (.pending s)) :
    run (incremental small) src depth r ctx pos = run grammar src depth r ctx pos :=
  (run_stable (incremental_unrestrict small) src depth r ctx pos).fixed done

theorem incremental_progress {v : Value r} (strict : ranks.strict r = true)
    (le : pos ≤ src.length) (hit : run (incremental small) src depth r ctx pos = .hit v stop tr) :
    pos < stop ∧ stop ≤ src.length := by
  have done : ∀ s, run (incremental small) src depth r ctx pos ≠ .fail (.pending s) := by
    intro s
    rw [hit]
    intro eq
    cases eq
  rw [incremental_full done] at hit
  exact run_progress grammar_checked strict le hit

end Spec.TypeScript.Full.Read
