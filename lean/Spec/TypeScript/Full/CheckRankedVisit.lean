import Spec.TypeScript.Full.CheckIndexed

namespace Spec.TypeScript.Full

def IgnoresRegex (checks : RankedChecks) : Prop :=
  ∀ p ∈ checks, ∀ (env : CheckEnv) (v : Visit) (issue : Regex.Located),
    p.1.run {env with regexIssue := some issue} v = p.1.run env v

private theorem earlier_same (a : Best) : earlier a a = a := by
  cases a with
  | none => rfl
  | some x =>
    have h : x.noLater x := Or.inr ⟨rfl, Nat.le_refl _⟩
    simp [earlier, h]

theorem runRanked_twice (checks : RankedChecks) (env : CheckEnv) (v : Visit) (best : Best) :
    runRanked checks env v (runRanked checks env v best) = runRanked checks env v best := by
  simp only [runRanked_eq, earlier_assoc, earlier_same]

theorem IgnoresRegex.swap {checks : RankedChecks} (h : IgnoresRegex checks)
    (env : CheckEnv) (v : Visit) (x : Regex.Located) (best : Best) :
    runRanked checks {env with regexIssue := some x} v best = runRanked checks env v best := by
  unfold runRanked
  induction checks generalizing best with
  | nil => rfl
  | cons p ps ih =>
    have he : SyntaxCheck.issue {env with regexIssue := some x} v p =
        SyntaxCheck.issue env v p := by
      unfold SyntaxCheck.issue
      rw [h p (by simp) env v x]
    rw [List.foldl_cons, List.foldl_cons, he]
    apply ih
    exact fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem visitBest_once {checks : RankedChecks} (h : IgnoresRegex checks)
    (env : CheckEnv) (best : Best) (v : Visit) :
    visitBest checks env best v = runRanked checks env v best := by
  have rest (xs : List Regex.Located) :
      (xs.map fun x => {env with regexIssue := some x}).foldl
          (fun b e => runRanked checks e v b) (runRanked checks env v best) =
        runRanked checks env v best := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons, List.foldl_cons, h.swap, runRanked_twice, ih]
  change (env.atNode v.node).foldl (fun b e => runRanked checks e v b) best = _
  unfold CheckEnv.atNode
  split
  · cases Regex.diagnostics env.src v.node.span with
    | nil => rfl
    | cons x xs =>
      change ((x :: xs).map fun i => {env with regexIssue := some i}).foldl
        (fun b e => runRanked checks e v b) best = _
      rw [List.map_cons, List.foldl_cons, h.swap, rest]
  · rfl

theorem runRanked_skip (checks : RankedChecks) (env : CheckEnv) (v : Visit)
    (skip : ∀ p ∈ checks, p.1.run env v = none) (best : Best) :
    runRanked checks env v best = best := by
  induction checks with
  | nil => rfl
  | cons p ps ih =>
    have quiet : SyntaxCheck.issue env v p = none := by
      rw [SyntaxCheck.issue, skip p (by simp)]
      rfl
    change runRanked ps env v (earlier best (SyntaxCheck.issue env v p)) = best
    rw [quiet, earlier_none]
    exact ih (fun q hq => skip q (List.mem_cons_of_mem _ hq))

end Spec.TypeScript.Full
