import Spec.TypeScript.Full.CheckStack

namespace Spec.TypeScript.Full

abbrev CheckMask := Rule → String → Bool
abbrev RankedChecks := List (SyntaxCheck × Nat)

def rankedChecks (active : CheckMask) : RankedChecks :=
  syntaxChecks.zipIdx.filter fun p => active p.1.rule p.1.alternative.val

def issueEnabled (active : CheckMask) (i : SyntaxIssue) : Bool :=
  active i.rule i.alternative.val

def indexedIssues (checks : RankedChecks) (env : CheckEnv) (root : Node) : List SyntaxIssue :=
  (root.visits []).flatMap fun v =>
    (env.atNode v.node).flatMap fun e => checks.filterMap (SyntaxCheck.issue e v)

private theorem issued (active : CheckMask) (env : CheckEnv) (v : Visit) (checks : RankedChecks) :
    (checks.filter fun p => active p.1.rule p.1.alternative.val).filterMap
        (SyntaxCheck.issue env v) =
      (checks.filterMap (SyntaxCheck.issue env v)).filter (issueEnabled active) := by
  induction checks with
  | nil => rfl
  | cons p ps ih =>
    cases ok : active p.1.rule p.1.alternative.val <;>
      cases hit : p.1.run env v <;>
      simp [SyntaxCheck.issue, issueEnabled, hit, ok] at ih ⊢ <;> exact ih

private theorem distribute {α β : Type} (f : α → List β) (keep : β → Bool) (xs : List α) :
    (xs.flatMap f).filter keep = xs.flatMap (fun x => (f x).filter keep) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [List.flatMap_cons, List.filter_append, ih, List.flatMap_cons]

theorem indexedIssues_eq (active : CheckMask) (env : CheckEnv) (root : Node) :
    indexedIssues (rankedChecks active) env root =
      (candidates syntaxChecks env root).filter (issueEnabled active) := by
  simp only [indexedIssues, rankedChecks, candidates, distribute, issued]

def runRanked (checks : RankedChecks) (env : CheckEnv) (v : Visit) (best : Best) : Best :=
  checks.foldl (fun b p => earlier b (SyntaxCheck.issue env v p)) best

theorem runRanked_append (xs ys : RankedChecks) (env : CheckEnv) (v : Visit) (best : Best) :
    runRanked (xs ++ ys) env v best = runRanked ys env v (runRanked xs env v best) := by
  simp only [runRanked, List.foldl_append]

theorem runRanked_eq (checks : RankedChecks) (env : CheckEnv) (v : Visit) (best : Best) :
    runRanked checks env v best =
      earlier best (firstIssue (checks.filterMap (SyntaxCheck.issue env v))) := by
  unfold runRanked
  rw [← fold_issues]
  induction checks generalizing best with
  | nil => rfl
  | cons p ps ih =>
    cases hit : SyntaxCheck.issue env v p <;>
      simp [hit, earlier_none, recordIssue, ih]

theorem indexed_correct (checks : RankedChecks) (env : CheckEnv) (root : Node) :
    Visit.reduce (visitBest checks env) none [⟨root, []⟩] =
      firstIssue (indexedIssues checks env root) := by
  have one (best : Best) (v : Visit) (e : CheckEnv) :
      (checks.filterMap (SyntaxCheck.issue e v)).foldl recordIssue best =
        checks.foldl (fun b p => earlier b (SyntaxCheck.issue e v p)) best :=
    (fold_issues _ _).trans (runRanked_eq checks e v best).symm
  rw [Visit.reduce_eq, Visit.walk_singleton]
  calc
    _ = (indexedIssues checks env root).foldl recordIssue none := by
      simp only [indexedIssues, List.foldl_flatMap, one]
      rfl
    _ = _ := fold_issues _ none

def checkActive (active : CheckMask) (env : CheckEnv) (root : Node) : Best :=
  Visit.reduce (visitBest (rankedChecks active) env) none [⟨root, []⟩]

theorem checkActive_eq (active : CheckMask) (env : CheckEnv) (root : Node) :
    checkActive active env root =
      firstIssue ((candidates syntaxChecks env root).filter (issueEnabled active)) := by
  rw [checkActive, indexed_correct, indexedIssues_eq]

theorem checkActive_minimum {active : CheckMask} {env : CheckEnv} {root : Node} {i : SyntaxIssue}
    (hit : checkActive active env root = some i) :
    (∃ before after, (candidates syntaxChecks env root).filter (issueEnabled active) =
      before ++ i :: after ∧ (∀ x ∈ before, ¬ x.noLater i)) ∧
    (∀ x ∈ candidates syntaxChecks env root, issueEnabled active x = true → i.noLater x) ∧
    issueEnabled active i = true ∧
    ∃ v ∈ root.visits [], ∃ e ∈ env.atNode v.node,
      ∃ c : SyntaxCheck, (c, i.priority) ∈ syntaxChecks.zipIdx ∧
        c.run e v = some i.span ∧ i = ⟨c.rule, c.alternative, i.span, i.priority⟩ := by
  rw [checkActive_eq] at hit
  obtain ⟨before, after, shape, earlierKeys, least⟩ := firstIssue_stable hit
  obtain ⟨mem, on⟩ := List.mem_filter.mp (firstIssue_some hit).1
  refine ⟨⟨before, after, shape, earlierKeys⟩,
    fun x hx ok => least x (List.mem_filter.mpr ⟨hx, ok⟩), on, ?_⟩
  obtain ⟨v, hv, e, he, ⟨c, p⟩, hp, issued⟩ := candidates_mem.mp mem
  unfold SyntaxCheck.issue at issued
  cases h : c.run e v with
  | none => simp [h] at issued
  | some s =>
    simp only [h, Option.map_some, Option.some.injEq] at issued
    subst i
    exact ⟨v, hv, e, he, c, hp, h, rfl⟩

private theorem retainAll {α : Type} (xs : List α) : xs.filter (fun _ => true) = xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [List.filter_cons, ih]; rfl

theorem rankedChecks_all : rankedChecks (fun _ _ => true) = syntaxChecks.zipIdx :=
  retainAll _

theorem checkActive_all {src : Source} {kind : FileKind} (f : SourceFile src kind) :
    checkActive (fun _ _ => true) f.env f.tree = f.check := by
  rw [checkActive_eq]
  change firstIssue ((candidates syntaxChecks f.env f.tree).filter (fun _ => true)) = _
  exact congrArg firstIssue (retainAll _)

end Spec.TypeScript.Full
