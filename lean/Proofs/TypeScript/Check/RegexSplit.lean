import Proofs.TypeScript.Check.RegexLog
import Spec.TypeScript.Full.CheckFlowRank
open Aeneas Aeneas.Std Result

namespace Spec.TypeScript.Full

theorem earlier_comm {a b : Best}
    (apart : ∀ x, a = some x → ∀ y, b = some y → x.priority ≠ y.priority) :
    earlier a b = earlier b a := by
  cases a with
  | none => exact (earlier_none b).symm
  | some x =>
    cases b with
    | none => rfl
    | some y =>
      have differ := apart x rfl y rfl
      unfold earlier SyntaxIssue.noLater
      dsimp only
      by_cases xy : x.span.start < y.span.start ∨ x.span.start = y.span.start ∧ x.priority ≤ y.priority
      · rw [ite_eq_left xy, ite_eq_right (by scalar_tac)]
      · rw [ite_eq_right xy, ite_eq_left (by scalar_tac)]

theorem earlier_idem (a : Best) : earlier a a = a := by
  cases a with
  | none => rfl
  | some x =>
    have h : x.noLater x := Or.inr ⟨rfl, Nat.le_refl _⟩
    simp [earlier, h]

theorem issue_priority {env : CheckEnv} {v : Visit} {p : SyntaxCheck × Nat} {i : SyntaxIssue}
    (h : SyntaxCheck.issue env v p = some i) : i.priority = p.2 := by
  unfold SyntaxCheck.issue at h
  cases hit : p.1.run env v with
  | none => rw [hit] at h; cases h
  | some s => rw [hit] at h; cases h; rfl

def bestIn (checks : RankedChecks) (env : CheckEnv) (v : Visit) : Best :=
  firstIssue (checks.filterMap (SyntaxCheck.issue env v))

theorem best_priority {checks : RankedChecks} {env : CheckEnv} {v : Visit} {i : SyntaxIssue}
    (h : bestIn checks env v = some i) : i.priority ∈ checks.map Prod.snd := by
  obtain ⟨p, mem, hit⟩ := List.mem_filterMap.mp (firstIssue_some h).1
  rw [issue_priority hit]
  exact List.mem_map_of_mem mem

theorem runRanked_filter (keep : SyntaxCheck × Nat → Bool) (env : CheckEnv) (v : Visit)
    {checks : RankedChecks} (apart : (checks.map Prod.snd).Nodup) (best : Best) :
    runRanked checks env v best = runRanked (checks.filter fun p => !keep p) env v
      (runRanked (checks.filter keep) env v best) := by
  induction checks generalizing best with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, List.nodup_cons] at apart
    change runRanked ps env v (earlier best (SyntaxCheck.issue env v p)) = _
    rw [ih apart.2]
    cases on : keep p with
    | true =>
      rw [List.filter_cons_of_pos on, List.filter_cons_of_neg (by simp [on])]
      rfl
    | false =>
      rw [List.filter_cons_of_pos (p := fun q => !keep q) (by simp [on]),
        List.filter_cons_of_neg (p := keep) (by simp [on])]
      change _ = runRanked _ env v (earlier (runRanked _ env v best) (SyntaxCheck.issue env v p))
      congr 1
      rw [runRanked_eq, runRanked_eq, earlier_assoc, earlier_assoc]
      congr 1
      apply earlier_comm
      intro x hx y hy same
      apply apart.1
      rw [← issue_priority hx, same]
      obtain ⟨q, mem, e⟩ := List.mem_map.mp (best_priority hy)
      exact List.mem_map.mpr ⟨q, (List.mem_filter.mp mem).1, e⟩

end Spec.TypeScript.Full

namespace seedbed_typescript.check.regex.log

open Spec.TypeScript Full

def others : CheckMask := fun r label => !FlowCheck.active r label

def entries : RankedChecks := regexFaults.map fun f => (regexRule f, rank f)

theorem others_ranked : rankedChecks others = entries := by
  have positions : (rankedChecks others).map Prod.snd = regexFaults.map rank := by decide +kernel
  rw [ranked_at others positions, List.filterMap_map]
  have same : (indexedCheck ∘ rank) = fun f => some (regexRule f, rank f) := by
    funext f
    cases f <;> rfl
  rw [same]
  exact List.filterMap_eq_map ▸ rfl

theorem apart_ : ∀ f ∈ regexFaults, rank f ∉ (rankedChecks FlowCheck.active).map Prod.snd := by
  decide +kernel

theorem issue_apart (x : Regex.Located) :
    (issueOf x).priority ∉ (rankedChecks FlowCheck.active).map Prod.snd :=
  apart_ x.1 (regexFaults_complete x.1)

theorem entries_issue (env : CheckEnv) (v : Visit) (x : Regex.Located) :
    entries.filterMap (SyntaxCheck.issue {env with regexIssue := some x} v) = [issueOf x] := by
  obtain ⟨f, s⟩ := x
  cases f <;> rfl

theorem entries_quiet (env : CheckEnv) (v : Visit) (none_ : env.regexIssue = none) :
    ∀ p ∈ entries, p.1.run env v = none := by
  obtain ⟨src, kind, external, issue⟩ := env
  subst none_
  intro p mem
  obtain ⟨f, _, rfl⟩ := List.mem_map.mp mem
  cases f <;> rfl

theorem zip_apart : (syntaxChecks.zipIdx.map Prod.snd).Nodup := by
  rw [List.zipIdx_map_snd]
  exact List.nodup_range'

theorem split_all (env : CheckEnv) (v : Visit) (best : Best) :
    runRanked syntaxChecks.zipIdx env v best =
      runRanked entries env v (runRanked (rankedChecks FlowCheck.active) env v best) := by
  rw [runRanked_filter (fun p => FlowCheck.active p.1.rule p.1.alternative.val) env v zip_apart,
    ← others_ranked]
  rfl

theorem all_none (env : CheckEnv) (v : Visit) (none_ : env.regexIssue = none) (best : Best) :
    runRanked syntaxChecks.zipIdx env v best =
      runRanked (rankedChecks FlowCheck.active) env v best := by
  rw [split_all, runRanked_skip entries env v (entries_quiet env v none_)]

theorem all_some (env : CheckEnv) (v : Visit) (x : Regex.Located) (best : Best) :
    runRanked syntaxChecks.zipIdx {env with regexIssue := some x} v best =
      Full.earlier (runRanked (rankedChecks FlowCheck.active) env v best) (some (issueOf x)) := by
  rw [split_all, FlowCheck.independent.swap, runRanked_eq entries, entries_issue]
  rfl

def bestOf (xs : List Regex.Located) : Best :=
  xs.foldl (fun b x => Full.earlier b (some (issueOf x))) none

def regexBest (env : CheckEnv) (n : Node) : Best :=
  if n.kind == .regularExpressionLiteral then bestOf (Regex.diagnostics env.src n.span) else none

theorem fold_from (xs : List Regex.Located) (best c : Best) :
    xs.foldl (fun b x => Full.earlier b (some (issueOf x))) (Full.earlier best c) =
      Full.earlier best (xs.foldl (fun b x => Full.earlier b (some (issueOf x))) c) := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, List.foldl_cons, earlier_assoc, ih]

theorem fold_visits {all base : RankedChecks} (env : CheckEnv) (v : Visit)
    (hit : ∀ x best, runRanked all {env with regexIssue := some x} v best =
      Full.earlier (runRanked base env v best) (some (issueOf x)))
    (apart : ∀ x, (issueOf x).priority ∉ base.map Prod.snd)
    (best : Best) (xs : List Regex.Located) :
    ∀ c : Best, (∀ y, c = some y →
        y.priority ∉ base.map Prod.snd) →
      (xs.map fun x => {env with regexIssue := some x}).foldl
        (fun b e => runRanked all e v b)
        (Full.earlier (runRanked base env v best) c) =
      Full.earlier (runRanked base env v best)
        (xs.foldl (fun b x => Full.earlier b (some (issueOf x))) c) := by
  induction xs with
  | nil => exact fun _ _ => rfl
  | cons x xs ih =>
    intro c away
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, hit]
    have moved : Full.earlier (runRanked base env v
        (Full.earlier (runRanked base env v best) c)) (some (issueOf x)) =
        Full.earlier (runRanked base env v best)
          (Full.earlier c (some (issueOf x))) := by
      have commute : Full.earlier c (bestIn base env v) =
          Full.earlier (bestIn base env v) c := by
        apply earlier_comm
        intro a ha b hb same
        apply away a ha
        rw [same]
        exact best_priority hb
      have shape (b : Best) : runRanked base env v b =
          Full.earlier b (bestIn base env v) := runRanked_eq ..
      rw [shape (Full.earlier _ c), shape best, earlier_assoc _ c, commute, ← earlier_assoc _ _ c,
        earlier_assoc best, earlier_idem, earlier_assoc]
    rw [moved]
    apply ih
    intro y hy
    cases c with
    | none =>
      cases hy
      exact apart x
    | some z =>
      unfold Full.earlier at hy
      cases hy
      split
      · exact away z rfl
      · exact apart x

theorem visit_fold {all base : RankedChecks} (env : CheckEnv) (v : Visit)
    (quiet : ∀ best, runRanked all env v best = runRanked base env v best)
    (hit : ∀ x best, runRanked all {env with regexIssue := some x} v best =
      Full.earlier (runRanked base env v best) (some (issueOf x)))
    (apart : ∀ x, (issueOf x).priority ∉ base.map Prod.snd)
    (best : Best) :
    visitBest all env best v =
      Full.earlier (runRanked base env v best) (regexBest env v.node) := by
  change (env.atNode v.node).foldl (fun b e => runRanked all e v b) best = _
  unfold CheckEnv.atNode regexBest
  cases v.node.kind == .regularExpressionLiteral with
  | false =>
    change runRanked all env v best = _
    rw [quiet]
    exact (earlier_none _).symm
  | true =>
    simp only [↓reduceIte]
    cases Regex.diagnostics env.src v.node.span with
    | nil =>
      change runRanked all env v best = _
      rw [quiet]
      exact (earlier_none _).symm
    | cons x xs =>
      change ((x :: xs).map fun i => {env with regexIssue := some i}).foldl
        (fun b e => runRanked all e v b) best = _
      rw [List.map_cons, List.foldl_cons, hit]
      exact fold_visits env v hit apart best xs (some (issueOf x)) (fun y hy => by
        cases hy
        exact apart x)

theorem visit_split (env : CheckEnv) (v : Visit) (none_ : env.regexIssue = none) (best : Best) :
    visitBest syntaxChecks.zipIdx env best v =
      Full.earlier (runRanked (rankedChecks FlowCheck.active) env v best)
        (regexBest env v.node) :=
  visit_fold env v (all_none env v none_) (all_some env v) issue_apart best

theorem visit_entries (env : CheckEnv) (v : Visit) (none_ : env.regexIssue = none) :
    visitBest entries env none v = regexBest env v.node := by
  rw [visit_fold (base := []) env v
    (fun best => runRanked_skip entries env v (entries_quiet env v none_) best) ?_ ?_ none]
  · rfl
  · intro x best
    rw [runRanked_eq, entries_issue]
    rfl
  · exact fun _ => List.not_mem_nil

end seedbed_typescript.check.regex.log
