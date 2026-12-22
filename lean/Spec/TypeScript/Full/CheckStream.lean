import Spec.TypeScript.Full.CheckSuite

namespace Spec.TypeScript.Full

abbrev Best := Option SyntaxIssue

def earlier : Best → Best → Best
  | none, r => r
  | l, none => l
  | some l, some r => some (if l.noLater r then l else r)

theorem earlier_none (a : Best) : earlier a none = a := by cases a <;> rfl

theorem earlier_assoc (a b c : Best) : earlier (earlier a b) c = earlier a (earlier b c) := by
  cases a with
  | none => rfl
  | some a =>
    cases b with
    | none => rfl
    | some b =>
      cases c with
      | none => rw [earlier_none, earlier_none]
      | some c =>
        by_cases ab : a.noLater b
        · by_cases bc : b.noLater c
          · simp [earlier, ab, bc, SyntaxIssue.noLater_trans ab bc]
          · simp [earlier, ab, bc]
        · by_cases bc : b.noLater c
          · simp [earlier, ab, bc]
          · have ac : ¬ a.noLater c := by
              intro h
              exact bc (SyntaxIssue.noLater_trans (SyntaxIssue.noLater_of_not ab) h)
            simp [earlier, ab, bc, ac]

theorem firstIssue_cons (x : SyntaxIssue) (xs : List SyntaxIssue) :
    firstIssue (x :: xs) = earlier (some x) (firstIssue xs) := by
  rw [firstIssue]
  cases firstIssue xs <;> rfl

theorem firstIssue_append (xs ys : List SyntaxIssue) :
    firstIssue (xs ++ ys) = earlier (firstIssue xs) (firstIssue ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append, firstIssue_cons, firstIssue_cons, ih, earlier_assoc]

def recordIssue (best : Best) (issue : SyntaxIssue) : Best := earlier best (some issue)

theorem fold_issues (xs : List SyntaxIssue) (best : Best) :
    xs.foldl recordIssue best = earlier best (firstIssue xs) := by
  induction xs generalizing best with
  | nil => exact (earlier_none best).symm
  | cons x xs ih =>
    rw [List.foldl_cons, ih, recordIssue, earlier_assoc, firstIssue_cons]

def visitBest (checks : List (SyntaxCheck × Nat)) (env : CheckEnv) (best : Best) (v : Visit) : Best :=
  (env.atNode v.node).foldl (fun acc e =>
    checks.foldl (fun b p => earlier b (SyntaxCheck.issue e v p)) acc) best

private theorem fold_checks (checks : List (SyntaxCheck × Nat)) (env : CheckEnv) (v : Visit)
    (best : Best) :
    (checks.filterMap (SyntaxCheck.issue env v)).foldl recordIssue best =
      checks.foldl (fun b p => earlier b (SyntaxCheck.issue env v p)) best := by
  induction checks generalizing best with
  | nil => rfl
  | cons p ps ih =>
    cases h : SyntaxCheck.issue env v p <;>
      simp [List.filterMap_cons, h, earlier_none, ih, recordIssue]

def streamChecks (checks : List SyntaxCheck) (env : CheckEnv) (root : Node) : Best :=
  (root.visits []).foldl (visitBest checks.zipIdx env) none

theorem streamChecks_correct (checks : List SyntaxCheck) (env : CheckEnv) (root : Node) :
    streamChecks checks env root = firstIssue (candidates checks env root) := by
  calc
    _ = (candidates checks env root).foldl recordIssue none := by
      simp only [candidates, List.foldl_flatMap, fold_checks, streamChecks]
      rfl
    _ = _ := fold_issues _ none

end Spec.TypeScript.Full
