import Proofs.TypeScript.Parser.FullCheckEvaluate
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_stack

open Spec.TypeScript

def Prepared {α : Type} (env : Full.CheckEnv) (v : Full.Visit) (checks : Full.RankedChecks)
    (read : Result α) (run : α → Evaluator) : Prop :=
  read ⦃ values => Implements env v checks (run values) ⦄

namespace Prepared

variable {α : Type} {env : Full.CheckEnv} {v : Full.Visit} {xs ys : Full.RankedChecks}
    {read : Result α} {run : α → Evaluator} {suffix : Evaluator}

def applyTo (read : Result α) (run : α → Evaluator) : Evaluator :=
  fun best => do
    let values ← read
    run values best

theorem implements (ready : Prepared env v xs read run) :
    Implements env v xs (applyTo read run) := by
  intro b a previous
  rw [applyTo]
  apply WP.spec_bind ready
  exact fun _ verified => verified previous

def readPair {β : Type} (left : Result α) (right : Result β) : Result (α × β) := do
  let a ← left
  let b ← right
  ok (a, b)

def inOrder {β : Type} (f : α → Evaluator) (g : β → Evaluator) (pair : α × β) :
    Evaluator :=
  fun best => do
    let mid ← f pair.1 best
    g pair.2 mid

theorem pair {β : Type} {other : Result β} {next : β → Evaluator}
    (left : Prepared env v xs read run) (right : Prepared env v ys other next) :
    Prepared env v (xs ++ ys) (readPair read other) (inOrder run next) := by
  rw [Prepared, readPair]
  apply WP.spec_bind left
  intro a first
  apply WP.spec_bind right
  intro b second
  exact (WP.spec_ok _).mpr (first.append second)

def prepare (read : Result α) (suffix : Evaluator) : Result (α × Option Issue) := do
  let values ← read
  let rest ← suffix none
  ok (values, rest)

def combine (run : α → Evaluator) (pair : α × Option Issue) : Evaluator :=
  fun best => do
    let now ← run pair.1 best
    earlier now pair.2

theorem append (ready : Prepared env v xs read run)
    (tail : Implements env v ys suffix) :
    Prepared env v (xs ++ ys) (prepare read suffix) (combine run) := by
  rw [Prepared, prepare]
  apply WP.spec_bind ready
  intro values verified
  apply WP.spec_bind (tail Winner.none)
  intro rest later
  rw [WP.spec_ok]
  intro b a previous
  rw [Full.runRanked_append]
  rw [combine]
  apply WP.spec_bind (verified previous)
  intro now current
  have merged := earlier_spec current later
  rw [Full.runRanked_eq ys env v none] at merged
  rw [Full.runRanked_eq ys]
  exact merged

end Prepared

end seedbed_typescript.parser.full.check_stack
