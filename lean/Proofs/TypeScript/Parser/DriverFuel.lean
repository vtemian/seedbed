import Proofs.TypeScript.Parser.DriverClosed
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.dispatch

open Spec.TypeScript

variable {A B : Type} {rel : full.Parser → A → B → Nat → Prop} {s out : full.Parser}
  {r : core.result.Result A StageError}

theorem CompletePost.exhausted_or {a : Initial.Reply B}
    (post : CompletePost rel s r out (.fail .exhausted)) :
    r = .Err (.Parse .Exhausted) ∨ CompletePost rel s r out a := by
  obtain ⟨result, rfl, ext, facts⟩ := post
  cases result with
  | Ok x =>
    obtain ⟨_, _, _, hit, _⟩ := facts
    cases hit
  | Err err =>
    cases err
    case Exhausted => exact .inl rfl
    case TooLarge => exact .inr ⟨.Err .TooLarge, rfl, ext, facts⟩
    case Miss => cases facts.2
    all_goals cases facts

theorem CompletePost.outcome {k : rule.Rule} {src : Source} {depth : Nat}
    {ctx : Initial.Context} {pos : Nat} {relation : full.Parser → A → Full.Value (rule.decode k) →
      Nat → Prop}
    (hp : pos ≤ src.length)
    (post : CompletePost relation s r out
      (Initial.run Full.grammar src depth (rule.decode k) ctx pos)) :
    r = .Err (.Parse .Exhausted) ∨ CompletePost relation s r out
      (Initial.run Full.grammar src (Full.ranks.fuel src) (rule.decode k) ctx pos) := by
  rcases Initial.Ranks.run_outcome (ctx := ctx) Full.grammar_checked
      (rule.decode_present k) hp depth with exhausted | same
  · rw [exhausted] at post
    exact post.exhausted_or
  · rw [same] at post
    exact .inr post

theorem CompletePost.enough {k : rule.Rule} {src : Source} {depth : Nat}
    {ctx : Initial.Context} {pos : Nat} {relation : full.Parser → A → Full.Value (rule.decode k) →
      Nat → Prop}
    (hp : pos ≤ src.length)
    (budget : Initial.weight Full.ranks src.length pos (rule.decode k) < depth)
    (post : CompletePost relation s r out
      (Initial.run Full.grammar src depth (rule.decode k) ctx pos)) :
    r ≠ .Err (.Parse .Exhausted) := by
  intro eq
  subst r
  have settled := Initial.Ranks.run_settled (ctx := ctx) Full.grammar_checked
    (rule.decode_present k) hp budget
  have exhausted := post.stage.2
  change Initial.run Full.grammar src depth (rule.decode k) ctx pos = .fail .exhausted at exhausted
  rw [exhausted] at settled
  exact settled

end seedbed_typescript.parser.dispatch
