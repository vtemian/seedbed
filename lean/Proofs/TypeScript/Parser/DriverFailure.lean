import Proofs.TypeScript.Parser.DriverChoice
import Spec.TypeScript.Full.Incremental
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript

theorem dispatch.StagePost.cast_failure {A B : Type} {s t : full.Parser} {v : driver.Reply}
    {rel : full.Parser → dispatch.Value → A → Nat → Prop}
    {other : full.Parser → dispatch.Value → B → Nat → Prop}
    {why : Initial.Failure} (post : dispatch.StagePost rel s v t (.fail why)) :
    dispatch.StagePost other s v t (.fail why) := by
  obtain ⟨ext, result⟩ := post
  refine ⟨ext, ?_⟩
  cases v with
  | Ok =>
    obtain ⟨_, _, _, hit, _⟩ := result
    contradiction
  | Err err =>
    cases err with
    | Pending d => exact ⟨result.1, congrArg Initial.Reply.fail (Initial.Reply.fail.inj result.2)⟩
    | Parse e =>
      cases e
      case Miss => exact ⟨result.1, congrArg Initial.Reply.fail (Initial.Reply.fail.inj result.2)⟩
      case TooLarge => exact result
      all_goals exact congrArg Initial.Reply.fail (Initial.Reply.fail.inj result)

namespace driver

theorem Delivers.forward_failure {B : Type} {src : reader.Input} [src.Fresh] {s : full.Parser}
    {q : full.Request} {ctx : Initial.Context} {k : rule.Rule}
    {rel : full.Parser → dispatch.Value → B → Nat → Prop} {why : Initial.Failure}
    (ih : Children src q.depth.val) (hm : ctx.mode = specMode s.mode)
    (hc : EntryContext src.spec s (rule.decode k) q.context ctx) (h : s.log.Valid)
    (eq : Full.Read.run (Full.incremental Full.driverRules) src.spec
      q.depth.val (rule.decode k) ctx q.pos.val = .fail why) :
    Delivers src (q.depth.val + 1) (relatedPost rel s (.fail why)) (.Call k q .Forward) s := by
  apply Delivers.call (Nat.lt_succ_self _) (ih s q k ctx rfl hm hc h)
  intro r t answer
  unfold Answer at answer
  rw [eq] at answer
  rw [resume, WP.spec_ok]
  exact Delivers.done (dispatch.StagePost.cast_failure answer)

end driver
end seedbed_typescript.parser
