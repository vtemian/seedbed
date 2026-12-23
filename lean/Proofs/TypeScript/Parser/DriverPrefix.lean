import Proofs.TypeScript.Parser.DriverChoice
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript

theorem driver.combine {B : Type} (a b : Initial.Derivation) (answer : Initial.Reply B) :
    Initial.prependReply a (Initial.prependReply b answer) =
      Initial.prependReply (a.append b) answer := by
  cases answer <;> simp [Initial.prependReply, Initial.Derivation.append]

theorem dispatch.StagePost.prepend {A B : Type} {rel : full.Parser → A → B → Nat → Prop}
    {s t u : full.Parser} {r : core.result.Result A dispatch.StageError}
    {answer : Initial.Reply B} {first : Initial.Derivation}
    (ext : full.Extends s t)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (committed : answer ≠ .fail .miss) (settled : ∀ rule, answer ≠ .fail (.pending rule))
    (hp : dispatch.StagePost rel t r u answer) :
    dispatch.StagePost rel s r u (Initial.prependReply first answer) := by
  obtain ⟨more, post⟩ := hp
  refine ⟨ext.trans more, ?_⟩
  cases r with
  | Err err =>
    cases err with
    | Pending d => exact False.elim (settled _ post.2)
    | Parse e =>
      cases e
      case Miss => exact False.elim (committed post.2)
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨v, stop, tr, hit, result, tokens⟩ := post
    refine ⟨v, stop, first.append tr, ?_, result, ?_⟩
    · rw [hit]; rfl
    · simp [tokens, ht, Initial.Derivation.append]

end seedbed_typescript.parser
