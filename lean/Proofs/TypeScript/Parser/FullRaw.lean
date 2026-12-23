import Proofs.TypeScript.Parser.FullTag
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full

open Spec.TypeScript

def RawPost {A B : Type} (rel : Parser → A → B → Nat → Prop) (s : Parser)
    (r : core.result.Result A error.ParseError) (out : Parser) (answer : Initial.Reply B) : Prop :=
  Extends s out ∧
  match r with
  | .Err .Miss => answer = .fail .miss
  | .Err e => FailurePost s out e answer
  | .Ok p => HitPost s out (rel out p) answer

theorem RawPost.prepend {A B : Type} {rel : Parser → A → B → Nat → Prop}
    {s t out : Parser} {r : core.result.Result A error.ParseError}
    {first : Initial.Derivation} {answer : Initial.Reply B}
    (ext : Extends s t)
    (tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (post : RawPost rel t r out answer) :
    RawPost rel s r out (Initial.prependReply first answer) := by
  obtain ⟨more, result⟩ := post
  refine ⟨ext.trans more, ?_⟩
  cases r with
  | Err e =>
    cases e
    case TooLarge => exact result
    all_goals rw [result]; rfl
  | Ok p =>
    obtain ⟨v, stop, tr, rfl, hv, ht⟩ := result
    exact ⟨v, stop, first.append tr, rfl, hv, by simp [ht, tokens, Initial.Derivation.append]⟩

end seedbed_typescript.parser.full
