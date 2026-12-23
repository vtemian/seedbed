import Proofs.TypeScript.Parser.FullPost
import Spec.TypeScript.Combinators
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript

theorem full.Post.mark {A B : Type} {rel : full.Parser → A → B → Nat → Prop}
    {s out : full.Parser} {r : core.result.Result A error.ParseError} {ans : Initial.Reply B}
    (h : full.Post rel s r out ans) (owner : Rule) (label : String) (pos : Nat) :
    full.Post rel s r out (Initial.markReply owner label pos ans) := by
  obtain ⟨ext, post⟩ := h
  refine ⟨ext, ?_⟩
  cases r with
  | Err e =>
    cases e
    case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok p =>
    obtain ⟨v, stop, tr, rfl, hv, ht⟩ := post
    exact ⟨v, stop, { tr with marks := ⟨owner, label, pos, stop⟩ :: tr.marks }, rfl, hv, ht⟩

theorem full.Post.tagged {A B : Type} {rel : full.Parser → A → B → Nat → Prop}
    {m : Result (core.result.Result A error.ParseError × full.Parser)}
    {s : full.Parser} {ans : Initial.Reply B} {owner : Rule} {label : String} {pos : Nat}
    (h : m ⦃ r out => full.Post rel s r out ans ⦄) :
    m ⦃ r out => full.Post rel s r out (Initial.markReply owner label pos ans) ⦄ := by
  apply WP.spec_mono h
  rintro ⟨_, _⟩ hp
  exact hp.mark owner label pos

end seedbed_typescript.parser
