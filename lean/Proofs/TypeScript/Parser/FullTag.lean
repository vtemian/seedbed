import Proofs.TypeScript.Parser.FullPost
import Spec.TypeScript.Combinators
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript

theorem full.Post.mark {A B : Type} {rel : full.Parser → A → B → Nat → Prop}
    {s out : full.Parser} {r : core.result.Result A error.ParseError} {ans : Initial.Reply B}
    (h : full.Post rel s r out ans) (owner : Rule) (label : String) (pos : Nat)
    (quiet : owner ≠ .left_hand_side ∧ owner ≠ .import_type := by decide) :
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
    refine ⟨v, stop, { tr with marks := ⟨owner, label, pos, stop⟩ :: tr.marks }, rfl, hv, ?_⟩
    rw [Initial.Derivation.observed_quiet _ _ _ _ _ quiet.1 quiet.2]
    exact ht

theorem full.Post.tagged {A B : Type} {rel : full.Parser → A → B → Nat → Prop}
    {m : Result (core.result.Result A error.ParseError × full.Parser)}
    {s : full.Parser} {ans : Initial.Reply B} {owner : Rule} {label : String} {pos : Nat}
    (h : m ⦃ r out => full.Post rel s r out ans ⦄)
    (quiet : owner ≠ .left_hand_side ∧ owner ≠ .import_type := by decide) :
    m ⦃ r out => full.Post rel s r out (Initial.markReply owner label pos ans) ⦄ := by
  apply WP.spec_mono h
  rintro ⟨_, _⟩ hp
  exact hp.mark owner label pos quiet

theorem full.Post.prepend {A B : Type} {rel : full.Parser → A → B → Nat → Prop}
    {s t out : full.Parser} {r : core.result.Result A error.ParseError}
    {first : Initial.Derivation} {answer : Initial.Reply B}
    (ext : full.Extends s t)
    (tokens : trace.view t.log.entries = trace.view s.log.entries ++ first.observed)
    (committed : answer ≠ .fail .miss) (post : full.Post rel t r out answer) :
    full.Post rel s r out (Initial.prependReply first answer) := by
  obtain ⟨more, result⟩ := post
  refine ⟨ext.trans more, ?_⟩
  cases r with
  | Err e =>
    cases e
    case Miss => exact False.elim (committed result.2)
    case TooLarge => exact result
    all_goals rw [result]; rfl
  | Ok p =>
    obtain ⟨v, stop, tr, rfl, hv, ht⟩ := result
    exact ⟨v, stop, first.append tr, rfl, hv, by simp [ht, tokens]⟩

private abbrev ChoiceResult (A : Type) := core.result.Result A error.ParseError × full.Parser

theorem full.Post.choice {A B : Type} {rel : full.Parser → A → B → Nat → Prop}
    {s : full.Parser} {first rest : Initial.Reply B}
    {m : Result (ChoiceResult A)} {k : ChoiceResult A → Result (ChoiceResult A)}
    (hm : m ⦃ r t => full.Post rel s r t first ⦄)
    (keep : ∀ r t, r ≠ .Err .Miss → k (r, t) = ok (r, t))
    (miss : ∀ t : full.Parser, t.mode = s.mode → t.log.Valid →
      k (.Err .Miss, t) ⦃ r out => full.Post rel t r out rest ⦄) :
    Std.bind m k ⦃ r out => full.Post rel s r out (Initial.choiceReply first rest) ⦄ := by
  apply WP.spec_bind hm
  rintro ⟨r, t⟩ ⟨ext, post⟩
  by_cases he : r = .Err .Miss
  · subst r
    rw [post.2, Initial.choiceReply]
    apply WP.spec_mono (miss t ext.1 ext.2.1)
    rintro ⟨_, _⟩ retryPost
    exact full.Post.retry ext post.1 retryPost
  · rw [keep r t he, WP.spec_ok]
    refine ⟨ext, ?_⟩
    cases r with
    | Ok p =>
      obtain ⟨v, stop, tr, rfl, rel, tokens⟩ := post
      exact ⟨v, stop, tr, rfl, rel, tokens⟩
    | Err e =>
      cases e
      case Miss => contradiction
      case TooLarge => exact post
      all_goals rw [post]; rfl

end seedbed_typescript.parser
