import Proofs.TypeScript.Parser.DriverLoop
import Proofs.TypeScript.Parser.StageChoice
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript

namespace dispatch

variable {A B : Type} {rel : full.Parser → A → B → Nat → Prop} {s out : full.Parser}
  {r : core.result.Result A StageError} {a : Initial.Reply B}

theorem StagePost.tagged (h : StagePost rel s r out a) (owner : Rule) (label : String) (pos : Nat)
    (quiet : owner ≠ .left_hand_side ∧ owner ≠ .import_type := by decide) :
    StagePost rel s r out (Initial.markReply owner label pos a) := by
  obtain ⟨ext, post⟩ := h
  refine ⟨ext, ?_⟩
  cases r with
  | Ok x =>
    obtain ⟨v, stop, tr, rfl, result, tokens⟩ := post
    refine ⟨v, stop, { tr with marks := ⟨owner, label, pos, stop⟩ :: tr.marks }, rfl, result, ?_⟩
    rw [Initial.Derivation.observed_quiet _ _ _ _ _ quiet.1 quiet.2]
    exact tokens
  | Err err =>
    cases err with
    | Pending => exact ⟨post.1, by rw [post.2]; rfl⟩
    | Parse e =>
      cases e
      case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl

theorem StagePost.keep (h : StagePost rel s r out a) (hne : r ≠ .Err (.Parse .Miss))
    (b : Initial.Reply B) : StagePost rel s r out (Initial.choiceReply a b) := by
  obtain ⟨ext, post⟩ := h
  refine ⟨ext, ?_⟩
  cases r with
  | Ok x =>
    obtain ⟨v, stop, tr, rfl, result, tokens⟩ := post
    exact ⟨v, stop, tr, rfl, result, tokens⟩
  | Err err =>
    cases err with
    | Pending => exact ⟨post.1, by rw [post.2]; rfl⟩
    | Parse e =>
      cases e
      case Miss => exact False.elim (hne rfl)
      case TooLarge => exact post
      all_goals rw [post]; rfl

end dispatch

namespace driver

abbrev relatedPost {B : Type} (rel : full.Parser → dispatch.Value → B → Nat → Prop)
    (s : full.Parser) (a : Initial.Reply B) : Post :=
  fun r out => dispatch.StagePost rel s r out a

abbrev valuePost {B : Type} (src : reader.Input) :=
  relatedPost (B := B) (dispatch.ValueRel src.spec)

abbrev nodePost (src : reader.Input) := relatedPost (NodeValue src.spec)

variable {src : reader.Input} {s : full.Parser} {depth : Nat} {step : Step}
  {q : full.Request} {k : rule.Rule} {owner : Rule} {label : String}
  {B : Type} {a b : Initial.Reply B} {rel : full.Parser → dispatch.Value → B → Nat → Prop}

theorem Delivers.mono {Q R : Post} (h : Delivers src depth Q step s)
    (weaken : ∀ r out, Q r out → R r out) : Delivers src depth R step s := by
  intro limit xs stack P bounded room finish
  exact h limit xs stack P bounded room fun r out rest result =>
    finish r out rest (weaken r out result)

theorem Children.value (ih : Children src depth) (s : full.Parser) (q : full.Request)
    (k : rule.Rule) (ctx : Initial.Context) (hd : q.depth.val = depth)
    (hm : ctx.mode = specMode s.mode) (hc : EntryContext src.spec s (rule.decode k) q.context ctx) (h : s.log.Valid) :
    enter src s q k ⦃ next t => Delivers src q.depth.val (valuePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
        (rule.decode k) ctx q.pos.val)) next t ⦄ := by
  apply WP.spec_mono (ih s q k ctx hd hm hc h)
  rintro ⟨next, t⟩ start
  exact start.mono fun _ _ post => dispatch.StagePost.value (owner := rule.decode k) post

theorem Delivers.forward
    (start : enter src s q k ⦃ next t => Delivers src q.depth.val (relatedPost rel s a) next t ⦄)
    (quiet : owner ≠ .left_hand_side ∧ owner ≠ .import_type := by decide) :
    Delivers src (q.depth.val + 1)
      (relatedPost rel s (Initial.markReply owner label q.pos.val a)) (.Call k q .Forward) s := by
  apply Delivers.call (Nat.lt_succ_self _) start
  intro r t post
  rw [resume, WP.spec_ok]
  exact Delivers.done (dispatch.StagePost.tagged post owner label q.pos.val quiet)

private theorem resume_keep {r : Reply} (next : Next) (hne : r ≠ .Err (.Parse .Miss)) :
    resume src s (.Retry q next) r = ok (.Done r, s) := by
  cases r with
  | Ok => rfl
  | Err err =>
    cases err with
    | Pending => rfl
    | Parse e => cases e <;> first | rfl | exact False.elim (hne rfl)

theorem Delivers.choice {next : Next}
    (start : enter src s q k ⦃ step t => Delivers src q.depth.val (relatedPost rel s a) step t ⦄)
    (rest : ∀ t : full.Parser, full.Extends s t → t.log.entries = s.log.entries →
      retry q next ⦃ step => Delivers src (q.depth.val + 1) (relatedPost rel t b) step t ⦄)
    (quiet : owner ≠ .left_hand_side ∧ owner ≠ .import_type := by decide) :
    Delivers src (q.depth.val + 1)
      (relatedPost rel s (Initial.choiceReply (Initial.markReply owner label q.pos.val a) b))
      (.Call k q (.Retry q next)) s := by
  apply Delivers.call (Nat.lt_succ_self _) start
  intro r t post
  by_cases miss : r = .Err (.Parse .Miss)
  · subst r
    obtain ⟨ext, tokens, rfl⟩ := post
    have retry_eq : resume src t (.Retry q next) (.Err (.Parse .Miss)) =
        (do let step ← retry q next; ok (step, t)) := rfl
    rw [retry_eq]
    apply WP.spec_bind (rest t ext tokens)
    intro result tail
    rw [WP.spec_ok]
    exact tail.mono fun _ _ result => dispatch.StagePost.retry ext tokens result
  · rw [resume_keep next miss, WP.spec_ok]
    exact Delivers.done ((dispatch.StagePost.tagged post owner label q.pos.val quiet).keep miss b)

end driver
end seedbed_typescript.parser
