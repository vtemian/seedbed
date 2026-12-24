import Proofs.TypeScript.Parser.DriverChoice
import Proofs.TypeScript.Parser.DriverPublish
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver

open Spec.TypeScript

variable {B : Type} {rel : full.Parser → dispatch.Value → B → Nat → Prop}
  {src : reader.Input} {s t : full.Parser} {q : full.Request} {k : rule.Rule}
  {a : Initial.Reply B} {d : Nat} {next : Step}

theorem Delivers.tagged (owner : Rule) (label : String) (pos : Nat)
    (started : Delivers src d (relatedPost rel s a) next t)
    (quiet : owner ≠ .left_hand_side ∧ owner ≠ .import_type := by decide) :
    Delivers src d (relatedPost rel s (Initial.markReply owner label pos a)) next t :=
  started.mono fun _ _ post => dispatch.StagePost.tagged post owner label pos quiet

theorem Delivers.cut (first : Initial.Derivation) (h : s.log.Valid) (ext : full.Extends s t)
    (ht : trace.view t.log.entries = trace.view s.log.entries ++ first.observed)
    (start : enter src t q k ⦃ next u => Delivers src q.depth.val (relatedPost rel t a) next u ⦄) :
    Delivers src (q.depth.val + 1)
      (relatedPost rel s (Initial.prependReply first (Initial.cutReply q.pos.val a)))
      (.Call k q (.Cut s.log.live q.pos)) t := by
  apply Delivers.call (Nat.lt_succ_self _) start
  intro r u post
  obtain ⟨more, result⟩ := post
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [resume, resume_cut, pending]
      apply WP.spec_bind (trace.Trace.rollback_entries h grow.2.1 grow.2.2.2)
      rintro log ⟨valid, _, tokens⟩
      rw [WP.spec_ok]
      apply Delivers.done
      exact ⟨⟨grow.1, valid, grow.2.2.1, by simp [tokens]⟩, tokens, by rw [result.2]; rfl⟩
    | Parse e =>
      cases e <;> simp only [resume, resume_cut, failed, Std.bind_ok, WP.spec_ok]
      all_goals
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case Miss => rw [result.2]; rfl
      case TooLarge => exact result
      all_goals rw [result]; rfl
  | Ok x =>
    simp only [resume, resume_cut, WP.spec_ok]
    apply Delivers.done
    obtain ⟨value, stop, tr, rfl, resultRel, tokens⟩ := result
    exact ⟨grow, value, stop, first.append tr, rfl, resultRel,
      by simp [tokens, ht]⟩

theorem Delivers.cut_here (h : s.log.Valid)
    (start : enter src s q k ⦃ next u => Delivers src q.depth.val (relatedPost rel s a) next u ⦄) :
    Delivers src (q.depth.val + 1) (relatedPost rel s (Initial.cutReply q.pos.val a))
      (.Call k q (.Cut s.log.live q.pos)) s := by
  have empty (answer : Initial.Reply B) : Initial.prependReply {} answer = answer := by
    cases answer with
    | hit _ _ tr => cases tr; rfl
    | fail => rfl
  rw [← empty (Initial.cutReply q.pos.val a)]
  exact Delivers.cut {} h (.refl h) (by simp) start

end seedbed_typescript.parser.driver
