import Proofs.TypeScript.Parser.Dispatch
import Spec.TypeScript.Lookahead
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.dispatch

open Spec.TypeScript

def UnitRel (pos : Nat) (_ : full.Parser) (_ : Unit) (_ : Unit) (stop : Nat) : Prop :=
  stop = pos

theorem parse_negative_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (d : rule.Rule)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_negative src s q d ⦃ r out =>
      StagePost (UnitRel q.pos.val) s r out (Initial.negativeReply q.pos.val
        (Initial.run Full.stage (specSource src) q.depth.val (rule.decode d) ctx q.pos.val)) ∧
      out.log.entries = s.log.entries ∧ out.log.live = s.log.live ⦄ := by
  unfold parse_negative
  step as ⟨saved, hs⟩
  subst saved
  step with parse_rule_spec src s q d ctx hm hc h h32 as ⟨r, t, hp⟩
  obtain ⟨⟨mode, hv, nodes, logs⟩, post⟩ := hp
  step with trace.Trace.rewind_entries t.log s.log.live hv as ⟨log, valid, slots, count, taken⟩
  have le := logs.length_le
  rw [trace.Trace.entries_length h, trace.Trace.entries_length hv] at le
  have live := UScalar.eq_of_val_eq (count.trans (Nat.min_eq_left le))
  have tokens : log.entries = s.log.entries := by
    obtain ⟨rest, he⟩ := logs
    rw [taken, ← he, ← trace.Trace.entries_length h, List.take_left]
  have ext : full.Extends s { t with log } := ⟨mode, valid, nodes, by simp [tokens]⟩
  have success : StagePost (UnitRel q.pos.val) s (.Ok ()) { t with log } (.hit () q.pos.val {}) :=
    ⟨ext, (), q.pos.val, {}, rfl, rfl, by simp [tokens]⟩
  cases r with
  | Ok _ =>
    obtain ⟨_, _, _, hit, _, _⟩ := post
    simp only [WP.spec_ok, hit]
    exact ⟨⟨ext, tokens, rfl⟩, tokens, live⟩
  | Err err =>
    cases err with
    | Pending _ =>
      obtain ⟨_, pending⟩ := post
      simp only [WP.spec_ok, pending]
      exact ⟨⟨ext, tokens, rfl⟩, tokens, live⟩
    | Parse e =>
      cases e <;> simp only [WP.spec_ok, full.FailurePost] at post ⊢
      case TooLarge =>
        refine ⟨⟨ext, ?_⟩, tokens, live⟩
        change U32.max < t.nodes.val.length ∨ Usize.max ≤ log.slots.val.length
        rw [slots]
        exact post
      case Exhausted =>
        rw [post]
        exact ⟨⟨ext, rfl⟩, tokens, live⟩
      case Miss =>
        rw [post.2]
        exact ⟨success, tokens, live⟩
      all_goals
        rw [post]
        exact ⟨success, tokens, live⟩

end seedbed_typescript.parser.dispatch
