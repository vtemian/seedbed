import Proofs.TypeScript.Parser.DriverStack
import Proofs.TypeScript.Parser.Dispatch
import Spec.TypeScript.Full.DriverRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver

open Spec.TypeScript

abbrev Reply := core.result.Result dispatch.Value dispatch.StageError
abbrev Post := Reply → full.Parser → Prop

def Delivers (src : Slice U8) (depth : Nat) (Q : Post) (next : Step) (s : full.Parser) : Prop :=
  ∀ (limit : Usize) (xs : List Frame) (stack : Stack) (P : Post),
    stack.Bounded xs limit → xs.length + depth ≤ limit.val →
    (∀ r out rest, Q r out → Stack.Bounded rest xs limit →
      probe_incremental_loop (.Done r) src out rest ⦃ v t => P v t ⦄) →
    probe_incremental_loop next src s stack ⦃ v t => P v t ⦄

variable {src : Slice U8} {depth : Nat} {Q R : Post} {s : full.Parser} {r : Reply}

theorem Delivers.done (h : Q r s) : Delivers src depth Q (.Done r) s := by
  intro _ _ stack _ bounded _ finish
  exact finish r s stack h bounded

theorem Delivers.call {child : full.Request} {target : rule.Rule} {frame : Frame}
    (hd : child.depth.val < depth)
    (start : enter src s child target ⦃ next t => Delivers src child.depth.val R next t ⦄)
    (after : ∀ v t, R v t →
      resume t frame v ⦃ next u => Delivers src depth Q next u ⦄) :
    Delivers src depth Q (.Call target child frame) s := by
  intro limit xs stack P bounded room finish
  have space : xs.length < limit.val := by
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_of_lt hd)) room
  have fits : (frame :: xs).length + child.depth.val ≤ limit.val := by
    rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1]
    exact Nat.le_trans (Nat.add_le_add_left hd _) room
  rw [probe_incremental_loop]
  apply WP.spec_bind (Stack.push_bounded stack frame bounded space)
  intro larger pushed
  apply WP.spec_bind start
  rintro ⟨next, t⟩ go
  apply go limit (frame :: xs) larger P pushed fits
  intro v u rest result suffix
  rw [probe_incremental_loop]
  apply WP.spec_bind (Stack.pop_bounded rest suffix)
  rintro ⟨top, smaller⟩ ⟨eq, popped⟩
  subst top
  apply WP.spec_bind (after v u result)
  rintro ⟨last, out⟩ tail
  exact tail limit xs smaller P popped room finish

theorem Delivers.run {q : full.Request} {k : rule.Rule}
    (start : enter src s q k ⦃ next t => Delivers src q.depth.val Q next t ⦄) :
    probe_incremental src s q k ⦃ r out => Q r out ⦄ := by
  unfold probe_incremental
  apply WP.spec_bind start
  rintro ⟨next, t⟩ go
  apply go q.depth [] _ Q (Stack.empty_bounded _) (by simp)
  intro v out rest result suffix
  rw [probe_incremental_loop]
  apply WP.spec_bind (Stack.pop_bounded rest suffix)
  rintro ⟨top, smaller⟩ ⟨eq, _⟩
  subst top
  simpa using result

def NodeValue (src : Source) (out : full.Parser) (x : dispatch.Value) (v : Full.Node)
    (stop : Nat) : Prop :=
  ∃ p, x = .Node p ∧ full.NodeRel src out p v stop

def EntryRel (src : Source) :
    (owner : Rule) → full.Parser → dispatch.Value → Full.Value owner → Nat → Prop
  | .initializer | .assignment_expression | .yield_expression => NodeValue src
  | _ => dispatch.ValueRel src

theorem EntryRel.forward {source : Source} {owner : Rule} (off : Full.driverRules owner ≠ true) :
    EntryRel source owner = dispatch.ValueRel source := by
  unfold Full.driverRules at off
  split at off <;> try contradiction
  unfold EntryRel
  split <;> first | rfl | contradiction

theorem EntryRel.value {source : Source} {owner : Rule} {out : full.Parser} {x : dispatch.Value}
    {v : Full.Value owner} {stop : Nat} (h : EntryRel source owner out x v stop) :
    dispatch.ValueRel source out x v stop := by
  unfold EntryRel at h
  split at h
  all_goals first | exact h | (obtain ⟨p, rfl, rel⟩ := h; exact ⟨v, HEq.rfl, rel⟩)

theorem change_relation {B : Type} {s out : full.Parser} {reply : Reply} {a : Initial.Reply B}
    {left right : full.Parser → dispatch.Value → B → Nat → Prop}
    (post : dispatch.StagePost left s reply out a)
    (convert : ∀ x v stop tr, a = .hit v stop tr → left out x v stop → right out x v stop) :
    dispatch.StagePost right s reply out a := by
  refine ⟨post.1, ?_⟩
  have result := post.2
  cases reply with
  | Err err => cases err <;> exact result
  | Ok x =>
    obtain ⟨v, stop, tr, hit, rel, tokens⟩ := result
    exact ⟨v, stop, tr, hit, convert x v stop tr hit rel, tokens⟩

def Children (src : Slice U8) (d : Nat) : Prop :=
  ∀ (s : full.Parser) (q : full.Request) (k : rule.Rule) (ctx : Initial.Context),
    q.depth.val = d → ctx.mode = specMode s.mode → q.context = full.project ctx → s.log.Valid →
    enter src s q k ⦃ next t => Delivers src q.depth.val (fun r out =>
      dispatch.StagePost (EntryRel (specSource src) (rule.decode k)) s r out
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
          (rule.decode k) ctx q.pos.val)) next t ⦄

end seedbed_typescript.parser.driver
