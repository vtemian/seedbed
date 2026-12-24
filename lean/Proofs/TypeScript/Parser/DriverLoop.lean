import Proofs.TypeScript.Parser.DriverStack
import Proofs.TypeScript.Parser.DriverJsxContext
import Proofs.TypeScript.Parser.Dispatch
import Proofs.TypeScript.Parser.DriverScan
import Spec.TypeScript.Full.DriverRun
import Spec.TypeScript.Full.ReadEntry
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.reader.Input

def entered (src : Input) (pos : Usize) : Input :=
  { src with entry := match src.entry with
    | none => some pos
    | some start => some start }

theorem entered_spec (src : Input) (pos : Usize) :
    (src.entered pos).spec = src.spec.entered pos.val := by
  rcases src with ⟨_, _ | _⟩ <;> rfl

theorem entered_twice (src : Input) (p q : Usize) :
    (src.entered p).entered q = src.entered p := by
  rcases src with ⟨_, _ | _⟩ <;> rfl

end seedbed_typescript.parser.reader.Input

namespace seedbed_typescript.parser.driver

open Spec.TypeScript

abbrev Reply := core.result.Result dispatch.Value dispatch.StageError
abbrev Post := Reply → full.Parser → Prop

abbrev runStack (next : Step) (src : reader.Input) (s : full.Parser) (stack : Stack) :=
  probe_incremental_input_loop next src.src src.entry s stack

def Delivers (src : reader.Input) (depth : Nat) (Q : Post) (next : Step) (s : full.Parser) : Prop :=
  ∀ (limit : Usize) (xs : List Stack.Slot) (stack : Stack) (P : Post),
    stack.Bounded xs limit → xs.length + depth ≤ limit.val →
    (∀ r out rest, Q r out → Stack.Bounded rest xs limit →
      runStack (.Done r) src out rest ⦃ v t => P v t ⦄) →
    runStack next src s stack ⦃ v t => P v t ⦄

variable {src : reader.Input} {depth : Nat} {Q R : Post} {s : full.Parser} {r : Reply}

theorem Delivers.done (h : Q r s) : Delivers src depth Q (.Done r) s := by
  intro _ _ stack _ bounded _ finish
  exact finish r s stack h bounded

private theorem Delivers.withEntry {child : full.Request} {target : rule.Rule}
    {frame : Frame} {next : Step} (entry : Option Usize)
    (hd : child.depth.val < depth)
    (start : enter { src with entry } s child target ⦃ next t =>
      Delivers { src with entry } child.depth.val R next t ⦄)
    (after : ∀ v t, R v t →
      resume src t frame v ⦃ next u => Delivers src depth Q next u ⦄)
    (launch : ∀ stack, runStack next src s stack = (do
      let larger ← Stack.push stack (frame, src.entry)
      let (k, t) ← enter { src with entry } s child target
      runStack k { src with entry } t larger)) :
    Delivers src depth Q next s := by
  intro limit xs stack P bounded room finish
  have space : xs.length < limit.val := by
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_of_lt hd)) room
  have fits : ((frame, src.entry) :: xs).length + child.depth.val ≤ limit.val := by
    rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1]
    exact Nat.le_trans (Nat.add_le_add_left hd _) room
  rw [launch]
  apply WP.spec_bind (Stack.push_bounded stack (frame, src.entry) bounded space)
  intro larger pushed
  apply WP.spec_bind start
  rintro ⟨k, t⟩ go
  apply go limit ((frame, src.entry) :: xs) larger P pushed fits
  intro v u rest result suffix
  rw [runStack, probe_incremental_input_loop]
  apply WP.spec_bind (Stack.pop_bounded rest suffix)
  rintro ⟨top, smaller⟩ ⟨eq, popped⟩
  subst top
  apply WP.spec_bind (after v u result)
  rintro ⟨last, out⟩ tail
  exact tail limit xs smaller P popped room finish

theorem Delivers.call {child : full.Request} {target : rule.Rule} {frame : Frame}
    (hd : child.depth.val < depth)
    (start : enter src s child target ⦃ next t => Delivers src child.depth.val R next t ⦄)
    (after : ∀ v t, R v t →
      resume src t frame v ⦃ next u => Delivers src depth Q next u ⦄) :
    Delivers src depth Q (.Call target child frame) s := by
  apply Delivers.withEntry (src := src) src.entry hd start after
  intro stack
  rw [runStack, probe_incremental_input_loop]

theorem Delivers.doc {child : full.Request} {target : rule.Rule} {frame : Frame} {pos : Usize}
    (hd : child.depth.val < depth)
    (start : enter (src.entered pos) s child target ⦃ next t =>
      Delivers (src.entered pos) child.depth.val R next t ⦄)
    (after : ∀ v t, R v t →
      resume src t frame v ⦃ next u => Delivers src depth Q next u ⦄) :
    Delivers src depth Q (.Doc target child frame pos) s := by
  apply Delivers.withEntry (src := src) (src.entered pos).entry hd start after
  intro stack
  rw [runStack, probe_incremental_input_loop]
  rcases src with ⟨_, _ | _⟩ <;>
    simp [core.option.Option.is_none, Std.bind_ok, reader.Input.entered, runStack]

theorem Delivers.run {q : full.Request} {k : rule.Rule}
    (start : enter src s q k ⦃ next t => Delivers src q.depth.val Q next t ⦄) :
    probe_incremental_input src s q k ⦃ r out => Q r out ⦄ := by
  unfold probe_incremental_input
  apply WP.spec_bind start
  rintro ⟨next, t⟩ go
  apply go q.depth [] _ Q (Stack.empty_bounded _) (by simp)
  intro v out rest result suffix
  rw [runStack, probe_incremental_input_loop]
  apply WP.spec_bind (Stack.pop_bounded rest suffix)
  rintro ⟨top, smaller⟩ ⟨eq, _⟩
  subst top
  simpa using result

abbrev NodeValue := dispatch.NodeValue
abbrev EntryRel := dispatch.EntryRel

def Children (src : reader.Input) (d : Nat) : Prop :=
  ∀ (s : full.Parser) (q : full.Request) (k : rule.Rule) (ctx : Initial.Context),
    q.depth.val = d → ctx.mode = specMode s.mode →
    EntryContext (specSource src.src) s (rule.decode k) q.context ctx → s.log.Valid →
    enter src s q k ⦃ next t => Delivers src q.depth.val (fun r out =>
      dispatch.StagePost (EntryRel (specSource src.src) q.pos.val (rule.decode k)) s r out
        (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
          (rule.decode k) ctx q.pos.val)) next t ⦄

end seedbed_typescript.parser.driver
