import Proofs.TypeScript.Parser.DriverStack
import Proofs.TypeScript.Parser.DriverMemory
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

abbrev Post := Reply → full.Parser → Prop

abbrev runStack (next : Step) (src : reader.Input) (s : full.Parser) (stack : Stack)
    (m : memory.Memory) :=
  probe_incremental_input_loop next src.src src.entry s stack m

def Delivers (src : reader.Input) (depth : Nat) (Q : Post) (next : Step) (s : full.Parser) : Prop :=
  ∀ (limit : Usize) (xs : List Stack.Slot) (stack : Stack) (m : memory.Memory) (P : Post),
    stack.Bounded xs limit → m.Sound (specSource src.src) → xs.length + depth ≤ limit.val →
    (∀ r out rest m', Q r out → Stack.Bounded rest xs limit → m'.Sound (specSource src.src) →
      runStack (.Done r) src out rest m' ⦃ v t => P v t ⦄) →
    runStack next src s stack m ⦃ v t => P v t ⦄

variable {src : reader.Input} {depth : Nat} {Q R : Post} {s : full.Parser} {r : Reply}

theorem Delivers.done (h : Q r s) : Delivers src depth Q (.Done r) s := by
  intro _ _ stack m _ bounded sound _ finish
  exact finish r s stack m h bounded sound

theorem Delivers.mono {step : Step} (h : Delivers src depth Q step s)
    (weaken : ∀ r out, Q r out → R r out) : Delivers src depth R step s := by
  intro limit xs stack m P bounded sound room finish
  exact h limit xs stack m P bounded sound room fun r out rest m' result =>
    finish r out rest m' (weaken r out result)

structure Launch (src : reader.Input) (s : full.Parser) (q : full.Request) (k : rule.Rule)
    (Q : Post) : Prop where
  answer : ∃ ctx : Initial.Context, ctx.mode = specMode s.mode ∧
    EntryContext (specSource src.src) s (rule.decode k) q.context ctx ∧ s.log.Valid ∧
    enter src s q k ⦃ next t => Delivers src q.depth.val (Answer src s q k ctx) next t ⦄ ∧
    ∀ r out, Answer src s q k ctx r out → Q r out

variable {q child : full.Request} {k target : rule.Rule} {frame : Frame}

theorem Launch.mono (h : Launch src s q k Q) (weaken : ∀ r out, Q r out → R r out) :
    Launch src s q k R := by
  obtain ⟨ctx, hm, hc, valid, run, strong⟩ := h
  exact ⟨ctx, hm, hc, valid, run, fun r out post => weaken r out (strong r out post)⟩

private theorem after_pop {limit : Usize} {xs : List Stack.Slot} {P : Post}
    {inner : reader.Input} {attempt : Option memory.Attempt} {stack : Stack} {m : memory.Memory}
    {v : Reply} {u : full.Parser} (bytes : inner.src = src.src)
    (bounded : stack.Bounded ((frame, src.entry, attempt) :: xs) limit)
    (sound : m.Sound (specSource src.src))
    (fact : ∀ x, attempt = some x → v = missed → memory.Fact (specSource src.src) x.missed)
    (after : resume src u frame v ⦃ next t => Delivers src depth Q next t ⦄)
    (room : xs.length + depth ≤ limit.val)
    (finish : ∀ r out rest m', Q r out → Stack.Bounded rest xs limit →
      m'.Sound (specSource src.src) → runStack (.Done r) src out rest m' ⦃ v t => P v t ⦄) :
    runStack (.Done v) inner u stack m ⦃ v t => P v t ⦄ := by
  rw [runStack, probe_incremental_input_loop, bytes]
  apply WP.spec_bind (Stack.pop_bounded stack bounded)
  rintro ⟨top, smaller⟩ ⟨eq, popped⟩
  subst top
  simp only [List.head?_cons, full.Parser.node_count, Std.bind_ok]
  apply WP.spec_bind (memory.settle_spec sound attempt _ v fact)
  intro m' sound'
  apply WP.spec_bind after
  rintro ⟨last, out⟩ tail
  exact tail limit xs smaller m' P popped sound' room finish

private theorem pushed_spec {limit : Usize} {xs : List Stack.Slot} {P T : Post}
    {inner : reader.Input} {attempt : Option memory.Attempt} {stack : Stack} {m : memory.Memory}
    (bytes : inner.src = src.src) (hd : child.depth.val < depth)
    (bounded : stack.Bounded xs limit) (sound : m.Sound (specSource src.src))
    (room : xs.length + depth ≤ limit.val)
    (run : enter inner s child target ⦃ next t => Delivers inner child.depth.val T next t ⦄)
    (fact : ∀ v u, T v u → ∀ x, attempt = some x → v = missed →
      memory.Fact (specSource src.src) x.missed)
    (after : ∀ v t, T v t →
      resume src t frame v ⦃ next u => Delivers src depth Q next u ⦄)
    (finish : ∀ r out rest m', Q r out → Stack.Bounded rest xs limit →
      m'.Sound (specSource src.src) → runStack (.Done r) src out rest m' ⦃ v t => P v t ⦄) :
    (do
      let larger ← Stack.push stack (frame, src.entry, attempt)
      let (next, t) ← enter inner s child target
      runStack next inner t larger m) ⦃ v t => P v t ⦄ := by
  have space : xs.length < limit.val :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_of_lt hd)) room
  have fits (x : Stack.Slot) : (x :: xs).length + child.depth.val ≤ limit.val := by
    rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1]
    exact Nat.le_trans (Nat.add_le_add_left hd _) room
  apply WP.spec_bind (Stack.push_bounded stack (frame, src.entry, attempt) bounded space)
  intro larger pushed
  apply WP.spec_bind run
  rintro ⟨next, t⟩ go
  apply go limit _ larger m P pushed (by rw [bytes]; exact sound) (fits _)
  intro v u rest m' result suffix sound'
  rw [bytes] at sound'
  exact after_pop bytes suffix sound' (fact v u result) (after v u result) room finish

theorem Delivers.call (hd : child.depth.val < depth) (start : Launch src s child target R)
    (after : ∀ v t, R v t →
      resume src t frame v ⦃ next u => Delivers src depth Q next u ⦄) :
    Delivers src depth Q (.Call target child frame) s := by
  obtain ⟨ctx, hm, hc, valid, run, strong⟩ := start
  intro limit xs stack m P bounded sound room finish
  rw [runStack, probe_incremental_input_loop]
  apply WP.spec_bind (memory.attempt_spec sound s target child)
  intro attempt can
  apply WP.spec_bind (memory.known_spec sound attempt
    (fun x eq => (can x eq).context ▸ (can x eq).plain))
  intro known hit
  cases known with
  | true =>
    obtain ⟨x, eq, fact⟩ := hit rfl
    simp only [↓reduceIte]
    apply WP.spec_bind (after missed s (strong _ _ (Answer.skip (can x eq) hm hc valid fact)))
    rintro ⟨next, t⟩ tail
    exact tail limit xs stack m P bounded sound room finish
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply pushed_spec rfl hd bounded sound room run ?_
      (fun v t post => after v t (strong v t post)) finish
    intro v u result x eq miss
    subst v
    exact Answer.fact (can x eq) hm hc result

private theorem doc_step (pos : Usize) (stack : Stack) (m : memory.Memory) :
    runStack (.Doc target child frame pos) src s stack m = (do
      let larger ← Stack.push stack (frame, src.entry, none)
      let (next, t) ← enter (src.entered pos) s child target
      runStack next (src.entered pos) t larger m) := by
  rw [runStack, probe_incremental_input_loop]
  rcases src with ⟨_, _ | _⟩ <;>
    simp only [core.option.Option.is_none, Option.isNone_none, Option.isNone_some, ↓reduceIte,
      Bool.false_eq_true, Std.bind_ok, reader.Input.entered, runStack]

theorem Delivers.doc {pos : Usize} (hd : child.depth.val < depth)
    (start : Launch (src.entered pos) s child target R)
    (after : ∀ v t, R v t →
      resume src t frame v ⦃ next u => Delivers src depth Q next u ⦄) :
    Delivers src depth Q (.Doc target child frame pos) s := by
  obtain ⟨ctx, _, _, _, run, strong⟩ := start
  intro limit xs stack m P bounded sound room finish
  rw [doc_step]
  exact pushed_spec rfl hd bounded sound room run (by simp)
    (fun v t post => after v t (strong v t post)) finish

theorem Delivers.run (start : Launch src s q k Q) :
    probe_incremental_input src s q k ⦃ r out => Q r out ⦄ := by
  obtain ⟨ctx, _, _, _, run, strong⟩ := start
  unfold probe_incremental_input
  apply WP.spec_bind (memory.new_spec src.src)
  intro m sound
  apply WP.spec_bind run
  rintro ⟨next, t⟩ go
  apply go q.depth [] _ m Q (Stack.empty_bounded _) sound (by simp)
  intro v out rest m' result suffix _
  rw [runStack, probe_incremental_input_loop]
  apply WP.spec_bind (Stack.pop_bounded rest suffix)
  rintro ⟨top, smaller⟩ ⟨eq, _⟩
  subst top
  simpa using strong v out result

abbrev NodeValue := dispatch.NodeValue
abbrev EntryRel := dispatch.EntryRel

def Children (src : reader.Input) (d : Nat) : Prop :=
  ∀ (s : full.Parser) (q : full.Request) (k : rule.Rule) (ctx : Initial.Context),
    q.depth.val = d → ctx.mode = specMode s.mode →
    EntryContext (specSource src.src) s (rule.decode k) q.context ctx → s.log.Valid →
    Launch src s q k (Answer src s q k ctx)

end seedbed_typescript.parser.driver
