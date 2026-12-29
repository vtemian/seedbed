import Proofs.TypeScript.Lexical.Resume
import Proofs.TypeScript.Parser.DriverStack
import Proofs.TypeScript.Parser.DriverMemory
import Proofs.TypeScript.Parser.DriverTokens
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
  rcases src with ⟨_, _ | _, _, _⟩ <;> rfl

theorem entered_twice (src : Input) (p q : Usize) :
    (src.entered p).entered q = src.entered p := by
  rcases src with ⟨_, _ | _, _, _⟩ <;> rfl

instance entered_fresh (src : Input) [fresh : src.Fresh] (pos : Usize) :
    (src.entered pos).Fresh := ⟨fresh.known⟩

end seedbed_typescript.parser.reader.Input

namespace seedbed_typescript.parser.driver

open Spec.TypeScript

abbrev Post := Reply → full.Parser → Prop

structure Around where
  rest : Option reader.Ahead
  mode : token.Mode
  pos : Usize

structure Kept (src : reader.Input) (around : Around) (m : memory.Memory) (t : tokens.Tokens) :
    Prop where
  seen : m.Sound (specSource src.src) (reader.specLanguage src.javascript)
  known : t.Sound src.src around.mode

structure Around.Shows (w : Around) (src : reader.Input) (a : reader.Ahead) : Prop where
  seen : src.ahead = some a
  known : a.Of src.src
  pos : a.pos = w.pos
  mode : a.mode = w.mode

abbrev runStack (w : Around) (next : Step) (src : reader.Input) (s : full.Parser) (stack : Stack)
    (m : memory.Memory) (t : tokens.Tokens) :=
  probe_incremental_input_loop next src.src src.entry w.rest src.javascript s w.mode stack m t w.pos

def Delivers (src : reader.Input) (depth : Nat) (Q : Post) (next : Step) (s : full.Parser) : Prop :=
  ∀ (limit : Usize) (xs : List Stack.Slot) (stack : Stack) (m : memory.Memory)
    (tokens : tokens.Tokens) (w : Around) (a : reader.Ahead) (P : Post),
    stack.Bounded xs limit → Kept src w m tokens → w.Shows src a →
    xs.length + depth ≤ limit.val →
    (∀ r out rest m' tokens', Q r out → Stack.Bounded rest xs limit → Kept src w m' tokens' →
      runStack w (.Done r) src out rest m' tokens' ⦃ v t => P v t ⦄) →
    runStack w next src s stack m tokens ⦃ v t => P v t ⦄

variable {src : reader.Input} {depth : Nat} {Q R : Post} {s : full.Parser} {r : Reply}

theorem Delivers.done (h : Q r s) : Delivers src depth Q (.Done r) s := by
  intro _ _ stack m tokens _ _ _ bounded kept _ _ finish
  exact finish r s stack m tokens h bounded kept

theorem Delivers.mono {step : Step} (h : Delivers src depth Q step s)
    (weaken : ∀ r out, Q r out → R r out) : Delivers src depth R step s := by
  intro limit xs stack m tokens w a P bounded kept shows room finish
  exact h limit xs stack m tokens w a P bounded kept shows room fun r out rest m' tokens' result =>
    finish r out rest m' tokens' (weaken r out result)

structure Launch (src : reader.Input) (s : full.Parser) (q : full.Request) (k : rule.Rule)
    (Q : Post) : Prop where
  answer : ∃ ctx : Initial.Context, ctx.mode = specMode s.mode ∧
    EntryContext (specSource src.src) s (rule.decode k) q.context ctx ∧ s.log.Valid ∧
    (∀ a : reader.Ahead, a.Of src.src → enter (src.seeing a) s q k ⦃ next t =>
      Delivers (src.seeing a) q.depth.val (Answer src s q k ctx) next t ⦄) ∧
    ∀ r out, Answer src s q k ctx r out → Q r out

variable {q child : full.Request} {k target : rule.Rule} {frame : Frame}

theorem Launch.mono (h : Launch src s q k Q) (weaken : ∀ r out, Q r out → R r out) :
    Launch src s q k R := by
  obtain ⟨ctx, hm, hc, valid, run, strong⟩ := h
  exact ⟨ctx, hm, hc, valid, run, fun r out post => weaken r out (strong r out post)⟩

private theorem Around.Shows.eq {w : Around} {a b : reader.Ahead} (h : w.Shows src a)
    (known : b.Of src.src) (pos : b.pos = w.pos) (mode : b.mode = w.mode) :
    reader.Input.seeing { src with ahead := w.rest } b = src := by
  rw [known.same h.known (pos.trans h.pos.symm) (mode.trans h.mode.symm)]
  obtain ⟨_, _, _, _⟩ := src
  have seen := h.seen
  dsimp only at seen
  subst seen
  rfl

private theorem scan_seeing_eq (src : reader.Input) [src.Fresh] {b : reader.Ahead}
    (known : b.Of src.src) : reader.scan (src.seeing b) = reader.scan src := by
  have fresh := src.seeing_fresh known
  have injective : Function.Injective specScan := by
    intro x y
    cases x <;> cases y <;>
      simp [specScan, specToken_injective.eq_iff, specLexError_injective.eq_iff]
  funext pos goal mode
  obtain ⟨x, hx, ex⟩ := file.result_of_spec (reader.scan_spec (src.seeing b) pos goal mode)
  obtain ⟨y, hy, ey⟩ := file.result_of_spec (reader.scan_spec src pos goal mode)
  rw [hx, hy, injective (ex.trans ey.symm)]

private theorem resume_binary_seeing (src : reader.Input) [src.Fresh] {b : reader.Ahead}
    (known : b.Of src.src) (u : full.Parser) (k : BinaryFrame) (v : dispatch.Value) :
    resume (src.seeing b) u (.Binary k) (.Ok v) = resume src u (.Binary k) (.Ok v) := by
  have scan := scan_seeing_eq src known
  have tail : binary.tail (src.seeing b) = binary.tail src := by
    funext s h x
    simp only [binary.tail, scan]
  have after : binary.after_type (src.seeing b) = binary.after_type src := by
    funext s h x
    simp only [binary.after_type, scan, tail]
  cases k <;>
    simp only [resume, resume_binary, binary.first, binary.right, binary.cast, after, tail]

private theorem resume_lookahead_spec (pos : Usize) (frame : Frame) (v : Reply) :
    resume_lookahead pos frame v ⦃ look =>
      look = pos ∨ ∃ k x, frame = .Binary k ∧ v = .Ok x ⦄ := by
  cases frame <;> try exact (WP.spec_ok pos).mpr (.inl rfl)
  rename_i k
  cases v with
  | Err => exact (WP.spec_ok pos).mpr (.inl rfl)
  | Ok x =>
    cases x <;> simp only [resume_lookahead, cursor.unpack, Std.bind_ok, WP.spec_ok] <;>
      exact .inr ⟨k, _, rfl, rfl⟩

private theorem after_pop {limit : Usize} {xs : List Stack.Slot} {P : Post}
    {inner : reader.Input} {attempt : Option memory.Attempt} {stack : Stack} {m : memory.Memory}
    {tokens : tokens.Tokens} {w : Around} {a : reader.Ahead} {pos : Usize}
    {v : Reply} {u : full.Parser} (bytes : inner.src = src.src)
    (language : inner.javascript = src.javascript)
    (bounded : stack.Bounded ((frame, src.entry, attempt, w.pos) :: xs) limit)
    (kept : Kept src w m tokens) (shows : w.Shows src a)
    (fact : ∀ x, attempt = some x → v = missed →
      memory.Fact (specSource src.src) src.spec.language x.missed)
    (after : resume src u frame v ⦃ next t => Delivers src depth Q next t ⦄)
    (room : xs.length + depth ≤ limit.val)
    (finish : ∀ r out rest m' tokens', Q r out → Stack.Bounded rest xs limit →
      Kept src w m' tokens' → runStack w (.Done r) src out rest m' tokens' ⦃ v t => P v t ⦄) :
    runStack { w with pos } (.Done v) inner u stack m tokens ⦃ v t => P v t ⦄ := by
  rw [runStack, probe_incremental_input_loop, bytes, language]
  apply WP.spec_bind (Stack.pop_bounded stack bounded)
  rintro ⟨top, smaller⟩ ⟨eq, popped⟩
  subst top
  simp only [List.head?_cons, full.Parser.node_count, Std.bind_ok]
  apply WP.spec_bind (memory.settle_spec kept.seen attempt _ v fact)
  intro m' sound'
  apply WP.spec_bind (resume_lookahead_spec w.pos frame v)
  intro look chosen
  apply ahead_spec (src := { src with ahead := w.rest }) kept.known look
  intro tokens' b known' of place same
  have eq : resume (reader.Input.seeing { src with ahead := w.rest } b) u frame v =
      resume src u frame v := by
    rcases chosen with fixed | ⟨k, x, rfl, rfl⟩
    · rw [shows.eq of (place.trans fixed) same]
    · have fresh : src.Fresh := by
        constructor
        intro c seen
        rw [shows.seen] at seen
        cases seen
        exact shows.known
      exact resume_binary_seeing src of u k x
  rw [eq]
  apply WP.spec_bind after
  rintro ⟨last, out⟩ tail
  exact tail limit xs smaller m' tokens' w a P popped ⟨sound', known'⟩ shows room finish

private theorem pushed_spec {limit : Usize} {xs : List Stack.Slot} {P T : Post}
    {inner : reader.Input} {attempt : Option memory.Attempt} {stack : Stack} {m : memory.Memory}
    {tokens : tokens.Tokens} {w : Around} {a : reader.Ahead}
    (bytes : inner.src = src.src) (language : inner.javascript = src.javascript)
    (hd : child.depth.val < depth)
    (bounded : stack.Bounded xs limit) (kept : Kept src w m tokens) (shows : w.Shows src a)
    (room : xs.length + depth ≤ limit.val)
    (run : ∀ b : reader.Ahead, b.Of inner.src → enter (inner.seeing b) s child target ⦃ next t =>
      Delivers (inner.seeing b) child.depth.val T next t ⦄)
    (fact : ∀ v u, T v u → ∀ x, attempt = some x → v = missed →
      memory.Fact (specSource src.src) src.spec.language x.missed)
    (after : ∀ v t, T v t →
      resume src t frame v ⦃ next u => Delivers src depth Q next u ⦄)
    (finish : ∀ r out rest m' tokens', Q r out → Stack.Bounded rest xs limit →
      Kept src w m' tokens' → runStack w (.Done r) src out rest m' tokens' ⦃ v t => P v t ⦄) :
    (do
      let larger ← Stack.push stack (frame, src.entry, attempt, w.pos)
      let tokens ← tokens.load inner.src child.pos w.mode
      let i ← ahead { inner with ahead := w.rest } tokens child.pos
      let (next, t) ← enter i s child target
      runStack { w with pos := child.pos } next inner t larger m tokens) ⦃ v t => P v t ⦄ := by
  have space : xs.length < limit.val :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_of_lt hd)) room
  have fits (x : Stack.Slot) : (x :: xs).length + child.depth.val ≤ limit.val := by
    rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1]
    exact Nat.le_trans (Nat.add_le_add_left hd _) room
  apply WP.spec_bind (Stack.push_bounded stack (frame, src.entry, attempt, w.pos) bounded space)
  intro larger pushed
  apply ahead_spec (src := { inner with ahead := w.rest })
    (show tokens.Sound inner.src w.mode by rw [bytes]; exact kept.known) child.pos
  intro tokens' b known' of place same
  apply WP.spec_bind (run b of)
  rintro ⟨next, t⟩ go
  apply go limit _ larger m tokens' { w with pos := child.pos } b P pushed
    ⟨by
      change m.Sound (specSource inner.src) (reader.specLanguage inner.javascript)
      rw [bytes, language]
      exact kept.seen, known'⟩ ⟨rfl, of, place, same⟩ (fits _)
  intro v u rest m' tokens'' result suffix kept'
  have kept' : Kept src w m' tokens'' :=
    ⟨by rw [← bytes, ← language]; exact kept'.seen, by rw [← bytes]; exact kept'.known⟩
  exact after_pop bytes language suffix kept' shows (fact v u result) (after v u result) room finish

theorem Delivers.call (hd : child.depth.val < depth) (start : Launch src s child target R)
    (after : ∀ v t, R v t →
      resume src t frame v ⦃ next u => Delivers src depth Q next u ⦄) :
    Delivers src depth Q (.Call target child frame) s := by
  obtain ⟨ctx, hm, hc, valid, run, strong⟩ := start
  intro limit xs stack m tokens w a P bounded kept shows room finish
  rw [runStack, probe_incremental_input_loop]
  apply WP.spec_bind (memory.attempt_spec (src := { src with ahead := w.rest }) kept.seen s target child)
  intro attempt can
  replace can : ∀ x, attempt = some x → memory.Eligible src s target child x.missed :=
    fun x eq => { can x eq with }
  apply WP.spec_bind (memory.known_spec kept.seen attempt
    (fun x eq => (can x eq).context ▸ (can x eq).plain))
  intro known hit
  cases known with
  | true =>
    obtain ⟨x, eq, fact⟩ := hit rfl
    simp only [↓reduceIte]
    apply ahead_spec (src := { src with ahead := w.rest }) kept.known w.pos
    intro tokens' b known' of place same
    rw [shows.eq of place same]
    apply WP.spec_bind (after missed s (strong _ _ (Answer.skip (can x eq) hm hc valid fact)))
    rintro ⟨next, t⟩ tail
    exact tail limit xs stack m tokens' w a P bounded ⟨kept.seen, known'⟩ shows room finish
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply pushed_spec rfl rfl hd bounded kept shows room run ?_
      (fun v t post => after v t (strong v t post)) finish
    intro v u result x eq miss
    subst v
    exact Answer.fact (can x eq) hm hc result

private theorem doc_step (pos : Usize) (stack : Stack) (m : memory.Memory)
    (tokens : tokens.Tokens) (w : Around) :
    runStack w (.Doc target child frame pos) src s stack m tokens = (do
      let larger ← Stack.push stack (frame, src.entry, none, w.pos)
      let tokens ← tokens.load (src.entered pos).src child.pos w.mode
      let i ← ahead { src.entered pos with ahead := w.rest } tokens child.pos
      let (next, t) ← enter i s child target
      runStack { w with pos := child.pos } next (src.entered pos) t larger m tokens) := by
  rw [runStack, probe_incremental_input_loop]
  rcases src with ⟨_, _ | _, _, _⟩ <;>
    simp only [core.option.Option.is_none, Option.isNone_none, Option.isNone_some, ↓reduceIte,
      Bool.false_eq_true, Std.bind_ok, reader.Input.entered, runStack]

theorem Delivers.doc {pos : Usize} (hd : child.depth.val < depth)
    (start : Launch (src.entered pos) s child target R)
    (after : ∀ v t, R v t →
      resume src t frame v ⦃ next u => Delivers src depth Q next u ⦄) :
    Delivers src depth Q (.Doc target child frame pos) s := by
  obtain ⟨ctx, _, _, _, run, strong⟩ := start
  intro limit xs stack m tokens w a P bounded kept shows room finish
  rw [doc_step]
  exact pushed_spec rfl rfl hd bounded kept shows room run (by simp)
    (fun v t post => after v t (strong v t post)) finish

theorem Delivers.run (start : Launch src s q k Q) :
    probe_incremental_input src s q k ⦃ r out => Q r out ⦄ := by
  obtain ⟨ctx, _, _, _, run, strong⟩ := start
  unfold probe_incremental_input
  apply WP.spec_bind (memory.new_spec src.src src.spec.language)
  intro m sound
  apply WP.spec_bind (tokens.Tokens.new_spec src.src s.mode)
  intro tokens known
  apply ahead_spec known q.pos
  intro tokens' a known' of place same
  apply WP.spec_bind (run a of)
  rintro ⟨next, t⟩ go
  apply go q.depth [] _ m tokens' ⟨src.ahead, s.mode, q.pos⟩ a Q (Stack.empty_bounded _)
    ⟨sound, known'⟩ ⟨rfl, of, place, same⟩ (by simp)
  intro v out rest m' _ result suffix _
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
