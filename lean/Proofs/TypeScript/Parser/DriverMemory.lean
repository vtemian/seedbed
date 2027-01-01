import Proofs.TypeScript.Parser.DriverMemoryKey
import Proofs.TypeScript.Parser.DriverJsxContext
import Proofs.TypeScript.Parser.Dispatch
import Spec.TypeScript.Full.DriverComplete
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver

open Spec.TypeScript

abbrev Reply := core.result.Result dispatch.Value dispatch.StageError
abbrev missed : Reply := .Err (.Parse .Miss)

namespace memory

def Guess.rule : Guess → rule.Rule
  | .Arrow => .Node .ArrowFunction
  | .Method => .Node .MethodDeclaration
  | .Mapped => .Node .MappedType
  | .Arguments => .Delimited .TypeArgumentsInExpression

def pick : rule.Rule → Option Guess
  | .Node .ArrowFunction => some .Arrow
  | .Node .MethodDeclaration => some .Method
  | .Node .MappedType => some .Mapped
  | .Delimited .TypeArgumentsInExpression => some .Arguments
  | _ => none

theorem guess_eq (k : rule.Rule) : guess k = ok (pick k) := by
  cases k with
  | Node k => cases k <;> rfl
  | Delimited k => cases k <;> rfl
  | _ => rfl

theorem guess_spec (k : rule.Rule) : guess k ⦃ r => ∀ g, r = some g → k = g.rule ⦄ := by
  rw [guess_eq, WP.spec_ok]
  intro g eq
  unfold pick at eq
  split at eq <;> cases eq <;> rfl

def Fact (src : Source) (lang : JavaScript.Language) (m : Missed) : Prop :=
  Plain m.context ∧ ∀ ctx : Initial.Context, ctx.mode = specMode m.mode →
    m.context = full.project ctx →
    Initial.run (JavaScript.grammar lang) src (Full.ranks.fuel src)
      (rule.decode m.guess.rule) ctx m.pos.val = .fail .miss

def Memory.Sound (src : Source) (lang : JavaScript.Language) (m : Memory) : Prop :=
  m.size.val ≤ 65536 ∧ (∀ n, m.limit = some n → Full.ranks.fuel src ≤ n.val) ∧
    ∀ x, Slot.Saved x ∈ m.rows.val → Fact src lang x

structure Eligible (src : reader.Input) (s : full.Parser) (k : rule.Rule) (q : full.Request)
    (m : Missed) : Prop where
  entry : src.entry = none
  target : k = m.guess.rule
  mode : m.mode = s.mode
  pos : m.pos = q.pos
  context : m.context = q.context
  plain : Plain q.context
  bound : q.pos.val ≤ (specSource src.src).length
  room : Full.ranks.fuel (specSource src.src) ≤ q.depth.val

theorem attempt_spec {src : reader.Input} {m : Memory}
    (sound : m.Sound (specSource src.src) src.spec.language)
    (s : full.Parser) (k : rule.Rule) (q : full.Request) :
    m.attempt src s k q ⦃ r => ∀ a, r = some a → Eligible src s k q a.missed ⦄ := by
  unfold Memory.attempt
  apply WP.spec_bind (guess_spec k)
  intro found target
  cases found with
  | none => simp
  | some g =>
    cases limit : m.limit with
    | none => simp
    | some n =>
      cases entry : src.entry with
      | some => simp [core.option.Option.is_none]
      | none =>
        simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
        split
        · rename_i room
          split
          · rename_i bound
            apply WP.spec_bind (plain_spec q.context)
            intro b plain
            cases b with
            | false => simp
            | true =>
              simp only [↓reduceIte, full.Parser.node_count, Std.bind_ok, WP.spec_ok]
              rintro a ⟨⟩
              exact ⟨entry, target g rfl, rfl, rfl, rfl, plain rfl, by simpa [specSource] using bound,
                (sound.2.1 n limit).trans room⟩
          · simp
        · simp

variable {lang : JavaScript.Language}

theorem knows_spec {src : Source} {m : Memory} (sound : m.Sound src lang) (x : Attempt)
    (plain : Plain x.missed.context) :
    m.knows x ⦃ r => r = true → Fact src lang x.missed ⦄ := by
  unfold Memory.knows
  simp only [alloc.vec.Vec.is_empty, Std.bind_ok]
  split
  · simp
  · rename_i filled
    apply WP.spec_bind (index_spec x.missed)
    intro i _
    have positive : 0 < m.rows.val.length := by
      cases rows : m.rows.val <;> simp_all
    step as ⟨j, hj⟩
    have inside : j.val < m.rows.val.length := by
      rw [hj]
      exact Nat.mod_lt _ (by simpa using positive)
    step as ⟨old, ho⟩
    cases old with
    | Empty => simp
    | Saved y =>
      have fact : Fact src lang y := sound.2.2 y (by
        rw [ho]
        exact List.getElem_mem _)
      apply WP.spec_mono (same_spec fact.1 plain)
      intro r same eq
      exact same eq ▸ fact

theorem known_spec {src : Source} {m : Memory} (sound : m.Sound src lang) (a : Option Attempt)
    (plain : ∀ x, a = some x → Plain x.missed.context) :
    (match a with
      | none => ok false
      | some x => m.knows x) ⦃ r => r = true → ∃ x, a = some x ∧ Fact src lang x.missed ⦄ := by
  cases a with
  | none => simp
  | some x =>
    apply WP.spec_mono (knows_spec sound x (plain x rfl))
    intro r known eq
    exact ⟨x, rfl, known eq⟩

theorem blank_spec (rows : Usize) :
    blank rows ⦃ slots => ∀ x, Slot.Saved x ∉ slots.val ⦄ := by
  unfold blank
  apply WP.spec_mono (alloc.vec.from_elem_global_spec Slot.Insts.CoreCloneClone Slot.Empty rows rfl)
  rintro slots ⟨eq, _⟩ x
  simp [eq]

private theorem place_spec {src : Source} {m : Memory} (sound : m.Sound src lang) {x : Missed}
    (fact : Fact src lang x) (v : alloc.vec.Vec Slot)
    (facts : ∀ y, Slot.Saved y ∈ v.val → Fact src lang y) :
    (if decide (v.length = 0) = true then ok { m with rows := v } else do
      let i ← index x
      let j ← i % alloc.vec.Vec.len v
      let (_, back) ← alloc.vec.Vec.index_mut
        (core.slice.index.SliceIndexUsizeSlice Slot) v j
      ok { m with rows := back (Slot.Saved x) }) ⦃ out => out.Sound src lang ⦄ := by
  split
  · rw [WP.spec_ok]
    exact ⟨sound.1, sound.2.1, facts⟩
  · rename_i filled
    apply WP.spec_bind (index_spec x)
    intro i _
    have positive : 0 < v.val.length := by
      cases rows : v.val <;> simp_all
    step as ⟨j, hj⟩
    have inside : j.val < v.val.length := by
      rw [hj]
      exact Nat.mod_lt _ (by simpa using positive)
    step as ⟨old, back, _, hback⟩
    subst back
    refine ⟨sound.1, sound.2.1, ?_⟩
    intro y mem
    simp only [alloc.vec.Vec.set_val_eq] at mem
    rcases List.mem_or_eq_of_mem_set mem with old | new
    · exact facts y old
    · cases new
      exact fact

theorem insert_spec {src : Source} {m : Memory} (sound : m.Sound src lang) {x : Missed}
    (fact : Fact src lang x) : m.insert x ⦃ out => out.Sound src lang ⦄ := by
  unfold Memory.insert
  simp only [alloc.vec.Vec.is_empty, Std.bind_ok]
  split
  · apply WP.spec_bind (blank_spec m.size)
    intro v none
    exact place_spec sound fact v fun y mem => (none y mem).elim
  · rw [Std.bind_ok]
    exact place_spec sound fact m.rows sound.2.2

theorem settle_spec {src : Source} {m : Memory} (sound : m.Sound src lang) (a : Option Attempt)
    (nodes : Usize) (r : Reply) (fact : ∀ x, a = some x → r = missed → Fact src lang x.missed) :
    m.settle a nodes r ⦃ out => out.Sound src lang ⦄ := by
  unfold Memory.settle
  cases a with
  | none => simpa using sound
  | some x =>
    dsimp only
    split
    · rcases r with _ | (_ | _ | _ | _ | _) | _
      case Err.Parse.Miss =>
        simpa using insert_spec sound (fact x rfl rfl)
      all_goals simpa using sound
    · simpa using sound

theorem fuel_eq (src : Slice U8) :
    Full.ranks.fuel (specSource src) = ((Slice.len src).val + 1) * 26 := by
  have levels : Full.ranks.levels = 26 := rfl
  rw [Initial.Ranks.fuel, levels]
  simp [specSource]

theorem ample_spec (length : Usize) :
    ample length ⦃ r => ∀ n, r = some n → n.val = (length.val + 1) * 26 ⦄ := by
  unfold ample
  simp only [LEVELS]
  step as ⟨i, hi⟩
  split
  · step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    simp [h2, h1]
  · simp

theorem size_spec (length : Usize) : size length ⦃ n => n.val ≤ 65536 ⦄ := by
  unfold size
  simp only [SPREAD, WAYS]
  split
  · step as ⟨i, hi⟩
    step as ⟨n, hn⟩
    scalar_tac
  · step as ⟨n, hn⟩
    scalar_tac

theorem new_spec (src : Slice U8) (language : JavaScript.Language) :
    Memory.new (Slice.len src) ⦃ m => m.Sound (specSource src) language ⦄ := by
  unfold Memory.new
  apply WP.spec_bind (ample_spec _)
  intro limit bound
  apply WP.spec_bind (size_spec _)
  intro n small
  rw [WP.spec_ok]
  refine ⟨small, ?_, by simp⟩
  intro n some
  rw [bound n some, fuel_eq]

theorem sufficient_depth_spec (src : Slice U8) :
    sufficient_depth (Slice.len src) ⦃ r => ∀ n, r = some n →
      2 * Full.ranks.fuel (specSource src) = n.val ⦄ := by
  unfold sufficient_depth
  simp only [ROOM]
  step as ⟨i, hi⟩
  split
  · step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    simp only [Option.some.injEq]
    rintro _ rfl
    rw [h2, h1, fuel_eq, Nat.mul_left_comm]
  · simp

end memory

abbrev Answer (src : reader.Input) (s : full.Parser) (q : full.Request) (k : rule.Rule)
    (ctx : Initial.Context) (r : Reply) (out : full.Parser) : Prop :=
  dispatch.StagePost (dispatch.EntryRel (specSource src.src) q.pos.val (rule.decode k)) s r out
    (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val (rule.decode k) ctx
      q.pos.val)

variable {src : reader.Input} {s out : full.Parser} {k : rule.Rule} {q : full.Request}
  {ctx : Initial.Context} {m : memory.Missed}

private theorem projected (can : memory.Eligible src s k q m)
    (hc : EntryContext (specSource src.src) s (rule.decode k) q.context ctx) :
    q.context = full.project ctx := by
  obtain ⟨guess, _, _, _⟩ := m
  have target := can.target
  subst target
  cases guess <;> exact hc

private theorem settled (can : memory.Eligible src s k q m) (ctx : Initial.Context) :
    Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val (rule.decode k) ctx
      q.pos.val = Initial.run (JavaScript.grammar src.spec.language) (specSource src.src)
        (Full.ranks.fuel (specSource src.src)) (rule.decode k) ctx q.pos.val := by
  have checked := JavaScript.grammar_checked src.spec.language
  have present : (JavaScript.grammar src.spec.language (rule.decode k)).isSome = true := by
    rw [JavaScript.grammar, JavaScript.specialize_present, ← rule.encode_available, rule.encode_decode]
    rfl
  obtain ⟨bytes, entry, _, _⟩ := src
  have entry := can.entry
  dsimp only at entry
  subst entry
  rw [Full.driver_grammar, reader.Input.run_language]
  rcases Initial.Ranks.run_outcome (ctx := ctx) checked present can.bound
      q.depth.val with exhausted | same
  · have finished := Initial.Ranks.run_settled (ctx := ctx) checked present can.bound
      (Nat.lt_of_lt_of_le (Initial.Ranks.enough _ _ _ _) can.room)
    rw [exhausted] at finished
    exact finished.elim
  · exact same

theorem Answer.skip (can : memory.Eligible src s k q m) (hm : ctx.mode = specMode s.mode)
    (hc : EntryContext (specSource src.src) s (rule.decode k) q.context ctx) (h : s.log.Valid)
    (fact : memory.Fact (specSource src.src) src.spec.language m) : Answer src s q k ctx missed s := by
  refine ⟨.refl h, rfl, ?_⟩
  rw [settled can]
  have known := fact.2 ctx (by rw [can.mode, hm]) (by rw [can.context, projected can hc])
  rw [← can.target, can.pos] at known
  exact known

theorem Answer.fact (can : memory.Eligible src s k q m) (hm : ctx.mode = specMode s.mode)
    (hc : EntryContext (specSource src.src) s (rule.decode k) q.context ctx)
    (post : Answer src s q k ctx missed out) :
    memory.Fact (specSource src.src) src.spec.language m := by
  refine ⟨can.context ▸ can.plain, ?_⟩
  intro other mode context
  have same : other = ctx := by
    apply full.project_inj
    · rw [mode, can.mode, hm]
    · rw [← projected can hc]
      exact can.plain.1
    · rw [← projected can hc, ← context, can.context]
  subst other
  have answer := post.2.2
  rw [settled can] at answer
  rw [← can.target, can.pos]
  exact answer

end seedbed_typescript.parser.driver
