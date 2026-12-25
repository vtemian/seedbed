import Proofs.TypeScript.Check.RegexReferences
import Proofs.TypeScript.Check.RegexSetMain
import Spec.TypeScript.Regex.Pattern
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.regex.pattern

open Spec.TypeScript
open view log context hex property ranges groups

structure Moves (v : View) (s : Seen) (p : Regex.Read Regex.State) (pos : Nat) (r : Found)
    (g : Groups) (after : Log) : Prop where
  available : r.value = p.value.available
  done : Done v s p.next p.issues r.next after
  models : Models g p.value.groups pos

theorem escape_sign (c : U32) : (match c with
    | 66#uscalar => ok true
    | 98#uscalar => ok true
    | _ => ok false : Result Bool) ⦃ r => r = (c.val == 98 || c.val == 66) ⦄ := by
  split
  · exact (WP.spec_ok _).mpr (by decide)
  · exact (WP.spec_ok _).mpr (by decide)
  next a1 a2 =>
    have b1 : (c.val == 66) = false :=
      beq_eq_false_iff_ne.mpr fun e => a1 (UScalar.eq_of_val_eq e)
    have b2 : (c.val == 98) = false :=
      beq_eq_false_iff_ne.mpr fun e => a2 (UScalar.eq_of_val_eq e)
    rw [WP.spec_ok, b1, b2]
    rfl

def ordinaryStep (ctx : Regex.Context) (g : Regex.Groups) (pos : Nat) : Regex.Read Regex.State :=
  let c := ctx.input.code (pos + 1)
  match Regex.classEscape ctx pos with
  | some p => Regex.advance g p
  | none =>
    if 49 ≤ c && c ≤ 57 then Regex.groupStep (Regex.decimalReference ctx.input g pos) true
    else Regex.advance g (Regex.characterEscape ctx pos true)

theorem step_generates (ctx : Regex.Context) (g : Regex.Groups) (pos : Nat) :
    Regex.escapeStep ctx g pos =
      let c := ctx.input.code (pos + 1)
      if c == 98 || c == 66 then ⟨⟨g, false⟩, pos + 2, []⟩
      else if c == 107 then Regex.groupStep (Regex.namedReference ctx g pos) true
      else if c == 113 && ctx.mode == .sets then
        ⟨⟨g, true⟩, pos + 2, [⟨.stringAtom, pos, pos + 2⟩]⟩
      else ordinaryStep ctx g pos := by
  unfold Regex.escapeStep ordinaryStep
  dsimp only
  cases Regex.classEscape ctx pos <;> rfl

theorem ordinary_spec {ctx : Context} (fits : ctx.input.Fits) {g : Groups} {p : Regex.Groups}
    (pos : Usize) (inside : pos.val < ctx.input.spec.size) (h : Models g p pos.val) (found : U32)
    (code_ : found.val = ctx.input.spec.code (pos.val + 1)) {log : Log} {s : Seen}
    (t : Tracks log s) :
    (do
      let (o, log1) ← class_escape ctx pos log
      match o with
      | none =>
        let (log2, b2) ←
          if 49#u32 <= found then do
            let b3 ← if found <= 57#u32 then ok true else ok false
            ok (log1, b3)
          else ok (log1, false)
        if b2 then
          let (i, g1) ← decimal_reference ctx.input g pos
          let f ← atom i
          ok (f, g1, log2)
        else
          let (q, log3) ← escape.character_escape ctx pos true log2
          let f ← atom q.next
          ok (f, g, log3)
      | some c =>
        let f ← atom c.next
        ok (f, g, log1)) ⦃ r g1 after =>
          Moves ctx.input s (ordinaryStep ctx.spec p pos.val) (pos.val + 1) r g1 after ⦄ := by
  unfold ordinaryStep atom
  rw [show ctx.spec.input = ctx.input.spec from rfl]
  dsimp only
  apply WP.spec_bind (class_escape_spec fits pos inside t)
  rintro ⟨o, log1⟩ got
  simp only [Std.uncurry_apply_pair, Std.bind_ok] at got ⊢
  cases hit : Regex.classEscape ctx.spec pos.val with
  | some q =>
    rw [hit] at got
    cases o with
    | none => exact got.elim
    | some f =>
      exact (WP.spec_ok _).mpr ⟨rfl, got.done, h.later (Nat.le_succ _)⟩
  | none =>
    rw [hit] at got
    cases o with
    | some f => exact got.elim
    | none =>
      rw [show log1 = log from got]
      dsimp only
      have range_ : (if 49#u32 <= found then do
            let b3 ← if found <= 57#u32 then ok true else ok false
            ok (log, b3)
          else ok (log, false) : Result (Log × Bool)) ⦃ q => q = (log,
            decide (49 ≤ found.val) && decide (found.val ≤ 57)) ⦄ := by
        by_cases low : 49 ≤ found.val
        · by_cases high : found.val ≤ 57
          · rw [ite_eq_left (by scalar_tac), ite_eq_left (by scalar_tac), Std.bind_ok, WP.spec_ok,
              decide_eq_true low, decide_eq_true high]
            rfl
          · rw [ite_eq_left (by scalar_tac), ite_eq_right (by scalar_tac), Std.bind_ok, WP.spec_ok,
              decide_eq_true low, decide_eq_false high]
            rfl
        · rw [ite_eq_right (by scalar_tac), WP.spec_ok, decide_eq_false low]
          rfl
      apply WP.spec_bind range_
      rintro _ rfl
      simp only [Std.uncurry_apply_pair]
      rw [← code_]
      cases (decide (49 ≤ found.val) && decide (found.val ≤ 57)) with
      | true =>
        simp only [↓reduceIte]
        apply WP.spec_bind (decimal_reference_spec fits pos inside h t)
        rintro ⟨i, g1⟩ found_
        simp only [Std.uncurry_apply_pair] at found_ ⊢
        exact (WP.spec_ok _).mpr ⟨rfl, found_.done, found_.models⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_bind (escape.character_escape_spec fits pos true inside t)
        rintro ⟨q, log3⟩ found_
        simp only [Std.uncurry_apply_pair] at found_ ⊢
        exact (WP.spec_ok _).mpr ⟨rfl, found_.2, h.later (Nat.le_succ _)⟩

theorem escape_spec {ctx : Context} (fits : ctx.input.Fits) {g : Groups} {p : Regex.Groups}
    (pos : Usize) (inside : pos.val < ctx.input.spec.size) (h : Models g p pos.val) {log : Log}
    {s : Seen} (t : Tracks log s) :
    pattern.escape ctx g pos log ⦃ r g1 after =>
      Moves ctx.input s (Regex.escapeStep ctx.spec p pos.val) (pos.val + 1) r g1 after ⦄ := by
  have room := fits.size
  have size := ctx.input.spec_size
  have over : pos.val + 2 ≤ Usize.max := by scalar_tac
  rw [step_generates]
  unfold pattern.escape
  rw [show ctx.spec.input = ctx.input.spec from rfl]
  dsimp only
  apply WP.spec_bind (ahead_spec ctx.input pos 1#usize)
  intro c hc
  have ordinary := ordinary_spec fits pos inside h c hc t
  rw [show ctx.input.spec.code (pos.val + 1) = c.val from hc.symm]
  apply WP.spec_bind (escape_sign c)
  rintro b rfl
  cases (c.val == 98 || c.val == 66) with
  | true =>
    simp only [↓reduceIte, boundary, Std.bind_ok]
    step as ⟨i, hi⟩
    exact ⟨rfl, ⟨hi, t⟩, h.later (Nat.le_succ _)⟩
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [show (c.val == 107) = decide (c = 107#u32) from beq_of c 107#u32,
    show (c.val == 113) = decide (c = 113#u32) from beq_of c 113#u32]
  by_cases named : c = 107#u32
  · rw [ite_eq_left named, ite_eq_left (decide_eq_true named)]
    unfold atom
    apply WP.spec_bind (named_reference_spec fits pos inside h t)
    rintro ⟨i, g1, log1⟩ got
    simp only [Std.uncurry_apply_pair, Std.bind_ok] at got ⊢
    exact (WP.spec_ok _).mpr ⟨rfl, got.done, got.models⟩
  rw [ite_eq_right named, ite_eq_right (show ¬ decide (c = 107#u32) = true by simpa using named)]
  by_cases quoted : c = 113#u32
  · rw [ite_eq_left quoted, decide_eq_true quoted, Bool.true_and]
    apply WP.spec_bind (sets_spec ctx.mode)
    rintro b hb
    rw [show (ctx.spec.mode == .sets) = b from hb.symm]
    cases b with
    | true =>
      simp only [↓reduceIte, atom]
      step as ⟨i, hi⟩
      apply WP.spec_bind (note_spec t ctx.input Fault.StringAtom pos i)
      intro log1 t1
      rw [hi] at t1
      exact (WP.spec_ok _).mpr ⟨rfl, ⟨hi, t1⟩, h.later (Nat.le_succ _)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ordinary
  · rw [ite_eq_right quoted, decide_eq_false quoted, Bool.false_and, ite_eq_right Bool.false_ne_true]
    exact ordinary

theorem close_spec {ctx : Context} (fits : ctx.input.Fits) {g : Groups} {p : Regex.Groups}
    (pos : Usize) (inside : pos.val < ctx.input.spec.size) (h : Models g p pos.val) {log : Log}
    {s : Seen} (t : Tracks log s) :
    close ctx g pos log ⦃ r g1 after => Moves ctx.input s (match p.leave with
      | some (outer, ok) => ⟨⟨outer, ok⟩, pos.val + 1, []⟩
      | none => ⟨⟨p, true⟩, pos.val + 1, [⟨.unexpected, pos.val, pos.val + 1⟩]⟩)
        (pos.val + 1) r g1 after ⦄ := by
  have room := fits.size
  have size := ctx.input.spec_size
  have over : pos.val + 1 ≤ Usize.max := by scalar_tac
  unfold close
  apply WP.spec_bind (leave_spec h)
  rintro ⟨o, g1⟩ got
  simp only [Std.uncurry_apply_pair] at got ⊢
  cases out : p.leave with
  | none =>
    rw [out] at got
    obtain ⟨rfl, rfl⟩ := got
    unfold atom
    step as ⟨i, hi⟩
    apply WP.spec_bind (note_spec t ctx.input Fault.Unexpected pos i)
    intro log1 t1
    rw [hi] at t1
    exact (WP.spec_ok _).mpr ⟨rfl, ⟨hi, t1⟩, h.later (Nat.le_succ _)⟩
  | some q =>
    rw [out] at got
    obtain ⟨rfl, m⟩ := got
    step as ⟨i, hi⟩
    exact ⟨rfl, ⟨hi, t⟩, m.later (Nat.le_succ _)⟩

def Atoms (v : View) (s : Seen) (value : Bool) (next : Nat) (issues : List Regex.Issue) (r : Found)
    (after : Log) : Prop :=
  r.value = value ∧ Done v s next issues r.next after

theorem stray_spec {ctx : Context} (fits : ctx.input.Fits) (pos : Usize)
    (inside : pos.val < ctx.input.spec.size) {log : Log} {s : Seen} (t : Tracks log s) :
    stray ctx pos log ⦃ r after => Atoms ctx.input s true (pos.val + 1)
      (if ctx.spec.mode.wide = true then [⟨.unexpected, pos.val, pos.val + 1⟩] else []) r after ⦄ := by
  have room := fits.size
  have size := ctx.input.spec_size
  have over : pos.val + 1 ≤ Usize.max := by scalar_tac
  unfold stray atom
  apply WP.spec_bind (wide_spec ctx.mode)
  rintro b hb
  rw [show ctx.spec.mode.wide = b from hb.symm]
  cases b with
  | true =>
    simp only [↓reduceIte, Std.bind_assoc]
    step as ⟨i, hi⟩
    apply WP.spec_bind (note_spec t ctx.input Fault.Unexpected pos i)
    intro log1 t1
    rw [hi] at t1
    step as ⟨j, hj⟩
    exact ⟨rfl, hj, t1⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
    step as ⟨j, hj⟩
    exact ⟨rfl, hj, t⟩

theorem class_spec {ctx : Context} (fits : ctx.input.Fits) (pos : Usize)
    (inside : pos.val < ctx.input.spec.size) {log : Log} {s : Seen} (t : Tracks log s) :
    «class» ctx pos log ⦃ r after => Atoms ctx.input s true
      (if (ctx.spec.mode == .sets) = true then (Regex.classSet ctx.spec pos.val).next
        else (Regex.classRanges ctx.spec pos.val).next)
      (if (ctx.spec.mode == .sets) = true then (Regex.classSet ctx.spec pos.val).issues
        else (Regex.classRanges ctx.spec pos.val).issues) r after ⦄ := by
  unfold «class» atom
  apply WP.spec_bind (sets_spec ctx.mode)
  rintro b hb
  rw [show (ctx.spec.mode == .sets) = b from hb.symm]
  cases b with
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (set.class_set_spec fits pos inside t)
    rintro ⟨i, log1⟩ got
    simp only [Std.uncurry_apply_pair, Std.bind_ok] at got ⊢
    exact (WP.spec_ok _).mpr ⟨rfl, got⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (class_ranges_spec fits pos inside t)
    rintro ⟨i, log1⟩ got
    simp only [Std.uncurry_apply_pair, Std.bind_ok] at got ⊢
    exact (WP.spec_ok _).mpr ⟨rfl, got⟩

theorem keep_spec {v : View} {g : Groups} {p : Regex.Groups} {pos : Nat} (h : Models g p pos)
    {s : Seen} {m : Result (Found × Log)} {value : Bool} {next : Nat} {issues : List Regex.Issue}
    (got : m ⦃ r after => Atoms v s value next issues r after ⦄) :
    (do
      let (f, log1) ← m
      ok (f, g, log1)) ⦃ r g1 after =>
        Moves v s ⟨⟨p, value⟩, next, issues⟩ (pos + 1) r g1 after ⦄ := by
  apply WP.spec_bind got
  rintro ⟨f, log1⟩ k
  simp only [Std.uncurry_apply_pair] at k ⊢
  exact (WP.spec_ok _).mpr ⟨k.1, k.2, h.later (Nat.le_succ _)⟩

theorem term_class (ctx : Regex.Context) (st : Regex.State) {pos : Nat}
    (h : ctx.input.code pos = 91) :
    Regex.term ctx st pos = ⟨⟨st.groups, true⟩,
      if (ctx.mode == .sets) = true then (Regex.classSet ctx pos).next
        else (Regex.classRanges ctx pos).next,
      if (ctx.mode == .sets) = true then (Regex.classSet ctx pos).issues
        else (Regex.classRanges ctx pos).issues⟩ := by
  unfold Regex.term
  rw [h]
  dsimp only
  cases ctx.mode == .sets <;> rfl

theorem term_spec {ctx : Context} (fits : ctx.input.Fits) {g : Groups} {st : Regex.State}
    {f : Found} (inside : f.next.val < ctx.input.spec.size) (h : Models g st.groups f.next.val)
    (same : f.value = st.available) {log : Log} {s : Seen} (t : Tracks log s) :
    term ctx g f log ⦃ r g1 after =>
      Moves ctx.input s (Regex.term ctx.spec st f.next.val) (f.next.val + 1) r g1 after ⦄ := by
  have room := fits.size
  have size := ctx.input.spec_size
  have over : f.next.val + 1 ≤ Usize.max := by scalar_tac
  unfold term
  apply WP.spec_bind (code_spec ctx.input f.next)
  intro c hc
  have hc_ : ctx.spec.input.code f.next.val = c.val := hc.symm
  have anchor : (do
      let i1 ← f.next + 1#usize
      let f1 ← boundary i1
      ok (f1, g, log)) ⦃ r g1 after => Moves ctx.input s ⟨⟨st.groups, false⟩, f.next.val + 1, []⟩
        (f.next.val + 1) r g1 after ⦄ := by
    unfold boundary
    step as ⟨i, hi⟩
    exact ⟨rfl, ⟨hi, t⟩, h.later (Nat.le_succ _)⟩
  have counts := keep_spec h (m := quantifier.quantifier ctx f.next f.value log)
    (value := (Regex.quantifier ctx.spec f.next.val st.available).value)
    (next := (Regex.quantifier ctx.spec f.next.val st.available).next)
    (issues := (Regex.quantifier ctx.spec f.next.val st.available).issues) (by
      rw [← same]
      apply WP.spec_mono (quantifier.quantifier_spec fits f.next f.value inside t)
      rintro ⟨r, after⟩ got
      exact ⟨got.value, got.done⟩)
  have strays := keep_spec h (stray_spec fits f.next inside t)
  split
  · unfold Regex.term
    rw [hc_]
    apply WP.spec_bind (branch_spec h)
    intro g1 m1
    unfold boundary
    step as ⟨i, hi⟩
    exact ⟨rfl, ⟨hi, t⟩, m1.later (Nat.le_succ _)⟩
  · unfold Regex.term
    rw [hc_]
    exact anchor
  · unfold Regex.term
    rw [hc_]
    exact anchor
  · unfold Regex.term
    rw [hc_]
    exact escape_spec fits f.next inside h t
  · unfold Regex.term
    rw [hc_]
    unfold boundary
    apply WP.spec_bind (open_group_spec fits f.next inside h t)
    rintro ⟨i, g1, log1⟩ got
    simp only [Std.uncurry_apply_pair, Std.bind_ok] at got ⊢
    exact (WP.spec_ok _).mpr ⟨rfl, got.done, got.models⟩
  · unfold Regex.term
    rw [hc_]
    exact close_spec fits f.next inside h t
  · unfold Regex.term
    rw [hc_]
    exact counts
  · unfold Regex.term
    rw [hc_]
    exact counts
  · unfold Regex.term
    rw [hc_]
    exact counts
  · unfold Regex.term
    rw [hc_]
    exact counts
  · rw [term_class ctx.spec st hc_]
    exact keep_spec h (class_spec fits f.next inside t)
  · unfold Regex.term
    rw [hc_]
    exact strays
  · unfold Regex.term
    rw [hc_]
    exact strays
  next a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
    have plain_ : Regex.term ctx.spec st f.next.val =
        Regex.advance st.groups (ctx.spec.sourcePoint f.next.val) := by
      unfold Regex.term
      rw [hc_]
      dsimp only
      split
      next e => exact (a1 (UScalar.eq_of_val_eq e)).elim
      next e => exact (a3 (UScalar.eq_of_val_eq e)).elim
      next e => exact (a2 (UScalar.eq_of_val_eq e)).elim
      next e => exact (a4 (UScalar.eq_of_val_eq e)).elim
      next e => exact (a5 (UScalar.eq_of_val_eq e)).elim
      next e => exact (a6 (UScalar.eq_of_val_eq e)).elim
      next e => exact (a10 (UScalar.eq_of_val_eq e)).elim
      next e => exact (a7 (UScalar.eq_of_val_eq e)).elim
      next e => exact (a8 (UScalar.eq_of_val_eq e)).elim
      next e => exact (a9 (UScalar.eq_of_val_eq e)).elim
      next e => exact (a11 (UScalar.eq_of_val_eq e)).elim
      next e => exact (a12 (UScalar.eq_of_val_eq e)).elim
      next e => exact (a13 (UScalar.eq_of_val_eq e)).elim
      rfl
    rw [plain_]
    unfold atom
    apply WP.spec_bind (source_point_spec fits f.next (Nat.le_of_lt inside))
    rintro q ⟨h1, h2⟩
    rw [Std.bind_ok]
    refine (WP.spec_ok _).mpr ⟨rfl, ⟨h2, ?_⟩, h.later (Nat.le_succ _)⟩
    rw [show (Regex.advance st.groups (ctx.spec.sourcePoint f.next.val)).issues = [] from
      set_character.source_issues ..]
    exact t

theorem clamp_spec (pos next limit : Usize) (inside : pos.val < limit.val) :
    clamp pos next limit ⦃ r => r.val = min limit.val (max (pos.val + 1) next.val) ⦄ := by
  unfold clamp
  by_cases back : next <= pos
  · rw [ite_eq_left back]
    step as ⟨r, hr⟩
    scalar_tac
  · rw [ite_eq_right back]
    by_cases far : next > limit
    · rw [ite_eq_left far, WP.spec_ok]
      scalar_tac
    · rw [ite_eq_right far, WP.spec_ok]
      scalar_tac

def walk (ctx : Regex.Context) (st : Regex.State) (pos : Nat) : Regex.Read Regex.Groups :=
  if _h : pos < ctx.input.size then
    let r := Regex.step ctx st pos
    let rest := walk ctx r.value r.next
    {rest with issues := r.issues ++ rest.issues}
  else ⟨st.groups, pos, []⟩
termination_by ctx.input.size - pos
decreasing_by exact Nat.sub_lt_sub_left _h (Regex.step_progress ctx st _h).1

theorem walk_split (ctx : Regex.Context) (st : Regex.State) {pos : Nat} (low : pos ≤ ctx.input.size) :
    (Regex.disjunction ctx st pos).value = (walk ctx st pos).value ∧
      (Regex.disjunction ctx st pos).issues = (walk ctx st pos).issues ++
        List.replicate (walk ctx st pos).value.stack.length (.missing ctx.input.size) := by
  induction n : ctx.input.size - pos using Nat.strong_induction_on generalizing st pos with
  | _ n ih =>
    rw [Regex.disjunction.eq_def, walk.eq_def]
    split
    next inside =>
      have more := Regex.step_progress ctx st inside
      obtain ⟨h1, h2⟩ := ih _ (n ▸ Nat.sub_lt_sub_left inside more.1) (Regex.step ctx st pos).value
        more.2 rfl
      dsimp only
      rw [h1, h2, List.append_assoc]
      exact ⟨rfl, rfl⟩
    next out => exact ⟨rfl, by rw [Nat.le_antisymm low (Nat.le_of_not_lt out)]; rfl⟩

theorem disjunction_loop_spec {ctx : Context} (fits : ctx.input.Fits) (limit : Usize)
    (hl : limit.val = ctx.input.spec.size) (fuel : Nat) :
    ∀ (g : Groups) (log : Log) (b : Bool) (pos : Usize) (st : Regex.State) (s : Seen),
      ctx.input.spec.size - pos.val ≤ fuel → pos.val ≤ ctx.input.spec.size →
      Models g st.groups pos.val → b = st.available → Tracks log s →
      disjunction_loop ctx.input ctx.mode ctx.named g log limit b pos ⦃ r after =>
        Models r (walk ctx.spec st pos.val).value ctx.input.spec.size ∧
          Tracks after (s.note ctx.input.spec (walk ctx.spec st pos.val).issues) ⦄ := by
  have done : ∀ (g : Groups) (log : Log) (b : Bool) (pos : Usize) (st : Regex.State) (s : Seen),
      ¬ pos.val < ctx.input.spec.size → pos.val ≤ ctx.input.spec.size →
      Models g st.groups pos.val → Tracks log s →
      disjunction_loop ctx.input ctx.mode ctx.named g log limit b pos ⦃ r after =>
        Models r (walk ctx.spec st pos.val).value ctx.input.spec.size ∧
          Tracks after (s.note ctx.input.spec (walk ctx.spec st pos.val).issues) ⦄ := by
    intro g log b pos st s far low h t
    rw [disjunction_loop.eq_def, ite_eq_right (by scalar_tac), walk.eq_def,
      dite_eq_right (show ¬ pos.val < ctx.spec.input.size from far)]
    exact (WP.spec_ok _).mpr ⟨h.later low, t⟩
  induction fuel with
  | zero => exact fun g log b pos st s few low h _ t => done g log b pos st s (by scalar_tac) low h t
  | succ fuel ih =>
    intro g log b pos st s few low h hb t
    by_cases inside : pos.val < ctx.input.spec.size
    case neg => exact done g log b pos st s inside low h t
    rw [disjunction_loop.eq_def, ite_eq_left (by scalar_tac), walk.eq_def,
      dite_eq_left (show pos.val < ctx.spec.input.size from inside)]
    apply WP.spec_bind (term_spec fits (f := ⟨b, pos⟩) inside h hb t)
    rintro ⟨f, g1, log1⟩ got
    simp only [Std.uncurry_apply_pair] at got ⊢
    apply WP.spec_bind (clamp_spec pos f.next limit (by rw [hl]; exact inside))
    intro i hi
    rw [hl, got.done.next] at hi
    change i.val = (Regex.step ctx.spec st pos.val).next at hi
    have more := Regex.step_progress ctx.spec st inside
    rw [← hi] at more
    rw [← hi]
    have next_ := ih g1 log1 f.value i (Regex.step ctx.spec st pos.val).value _ (by
      have := more.1
      scalar_tac) more.2 (got.models.later more.1) got.available got.done.log
    apply WP.spec_mono next_
    rintro ⟨r, after⟩ ⟨m, k⟩
    exact ⟨m, by rw [Seen.note_append]; exact k⟩

theorem unclosed_loop_spec (ctx : Context) (fuel : Nat) : ∀ (left : Usize) (log : Log) (s : Seen),
    left.val = fuel → Tracks log s → unclosed_loop ctx log left ⦃ after =>
      Tracks after (s.note ctx.input.spec
        (List.replicate left.val (.missing ctx.input.spec.size))) ⦄ := by
  induction fuel with
  | zero =>
    intro left log s hn t
    rw [unclosed_loop.eq_def, ite_eq_right (by scalar_tac), hn]
    exact (WP.spec_ok _).mpr t
  | succ fuel ih =>
    intro left log s hn t
    rw [unclosed_loop.eq_def, ite_eq_left (by scalar_tac)]
    step as ⟨n, h1⟩
    step with missing_spec t as ⟨log1, t1⟩
    step as ⟨rest, h2⟩
    rw [hn, List.replicate_succ, Seen.note_cons, ← h1]
    have less : rest.val = fuel := by scalar_tac
    rw [← less, h1]
    rw [h1] at t1
    exact ih rest log1 _ less t1

theorem pattern_spec {ctx : Context} (fits : ctx.input.Fits)
    (named : ctx.named = Regex.hasNamedCapture ctx.input.spec) {log : Log} {s : Seen}
    (t : Tracks log s) :
    pattern ctx log ⦃ after => Tracks after (s.note ctx.input.spec
      (Regex.pattern ctx.input.spec ctx.mode.spec)) ⦄ := by
  unfold pattern
  apply WP.spec_bind no_groups_spec
  intro g m
  unfold disjunction
  simp only [Std.bind_assoc]
  step as ⟨limit, hl⟩
  apply WP.spec_bind (disjunction_loop_spec fits limit hl _ g log false 0#usize {} s (Nat.le_refl _)
    (Nat.zero_le _) m rfl t)
  rintro ⟨g1, log1⟩ ⟨m1, t1⟩
  simp only [Std.uncurry_apply_pair] at m1 t1 ⊢
  apply WP.spec_bind (open_count_spec m1)
  intro n hn
  unfold unclosed
  apply WP.spec_bind (unclosed_loop_spec ctx _ n log1 _ rfl t1)
  intro log2 t2
  have last := resolve_spec ctx.input m1 t2
  rw [← Seen.note_append, ← Seen.note_append, hn] at last
  have same : ctx.spec = ⟨ctx.input.spec, ctx.mode.spec, Regex.hasNamedCapture ctx.input.spec⟩ := by
    rw [← named]
    rfl
  have parts := walk_split ctx.spec {} (pos := 0) (Nat.zero_le _)
  unfold Regex.pattern
  dsimp only
  rw [← same, parts.1, parts.2, List.append_assoc]
  exact last

end seedbed_typescript.check.regex.pattern
