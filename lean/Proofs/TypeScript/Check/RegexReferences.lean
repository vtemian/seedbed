import Proofs.TypeScript.Check.RegexGroups
import Proofs.TypeScript.Check.RegexFlags
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.regex.groups

open Spec.TypeScript
open view log context hex «name» ranges flags

structure Opens (v : View) (s : Seen) (p : Regex.Read Regex.Groups) (pos : Nat) (next : Usize) (g : Groups)
    (after : Log) : Prop where
  done : Done v s p.next p.issues next after
  models : Models g p.value pos

theorem named_group_spec {v : View} (fits : v.Fits) {g : Groups} {p : Regex.Groups}
    (start : Usize) (low : start.val ≤ v.spec.size) {pos : Nat} (h : Models g p pos)
    (before : pos ≤ start.val) (more : g.names.val.length + 1 ≤ pos)
    (wider : g.visible.val.length + 1 ≤ pos) (deeper : g.frames.val.length + 1 ≤ pos) {log : Log}
    {s : Seen} (t : Tracks log s) :
    named_group v g start log ⦃ next r after =>
      Opens v s (Regex.namedGroup v.spec p start.val) pos next r after ⦄ := by
  have room := fits.size
  have size := v.spec_size
  unfold named_group Regex.namedGroup
  step with group_name_spec fits start low t as ⟨r, log1, h1, h2, h3, h4⟩
  apply WP.spec_bind (is_visible_spec h (alloc.vec.Vec.deref r.letters))
  rintro b rfl
  rw [spelled_, show spell r.letters = (Regex.groupName v.spec start.val).value from h1]
  generalize (p.scope.contains (Regex.groupName v.spec start.val).value ||
    p.stack.any (·.scope.contains (Regex.groupName v.spec start.val).value)) = seen
  have named : (if seen = true then do
        let log3 ← note log1 v Fault.DuplicateName start r.next
        ok (g, log3)
      else do
        let b1 ← alloc.vec.Vec.is_empty r.letters
        let g2 ← if b1 = true then ok g else declare g r.letters
        ok (g2, log1)) ⦃ q => q.1.frames = g.frames ∧ Models q.1
          (if (seen || (Regex.groupName v.spec start.val).value.isEmpty) = true then p
            else {p with
              names := (Regex.groupName v.spec start.val).value :: p.names
              scope := (Regex.groupName v.spec start.val).value :: p.scope}) pos ∧
          Tracks q.2 (s.note v.spec ((Regex.groupName v.spec start.val).issues ++
            if seen = true then
              [⟨.duplicateName, start.val, (Regex.groupName v.spec start.val).next⟩] else [])) ⦄ := by
    cases seen with
    | true =>
      simp only [↓reduceIte, Bool.true_or]
      apply WP.spec_bind (note_spec h4.log v Fault.DuplicateName start r.next)
      intro log3 t3
      rw [h4.next, ← Seen.note_append] at t3
      exact (WP.spec_ok _).mpr ⟨rfl, h, t3⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, List.append_nil]
      have empty_ : alloc.vec.Vec.is_empty r.letters ⦃ q =>
          q = (Regex.groupName v.spec start.val).value.isEmpty ⦄ := by
        rw [← h1]
        unfold alloc.vec.Vec.is_empty
        rw [WP.spec_ok, letters, Bool.eq_iff_iff]
        simp [List.isEmpty_iff]
      apply WP.spec_bind empty_
      rintro b rfl
      cases (Regex.groupName v.spec start.val).value.isEmpty with
      | true =>
        simp only [↓reduceIte, Std.bind_ok]
        exact (WP.spec_ok _).mpr ⟨rfl, h, h4.log⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_bind (declare_spec h (by scalar_tac) more wider r.letters)
        rintro g2 ⟨m0, m2⟩
        rw [show spell r.letters = (Regex.groupName v.spec start.val).value from h1] at m2
        exact (WP.spec_ok _).mpr ⟨m0, m2, h4.log⟩
  apply WP.spec_bind named
  rintro ⟨g1, log2⟩ ⟨m0, m1, t2⟩
  dsimp only at m0 m1 t2
  simp only [Std.uncurry_apply_pair]
  apply WP.spec_bind (expect_spec fits 62#u32 (by decide) r.next t2)
  rintro ⟨next, log3⟩ ⟨e1, e2⟩
  simp only [Std.uncurry_apply_pair]
  apply WP.spec_bind (enter_spec m1 (Nat.le_refl _) (by rw [m0]; exact deeper) (by scalar_tac) true)
  intro g2 m2
  rw [h4.next, ← Seen.note_append] at e2
  rw [h4.next] at e1
  exact (WP.spec_ok _).mpr ⟨⟨e1, e2⟩, m2⟩

theorem lookaround_known (c : U32) : (match c with
    | 33#uscalar => ok true
    | 61#uscalar => ok true
    | _ => ok false : Result Bool) ⦃ r => r = (c.val == 61 || c.val == 33) ⦄ := by
  split
  · exact (WP.spec_ok _).mpr (by decide)
  · exact (WP.spec_ok _).mpr (by decide)
  next a1 a2 =>
    have b1 : (c.val == 33) = false :=
      beq_eq_false_iff_ne.mpr fun e => a1 (UScalar.eq_of_val_eq e)
    have b2 : (c.val == 61) = false :=
      beq_eq_false_iff_ne.mpr fun e => a2 (UScalar.eq_of_val_eq e)
    rw [WP.spec_ok, b1, b2]
    rfl

def openAt (ctx : Regex.Context) (g : Regex.Groups) (pos : Nat) : Regex.Read Regex.Groups :=
  let v := ctx.input
  let capture := {g with count := g.count + 1}
  if v.code (pos + 1) ≠ 63 then ⟨capture.enter true, pos + 1, []⟩
  else if v.code (pos + 2) = 33 ∨ v.code (pos + 2) = 61 then
    ⟨g.enter (!ctx.mode.wide), pos + 3, []⟩
  else if v.code (pos + 2) = 60 then
    if (v.code (pos + 3) == 61 || v.code (pos + 3) == 33) = true then ⟨g.enter false, pos + 4, []⟩
    else Regex.namedGroup v capture (pos + 3)
  else ⟨g.enter true, (Regex.modifiers v (pos + 2)).next, (Regex.modifiers v (pos + 2)).issues⟩

theorem open_generates (ctx : Regex.Context) (g : Regex.Groups) (pos : Nat) :
    Regex.openGroup ctx g pos = openAt ctx g pos := by
  unfold Regex.openGroup openAt
  dsimp only
  by_cases plain_ : ctx.input.code (pos + 1) = 63
  case neg => simp [plain_]
  rw [ite_eq_right (by simp [plain_]), ite_eq_right (by simp [plain_])]
  split
  next h => simp [h]
  next h => simp [h]
  next h =>
    simp only [h, Nat.reduceEqDiff, or_self, ↓reduceIte]
    split
    next k => simp [k]
    next k => simp [k]
    next a b =>
      have a_ : ¬ ctx.input.code (pos + 3) = 61 := a
      have b_ : ¬ ctx.input.code (pos + 3) = 33 := b
      simp only [beq_eq_false_iff_ne.mpr a_, beq_eq_false_iff_ne.mpr b_, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte]
  next a b c =>
    have a_ : ¬ ctx.input.code (pos + 2) = 61 := a
    have b_ : ¬ ctx.input.code (pos + 2) = 33 := b
    have c_ : ¬ ctx.input.code (pos + 2) = 60 := c
    simp only [a_, b_, c_, or_self, ↓reduceIte]

theorem counted_spec {g : Groups} {p : Regex.Groups} {pos : Nat} (h : Models g p pos)
    (low : pos + 1 < Usize.max) :
    g.count + 1#usize ⦃ i => Models { g with count := i } {p with count := p.count + 1} (pos + 1) ⦄ := by
  have counted := h.counted
  step as ⟨i, hi⟩
  exact { h.later (Nat.le_succ pos) with
    count := by dsimp only; rw [hi, h.count]
    counted := by dsimp only; scalar_tac }

theorem open_group_spec {ctx : Context} (fits : ctx.input.Fits) {g : Groups} {p : Regex.Groups}
    (pos : Usize) (inside : pos.val < ctx.input.spec.size) (h : Models g p pos.val) {log : Log}
    {s : Seen} (t : Tracks log s) :
    open_group ctx g pos log ⦃ next r after =>
      Opens ctx.input s (Regex.openGroup ctx.spec p pos.val) (pos.val + 1) next r after ⦄ := by
  have room := fits.size
  have size := ctx.input.spec_size
  rw [open_generates]
  unfold open_group openAt
  rw [show ctx.spec.input = ctx.input.spec from rfl]
  dsimp only
  apply WP.spec_bind (ahead_spec ctx.input pos 1#usize)
  intro a ha
  rw [show ctx.input.spec.code (pos.val + 1) = a.val from ha.symm]
  by_cases plain_ : a = 63#u32
  case neg =>
    rw [ite_eq_left (bne_iff_ne.mpr plain_),
      ite_eq_left (show a.val ≠ 63 from fun e => plain_ (UScalar.eq_of_val_eq e))]
    apply WP.spec_bind (counted_spec h (by scalar_tac))
    intro i m1
    apply WP.spec_bind (enter_spec m1 (Nat.le_refl _) (Nat.succ_le_succ h.framed) (by scalar_tac) true)
    intro g1 m2
    step as ⟨next, hn⟩
    exact ⟨⟨hn, t⟩, m2⟩
  subst plain_
  have second := code_at ha (by decide)
  rw [ite_eq_right (by simp), ite_eq_right (show ¬ (63#u32).val ≠ 63 by decide)]
  apply WP.spec_bind (ahead_spec ctx.input pos 2#usize)
  intro b hb
  rw [show ctx.input.spec.code (pos.val + 2) = b.val from hb.symm]
  have grown := h.framed
  have look : (do
      let b ← wide ctx.mode
      let g1 ← enter g (decide (¬ b = true))
      let next ← pos + 3#usize
      ok (next, g1, log)) ⦃ next r after => Opens ctx.input s
        ⟨p.enter (!ctx.spec.mode.wide), pos.val + 3, []⟩ (pos.val + 1) next r after ⦄ := by
    apply WP.spec_bind (wide_spec ctx.mode)
    rintro w hw
    rw [show ctx.spec.mode.wide = w from hw.symm]
    rw [show decide (¬ w = true) = !w by cases w <;> rfl]
    apply WP.spec_bind (enter_spec h (Nat.le_succ _) (by scalar_tac) (by scalar_tac) (!w))
    intro g1 m1
    have over : pos.val + 3 ≤ Usize.max := by scalar_tac
    step as ⟨next, hn⟩
    exact ⟨⟨hn, t⟩, m1⟩
  by_cases bang : b = 33#u32
  · subst bang
    rw [ite_eq_left (show (33#u32).val = 33 ∨ (33#u32).val = 61 from Or.inl rfl)]
    exact look
  by_cases equal : b = 61#u32
  · subst equal
    rw [ite_eq_left (show (61#u32).val = 33 ∨ (61#u32).val = 61 from Or.inr rfl)]
    exact look
  rw [ite_eq_right (show ¬ (b.val = 33 ∨ b.val = 61) from fun e => e.elim
    (fun e => bang (UScalar.eq_of_val_eq e)) (fun e => equal (UScalar.eq_of_val_eq e)))]
  by_cases angle : b = 60#u32
  · subst angle
    have third := code_at hb (by decide)
    rw [ite_eq_left (show (60#u32).val = 60 from rfl)]
    change angled ctx g pos log ⦃ _ ⦄
    unfold angled
    apply WP.spec_bind (ahead_spec ctx.input pos 3#usize)
    intro c hc
    rw [show ctx.input.spec.code (pos.val + 3) = c.val from hc.symm]
    apply WP.spec_bind (lookaround_known c)
    rintro known hk
    rw [← hk]
    cases known with
    | true =>
      have fourth : pos.val + 3 < ctx.input.units.val.length := by
        apply code_at hc
        have yes := hk.symm
        simp only [Bool.or_eq_true, beq_iff_eq] at yes
        rcases yes with e | e <;> rw [e] <;> decide
      simp only [↓reduceIte]
      apply WP.spec_bind (enter_spec h (Nat.le_succ _) (by scalar_tac) (by scalar_tac) false)
      intro g1 m1
      step as ⟨next, hn⟩
      exact ⟨⟨hn, t⟩, m1⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (counted_spec h (by scalar_tac))
      intro i m1
      step as ⟨start, hs⟩
      rw [← hs]
      exact named_group_spec fits start (by scalar_tac) m1 (by scalar_tac)
        (Nat.succ_le_succ h.spelled) (Nat.succ_le_succ h.listed) (Nat.succ_le_succ h.framed) t
  · rw [ite_eq_right (show ¬ b.val = 60 from fun e => angle (UScalar.eq_of_val_eq e))]
    have rest : (do
        let i2 ← pos + 2#usize
        let (next, log1) ← modifiers ctx.input i2 log
        let g1 ← enter g true
        ok (next, g1, log1)) ⦃ next r after => Opens ctx.input s
          ⟨p.enter true, (Regex.modifiers ctx.input.spec (pos.val + 2)).next,
            (Regex.modifiers ctx.input.spec (pos.val + 2)).issues⟩ (pos.val + 1) next r after ⦄ := by
      step as ⟨i, hi⟩
      rw [← hi]
      apply WP.spec_bind (modifiers_spec fits i (by scalar_tac) t)
      rintro ⟨next, log1⟩ got
      simp only [Std.uncurry_apply_pair] at got ⊢
      apply WP.spec_bind (enter_spec h (Nat.le_succ _) (by scalar_tac) (by scalar_tac) true)
      intro g1 m1
      exact (WP.spec_ok _).mpr ⟨got, m1⟩
    split
    next e => exact absurd rfl bang
    next e => exact absurd rfl equal
    next e => exact absurd rfl angle
    exact rest

theorem named_reference_spec {ctx : Context} (fits : ctx.input.Fits) {g : Groups}
    {p : Regex.Groups} (pos : Usize) (inside : pos.val < ctx.input.spec.size)
    (h : Models g p pos.val) {log : Log} {s : Seen} (t : Tracks log s) :
    named_reference ctx g pos log ⦃ next r after =>
      Opens ctx.input s (Regex.namedReference ctx.spec p pos.val) (pos.val + 1) next r after ⦄ := by
  have room := fits.size
  have size := ctx.input.spec_size
  have quoted := h.quoted
  unfold named_reference Regex.namedReference
  rw [show ctx.spec.input = ctx.input.spec from rfl]
  dsimp only
  apply WP.spec_bind (ahead_spec ctx.input pos 2#usize)
  intro a ha
  rw [show ctx.input.spec.code (pos.val + 2) = a.val from ha.symm,
    show (a.val != 60) = (a != 60#u32) from bne_of a 60#u32]
  cases plain_ : a != 60#u32 with
  | true =>
    simp only [↓reduceIte]
    have noted : (do
        let b ← wide ctx.mode
        if b = true then do
          let i1 ← pos + 2#usize
          note log ctx.input Fault.ReferenceSyntax pos i1
        else if ctx.named = true then do
          let i1 ← pos + 2#usize
          note log ctx.input Fault.ReferenceSyntax pos i1
        else ok log) ⦃ after => Tracks after (s.note ctx.input.spec
          (if (ctx.spec.mode.wide || ctx.spec.named) = true then
            [⟨.referenceSyntax, pos.val, pos.val + 2⟩] else [])) ⦄ := by
      have said : (do
          let i1 ← pos + 2#usize
          note log ctx.input Fault.ReferenceSyntax pos i1) ⦃ after => Tracks after
            (s.note ctx.input.spec [⟨.referenceSyntax, pos.val, pos.val + 2⟩]) ⦄ := by
        step as ⟨i, hi⟩
        rw [← hi]
        exact note_spec t _ _ _ _
      apply WP.spec_bind (wide_spec ctx.mode)
      rintro w hw
      rw [show ctx.spec.mode.wide = w from hw.symm, show ctx.spec.named = ctx.named from rfl]
      cases w with
      | true => simpa using said
      | false =>
        cases ctx.named with
        | true => simpa using said
        | false => simpa using t
    have flat := noted
    rw [← Std.bind_assoc] at *
    apply WP.spec_bind noted
    intro log1 t1
    step as ⟨next, hn⟩
    exact ⟨⟨hn, t1⟩, h.later (Nat.le_succ _)⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have angle : a = 60#u32 := by simpa using plain_
    subst angle
    have third := code_at ha (by decide)
    step as ⟨start, hs⟩
    rw [← hs]
    apply WP.spec_bind (group_name_spec fits start (by scalar_tac) t)
    rintro ⟨r, log1⟩ ⟨h1, h2, h3, h4⟩
    simp only [Std.uncurry_apply_pair]
    apply WP.spec_bind (expect_spec fits 62#u32 (by decide) r.next h4.log)
    rintro ⟨next, log2⟩ ⟨e1, e2⟩
    simp only [Std.uncurry_apply_pair]
    rw [h4.next, ← Seen.note_append] at e2
    rw [h4.next] at e1
    have empty_ : alloc.vec.Vec.is_empty r.letters ⦃ q =>
        q = (Regex.groupName ctx.input.spec start.val).value.isEmpty ⦄ := by
      rw [← h1]
      unfold alloc.vec.Vec.is_empty
      rw [WP.spec_ok, letters, Bool.eq_iff_iff]
      simp [List.isEmpty_iff]
    apply WP.spec_bind empty_
    rintro b rfl
    cases (Regex.groupName ctx.input.spec start.val).value.isEmpty with
    | true => exact (WP.spec_ok _).mpr ⟨⟨e1, e2⟩, h.later (Nat.le_succ _)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      step as ⟨ns, hns⟩
      refine ⟨⟨e1, e2⟩, { h.later (Nat.le_succ pos.val) with
        named := ?_
        quoted := ?_ }⟩
      · dsimp only
        rw [hns, List.map_append, h.named, List.reverse_cons]
        refine congrArg (p.named.reverse ++ ·) (congrArg (fun x => [x]) ?_)
        unfold NameReference.spec
        rw [show spell r.letters = _ from h1, h4.next]
      · dsimp only
        rw [hns, List.length_append, List.length_singleton]
        scalar_tac

theorem digit_value_spec (c : U32) (digit_ : Initial.digit c.val = true) :
    digit_value c ⦃ r => r.val = c.val - 48 ⦄ := by
  unfold digit_value
  split
  · exact (WP.spec_ok _).mpr (by decide)
  · exact (WP.spec_ok _).mpr (by decide)
  · exact (WP.spec_ok _).mpr (by decide)
  · exact (WP.spec_ok _).mpr (by decide)
  · exact (WP.spec_ok _).mpr (by decide)
  · exact (WP.spec_ok _).mpr (by decide)
  · exact (WP.spec_ok _).mpr (by decide)
  · exact (WP.spec_ok _).mpr (by decide)
  · exact (WP.spec_ok _).mpr (by decide)
  next a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    have b1 : c.val ≠ 49 := fun e => a1 (UScalar.eq_of_val_eq e)
    have b2 : c.val ≠ 50 := fun e => a2 (UScalar.eq_of_val_eq e)
    have b3 : c.val ≠ 51 := fun e => a3 (UScalar.eq_of_val_eq e)
    have b4 : c.val ≠ 52 := fun e => a4 (UScalar.eq_of_val_eq e)
    have b5 : c.val ≠ 53 := fun e => a5 (UScalar.eq_of_val_eq e)
    have b6 : c.val ≠ 54 := fun e => a6 (UScalar.eq_of_val_eq e)
    have b7 : c.val ≠ 55 := fun e => a7 (UScalar.eq_of_val_eq e)
    have b8 : c.val ≠ 56 := fun e => a8 (UScalar.eq_of_val_eq e)
    have b9 : c.val ≠ 57 := fun e => a9 (UScalar.eq_of_val_eq e)
    clear a1 a2 a3 a4 a5 a6 a7 a8 a9
    have bounds : 48 ≤ c.val ∧ c.val ≤ 57 := by
      simpa [Initial.digit] using digit_
    rw [WP.spec_ok]
    scalar_tac

theorem append_spec (value digit limit : Usize) (small : digit.val ≤ 9)
    (low : limit.val < Usize.max) :
    append value digit limit ⦃ r => r.val = min (limit.val + 1) (value.val * 10 + digit.val) ⦄ := by
  unfold append
  step as ⟨tenth, h1⟩
  by_cases big : value > tenth
  · rw [ite_eq_left big]
    step as ⟨r, hr⟩
    scalar_tac
  · rw [ite_eq_right big]
    step as ⟨tens, h2⟩
    step as ⟨left, h3⟩
    by_cases over : digit > left
    · rw [ite_eq_left over]
      step as ⟨r, hr⟩
      scalar_tac
    · rw [ite_eq_right over]
      step as ⟨r, hr⟩
      scalar_tac

theorem index_value_loop_spec {v : View} (fits : v.Fits) (stop : Usize)
    (low : stop.val ≤ v.spec.size) (fuel : Nat) :
    ∀ value pos : Usize, stop.val - pos.val ≤ fuel →
      (∀ i, pos.val ≤ i → i < stop.val → Initial.digit (v.spec.code i) = true) →
      index_value_loop v stop value pos ⦃ r => r.val = (v.spec.slice pos.val stop.val).foldl
        (fun n c => min (v.spec.size + 1) (n * 10 + (c - 48))) value.val ⦄ := by
  have room := fits.size
  have size := v.spec_size
  have done : ∀ value pos : Usize, ¬ pos.val < stop.val →
      index_value_loop v stop value pos ⦃ r => r.val = (v.spec.slice pos.val stop.val).foldl
        (fun n c => min (v.spec.size + 1) (n * 10 + (c - 48))) value.val ⦄ := by
    intro value pos far
    rw [index_value_loop.eq_def, ite_eq_right (by scalar_tac),
      slice_done _ (Nat.le_of_not_lt far)]
    exact (WP.spec_ok _).mpr rfl
  induction fuel with
  | zero => exact fun value pos few _ => done value pos (by scalar_tac)
  | succ fuel ih =>
    intro value pos few digits
    by_cases inside : pos.val < stop.val
    case neg => exact done value pos inside
    rw [index_value_loop.eq_def, ite_eq_left (by scalar_tac)]
    have digit_ := digits pos.val (Nat.le_refl _) inside
    step as ⟨c, hc⟩
    rw [← hc] at digit_
    apply WP.spec_bind (digit_value_spec c digit_)
    intro d hd
    step as ⟨n, hn⟩
    have small : d.val ≤ 9 := by
      have bounds : 48 ≤ c.val ∧ c.val ≤ 57 := by
        simpa [Initial.digit] using digit_
      scalar_tac
    apply WP.spec_bind (append_spec value d n small (by scalar_tac))
    intro next_ hnext
    step as ⟨i, hi⟩
    rw [slice_step v.spec inside low, List.foldl_cons, ← hc, ← hd, ← hn, ← hnext, ← hi, hn]
    exact ih next_ i (by scalar_tac) (fun k a b => digits k (by scalar_tac) b)

theorem decimal_reference_spec {v : View} (fits : v.Fits) {g : Groups} {p : Regex.Groups}
    (pos : Usize) (inside : pos.val < v.spec.size) (h : Models g p pos.val) {log : Log} {s : Seen}
    (t : Tracks log s) :
    decimal_reference v g pos ⦃ next r =>
      Opens v s (Regex.decimalReference v.spec p pos.val) (pos.val + 1) next r log ⦄ := by
  have room := fits.size
  have size := v.spec_size
  have indexed := h.indexed
  unfold decimal_reference Regex.decimalReference
  dsimp only
  step as ⟨start, hs⟩
  rw [← hs]
  apply WP.spec_bind (quantifier.digits_end_spec fits start)
  intro stop hstop
  have bounds_ := v.spec.skip_bounds Initial.digit (pos := start.val) (by scalar_tac)
  rw [← hstop] at bounds_ ⊢
  unfold index_value
  apply WP.spec_bind (index_value_loop_spec fits stop bounds_.2 _ 0#usize start (Nat.le_refl _) (by
    rw [hstop]
    exact quantifier.skip_all v.spec _ _))
  intro i hi
  step as ⟨ds, hds⟩
  refine ⟨⟨rfl, t⟩, { h.later (show pos.val ≤ start.val by rw [hs]; exact Nat.le_succ _) with
    decimal := ?_
    indexed := ?_ }⟩
  · dsimp only
    rw [hds, List.map_append, h.decimal, List.reverse_cons]
    refine congrArg (p.decimal.reverse ++ ·) (congrArg (fun x => [x]) ?_)
    unfold IndexReference.spec
    dsimp only
    rw [hi]
    rfl
  · dsimp only
    rw [hds, List.length_append, List.length_singleton]
    scalar_tac

def unknown (names : List Regex.Name) (r : Regex.Reference Regex.Name) : Option Regex.Issue :=
  if names.contains r.key then none else some ⟨.unknownName, r.start, r.stop⟩

def missing (count : Nat) (r : Regex.Reference Nat) : Option Regex.Issue :=
  if r.key ≤ count then none
  else some ⟨if count == 0 then .noCapture else .unknownIndex, r.start, r.stop⟩

theorem note_option (s : Seen) (v : Regex.View) (x : Option Regex.Issue) (xs : List Regex.Issue) :
    (s.note v x.toList).note v xs = s.note v (x.toList ++ xs) :=
  (Seen.note_append ..).symm

theorem filter_step {α : Type} (f : α → Option Regex.Issue) (x : α) (xs : List α) :
    (x :: xs).filterMap f = (f x).toList ++ xs.filterMap f := by
  rw [List.filterMap_cons]
  cases f x <;> rfl

theorem resolve_names_loop_spec (v : View) {g : Groups} {p : Regex.Groups} {pos : Nat}
    (h : Models g p pos) (fuel : Nat) : ∀ (i : Usize) (log : Log) (s : Seen),
      g.named.val.length - i.val ≤ fuel → Tracks log s →
      resolve_names_loop v g log i ⦃ after => Tracks after (s.note v.spec
        (((g.named.val.drop i.val).map NameReference.spec).filterMap (unknown p.names))) ⦄ := by
  have room := g.named.property
  have done : ∀ (i : Usize) (log : Log) (s : Seen), ¬ i.val < g.named.val.length → Tracks log s →
      resolve_names_loop v g log i ⦃ after => Tracks after (s.note v.spec
        (((g.named.val.drop i.val).map NameReference.spec).filterMap (unknown p.names))) ⦄ := by
    intro i log s far t
    rw [resolve_names_loop.eq_def]
    dsimp only
    rw [ite_eq_right (by scalar_tac), List.drop_of_length_le (Nat.le_of_not_lt far)]
    exact (WP.spec_ok _).mpr t
  induction fuel with
  | zero => exact fun i log s few t => done i log s (by scalar_tac) t
  | succ fuel ih =>
    intro i log s few t
    by_cases inside : i.val < g.named.val.length
    case neg => exact done i log s inside t
    rw [resolve_names_loop.eq_def]
    dsimp only
    rw [ite_eq_left (by scalar_tac)]
    step as ⟨r, hr⟩
    have one : resolve_name v (alloc.vec.Vec.deref g.names) r log ⦃ after =>
        Tracks after (s.note v.spec (unknown p.names r.spec).toList) ⦄ := by
      unfold resolve_name is_declared
      dsimp only
      apply WP.spec_bind (is_declared_loop_spec _ _ _ 0#usize (Nat.le_refl _))
      rintro b hb
      have names_ : (alloc.vec.Vec.deref g.names).val = g.names.val := by
        simp [alloc.vec.Vec.deref]
      rw [show (0#usize).val = 0 from rfl, List.drop_zero, names_, h.names, spelled_] at hb
      have same : p.names.contains r.spec.key = b := by
        rw [hb, Bool.eq_iff_iff]
        simp only [List.contains_iff_mem, List.mem_reverse]
        rfl
      unfold unknown
      rw [same]
      cases b with
      | true => exact (WP.spec_ok _).mpr t
      | false => exact note_spec t _ _ _ _
    apply WP.spec_bind one
    intro log1 t1
    step as ⟨n, hn⟩
    rw [List.drop_eq_getElem_cons inside, ← hr, List.map_cons, filter_step, Seen.note_append, ← hn]
    exact ih n log1 _ (by scalar_tac) t1

theorem resolve_index_spec (v : View) (count : Usize) (r : IndexReference) {log : Log} {s : Seen}
    (t : Tracks log s) :
    resolve_index v count r log ⦃ after =>
      Tracks after (s.note v.spec (missing count.val r.spec).toList) ⦄ := by
  unfold resolve_index
  by_cases known : r.index > count
  case neg =>
    have small : r.spec.key ≤ count.val := by
      change r.index.val ≤ count.val
      scalar_tac
    rw [ite_eq_right known, missing, ite_eq_left small]
    exact (WP.spec_ok _).mpr t
  have large : ¬ r.spec.key ≤ count.val := by
    change ¬ r.index.val ≤ count.val
    scalar_tac
  rw [ite_eq_left known, missing, ite_eq_right large]
  by_cases zero_ : count = 0#usize
  · subst zero_
    rw [ite_eq_left rfl, Std.bind_ok]
    exact note_spec t v Fault.NoCapture r.start r.stop
  · have off : (count.val == 0) = false :=
      beq_eq_false_iff_ne.mpr fun e => zero_ (UScalar.eq_of_val_eq e)
    rw [ite_eq_right zero_, off, Std.bind_ok]
    exact note_spec t v Fault.UnknownIndex r.start r.stop

theorem resolve_indices_loop_spec (v : View) {g : Groups} {p : Regex.Groups} {pos : Nat}
    (h : Models g p pos) (fuel : Nat) : ∀ (i : Usize) (log : Log) (s : Seen),
      g.decimal.val.length - i.val ≤ fuel → Tracks log s →
      resolve_indices_loop v g log i ⦃ after => Tracks after (s.note v.spec
        (((g.decimal.val.drop i.val).map IndexReference.spec).filterMap (missing p.count))) ⦄ := by
  have room := g.decimal.property
  have done : ∀ (i : Usize) (log : Log) (s : Seen), ¬ i.val < g.decimal.val.length → Tracks log s →
      resolve_indices_loop v g log i ⦃ after => Tracks after (s.note v.spec
        (((g.decimal.val.drop i.val).map IndexReference.spec).filterMap (missing p.count))) ⦄ := by
    intro i log s far t
    rw [resolve_indices_loop.eq_def]
    dsimp only
    rw [ite_eq_right (by scalar_tac), List.drop_of_length_le (Nat.le_of_not_lt far)]
    exact (WP.spec_ok _).mpr t
  induction fuel with
  | zero => exact fun i log s few t => done i log s (by scalar_tac) t
  | succ fuel ih =>
    intro i log s few t
    by_cases inside : i.val < g.decimal.val.length
    case neg => exact done i log s inside t
    rw [resolve_indices_loop.eq_def]
    dsimp only
    rw [ite_eq_left (by scalar_tac)]
    step as ⟨r, hr⟩
    apply WP.spec_bind (resolve_index_spec v g.count r t)
    intro log1 t1
    rw [h.count] at t1
    step as ⟨n, hn⟩
    rw [List.drop_eq_getElem_cons inside, ← hr, List.map_cons, filter_step, Seen.note_append, ← hn]
    exact ih n log1 _ (by scalar_tac) t1

theorem resolve_spec (v : View) {g : Groups} {p : Regex.Groups} {pos : Nat} (h : Models g p pos)
    {log : Log} {s : Seen} (t : Tracks log s) :
    resolve v g log ⦃ after => Tracks after (s.note v.spec p.resolve) ⦄ := by
  unfold resolve resolve_names resolve_indices
  apply WP.spec_bind (resolve_names_loop_spec v h _ 0#usize log s (Nat.le_refl _) t)
  intro log1 t1
  apply WP.spec_mono (resolve_indices_loop_spec v h _ 0#usize log1 _ (Nat.le_refl _) t1)
  intro after done
  rw [show (0#usize).val = 0 from rfl, List.drop_zero, List.drop_zero, h.named, h.decimal,
    ← Seen.note_append] at done
  exact done

end seedbed_typescript.check.regex.groups
