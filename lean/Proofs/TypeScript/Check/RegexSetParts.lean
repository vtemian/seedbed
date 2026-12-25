import Proofs.TypeScript.Check.RegexSetProgress
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.regex.set

open Spec.TypeScript
open view log context hex property ranges set_character

theorem class_end_spec (v : View) (pos : Usize) :
    class_end v pos ⦃ r => r = Regex.classEnd v.spec pos.val ⦄ := by
  unfold class_end Regex.classEnd
  step as ⟨n, hn⟩
  by_cases far : pos.val ≥ v.spec.size
  · rw [ite_eq_left (by scalar_tac), decide_eq_true far]
    exact (WP.spec_ok _).mpr rfl
  · rw [ite_eq_right (by scalar_tac), decide_eq_false far]
    step as ⟨c, hc⟩
    rw [← hc]
    exact (beq_of c 93#u32).symm

theorem end_inside {v : Regex.View} {pos : Nat} (h : Regex.classEnd v pos = false) :
    pos < v.size := by
  by_contra far
  rw [Regex.classEnd, decide_eq_true (Nat.le_of_not_lt far)] at h
  simp at h

theorem sign_known (c : U32) : (match c with
    | 38#uscalar => ok true
    | 45#uscalar => ok true
    | _ => ok false : Result Bool) ⦃ r => r = (c.val == 45 || c.val == 38) ⦄ := by
  split
  · exact (WP.spec_ok _).mpr (by decide)
  · exact (WP.spec_ok _).mpr (by decide)
  next a1 a2 =>
    have b1 : (c.val == 38) = false :=
      beq_eq_false_iff_ne.mpr fun e => a1 (UScalar.eq_of_val_eq e)
    have b2 : (c.val == 45) = false :=
      beq_eq_false_iff_ne.mpr fun e => a2 (UScalar.eq_of_val_eq e)
    rw [WP.spec_ok, b1, b2]
    rfl

theorem set_operator_spec (v : View) (pos : Usize) :
    set_operator v pos ⦃ r => r = Regex.setOperator v.spec pos.val ⦄ := by
  unfold set_operator Regex.setOperator
  dsimp only
  step as ⟨c, hc⟩
  rw [← hc]
  apply WP.spec_bind (sign_known c)
  rintro b rfl
  cases (c.val == 45 || c.val == 38) with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    simp only [↓reduceIte, Bool.true_and]
    step as ⟨d, hd⟩
    rw [← hd]
    exact (beq_of d c).symm

theorem operator_inside {v : View} {pos : Nat} (h : Regex.setOperator v.spec pos = true) :
    pos + 1 < v.spec.size := by
  unfold Regex.setOperator at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rw [v.spec_size]
  apply View.inside rfl
  rw [h.2]
  rcases h.1 with e | e <;> rw [e] <;> decide

structure Returns (v : View) (s : Seen) (p : Regex.Read Regex.Operand) (o : Operand) (after : Log) :
    Prop where
  character : o.character.map (·.val) = p.value.character
  strings : o.strings = p.value.strings
  done : Done v s p.next p.issues o.next after

theorem after_spec {v : View} (fits : v.Fits) (start next : Usize) (low : start.val < v.spec.size) :
    after start next ⦃ r => r.val = max (start.val + 1) next.val ⦄ := by
  have room := fits.size
  have size := v.spec_size
  unfold after
  by_cases forward : next > start
  · rw [ite_eq_left forward, WP.spec_ok]
    scalar_tac
  · rw [ite_eq_right forward]
    step as ⟨r, hr⟩
    scalar_tac

theorem leaf_spec {ctx : Context} (fits : ctx.input.Fits) (nested : Nat → Regex.Read Bool)
    (pos : Usize) (inside : pos.val < ctx.input.spec.size)
    (plain_ : ctx.input.spec.code pos.val ≠ 91) {log : Log} {s : Seen} (t : Tracks log s) :
    leaf ctx pos log ⦃ r after =>
      Returns ctx.input s (Regex.setOperand ctx.spec nested pos.val) r after ⦄ := by
  unfold leaf Regex.setOperand class_value
  rw [show ctx.spec.input = ctx.input.spec from rfl]
  dsimp only
  rw [ite_eq_right (show ¬ (ctx.input.spec.code pos.val == 91) = true by simpa using plain_)]
  step as ⟨c, hc⟩
  rw [← hc, show (c.val == 92) = decide (c = 92#u32) from beq_of c 92#u32]
  by_cases slash : c = 92#u32
  case neg =>
    rw [ite_eq_right slash, ite_eq_right (show ¬ decide (c = 92#u32) = true by simpa using slash)]
    step with set_character_spec fits pos inside t as ⟨p, after, h⟩
    exact ⟨congrArg some h.value, rfl, h.done⟩
  rw [ite_eq_left slash, ite_eq_left (decide_eq_true slash)]
  step with class_escape_spec fits pos inside t as ⟨o, log1, h⟩
  cases found : Regex.classEscape ctx.spec pos.val with
  | some p =>
    rw [found] at h
    cases o with
    | none => exact h.elim
    | some f => exact (WP.spec_ok _).mpr ⟨rfl, h.value, h.done⟩
  | none =>
    rw [found] at h
    cases o with
    | some f => exact h.elim
    | none =>
      rw [show log1 = log from h]
      step as ⟨d, hd⟩
      rw [← hd, show (d.val == 113) = decide (d = 113#u32) from beq_of d 113#u32]
      by_cases quoted : d = 113#u32
      · rw [ite_eq_left quoted, ite_eq_left (decide_eq_true quoted)]
        step with string_disjunction_spec fits pos inside t as ⟨f, after, g⟩
        exact ⟨rfl, g.value, g.done⟩
      · rw [ite_eq_right quoted,
          ite_eq_right (show ¬ decide (d = 113#u32) = true by simpa using quoted)]
        step with set_character_spec fits pos inside t as ⟨p, after, g⟩
        exact ⟨congrArg some g.value, rfl, g.done⟩

theorem separator_spec {v : View} (fits : v.Fits) (op : U32) (pos : Usize)
    (inside : pos.val < v.spec.size) {log : Log} {s : Seen} (t : Tracks log s) :
    separator v op pos log ⦃ next after =>
      Done v s (Regex.separator v.spec op.val pos.val).next
        (Regex.separator v.spec op.val pos.val).issues next after ⦄ := by
  have room := fits.size
  have size := v.spec_size
  unfold separator Regex.separator
  dsimp only
  step as ⟨c, hc⟩
  rw [← hc]
  apply WP.spec_bind (sign_known c)
  rintro b rfl
  have flip : (c.val != 38 && c.val != 45) = !(c.val == 45 || c.val == 38) := by
    cases h1 : c.val == 45 <;> cases h2 : c.val == 38 <;> simp_all
  rw [flip]
  cases sign : (c.val == 45 || c.val == 38) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    step with missing_spec t as ⟨after, h⟩
    exact ⟨rfl, h⟩
  | true =>
  simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
  step as ⟨d, hd⟩
  rw [← hd, show (d.val != c.val) = (d != c) from bne_of d c]
  by_cases twice : d = c
  case neg =>
    rw [ite_eq_left (bne_iff_ne.mpr twice), ite_eq_left (bne_iff_ne.mpr twice)]
    have fault : (if c = 38#u32 then ok Fault.Unexpected else ok Fault.MixedOperators : Result Fault) ⦃
        f => f.spec = if (c.val == 38) = true then .unexpected else .mixedOperators ⦄ := by
      rw [show (c.val == 38) = decide (c = 38#u32) from beq_of c 38#u32]
      by_cases e : c = 38#u32
      · rw [ite_eq_left e, ite_eq_left (decide_eq_true e)]
        exact (WP.spec_ok _).mpr rfl
      · rw [ite_eq_right e, ite_eq_right (show ¬ decide (c = 38#u32) = true by simpa using e)]
        exact (WP.spec_ok _).mpr rfl
    step with fault as ⟨f, hf⟩
    step as ⟨i, hi⟩
    step with note_spec t as ⟨after, h⟩
    rw [hf, hi] at h
    exact ⟨hi, h⟩
  subst twice
  have next_ : pos.val + 1 < v.units.val.length := by
    apply code_at hd
    simp only [Bool.or_eq_true, beq_iff_eq] at sign
    rcases sign with e | e <;> rw [e] <;> decide
  rw [ite_eq_right (by simp), ite_eq_right (show ¬ (d != d) = true by simp)]
  have mixed : (if (d != op) = true then do
        let i1 ← pos + 2#usize
        note log v Fault.MixedOperators pos i1
      else ok log) ⦃ after => Tracks after (s.note v.spec
        (if (d.val != op.val) = true then [⟨.mixedOperators, pos.val, pos.val + 2⟩] else [])) ⦄ := by
    rw [show (d.val != op.val) = (d != op) from bne_of d op]
    cases d != op with
    | false => exact (WP.spec_ok _).mpr t
    | true =>
      simp only [↓reduceIte]
      step as ⟨i, hi⟩
      step with note_spec t as ⟨after, h⟩
      rw [hi] at h
      exact h
  step with mixed as ⟨log1, t1⟩
  rw [show (d.val == 38) = decide (d = 38#u32) from beq_of d 38#u32]
  by_cases amp : d = 38#u32
  case neg =>
    rw [ite_eq_right amp, decide_eq_false amp, Bool.false_and, ite_eq_right Bool.false_ne_true]
    step as ⟨i, hi⟩
    exact ⟨hi, t1⟩
  rw [ite_eq_left amp, decide_eq_true amp, Bool.true_and]
  step as ⟨e, he⟩
  rw [← he, show (e.val == 38) = decide (e = 38#u32) from beq_of e 38#u32]
  by_cases third : e = 38#u32
  · subst third
    have more := code_at he (by decide)
    rw [ite_eq_left rfl, ite_eq_left (decide_eq_true rfl)]
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step with note_spec t1 as ⟨after, h⟩
    rw [← Seen.note_append, h2, h3] at h
    exact ⟨h3, h⟩
  · rw [ite_eq_right third, ite_eq_right (show ¬ decide (e = 38#u32) = true by simpa using third)]
    step as ⟨i, hi⟩
    exact ⟨hi, t1⟩

theorem complement_spec (ctx : Context) (c : Class) (start : Usize) {o : Operand} {log : Log}
    {s : Seen} (t : Tracks log s) :
    complement ctx c start o log ⦃ after => Tracks after (s.note ctx.input.spec
      (if (c.invert && o.strings) = true then [⟨.stringComplement, start.val, o.next.val⟩]
        else [])) ⦄ := by
  unfold complement
  cases c.invert with
  | false => exact (WP.spec_ok _).mpr t
  | true =>
    cases o.strings with
    | false => exact (WP.spec_ok _).mpr t
    | true => exact note_spec t _ _ _ _

def rangedAt (v : Regex.View) (pos : Nat) : Bool :=
  v.code pos == 45 && v.code (pos + 1) != 45 && !Regex.classEnd v (pos + 1)

theorem ranged_spec {v : View} (fits : v.Fits) (pos : Usize) :
    ranged v pos ⦃ r => r = rangedAt v.spec pos.val ⦄ := by
  have room := fits.size
  unfold ranged rangedAt
  step as ⟨c, hc⟩
  rw [← hc, show (c.val == 45) = decide (c = 45#u32) from beq_of c 45#u32]
  by_cases dash : c = 45#u32
  case neg =>
    rw [ite_eq_right dash, decide_eq_false dash]
    exact (WP.spec_ok _).mpr rfl
  subst dash
  have inside := code_at hc (by decide)
  rw [ite_eq_left rfl, decide_eq_true rfl]
  step as ⟨d, hd⟩
  rw [← hd, show (d.val != 45) = (d != 45#u32) from bne_of d 45#u32]
  cases d != 45#u32 with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    simp only [↓reduceIte, Bool.true_and]
    step as ⟨i, hi⟩
    step with class_end_spec as ⟨b, hb⟩
    rw [← hi, ← hb]
    cases b <;> rfl

def joinedAt (v : Regex.View) (pos : Nat) : Regex.Read _root_.Unit :=
  if Regex.setOperator v pos then ⟨(), pos + 2, [⟨.mixedOperators, pos, pos + 2⟩]⟩
  else if v.code pos == 38 then ⟨(), pos + 1, [⟨.unexpected, pos, pos + 1⟩]⟩
  else if v.code pos == 45 then ⟨(), pos + 1, []⟩
  else ⟨(), pos, []⟩

theorem joined_spec {ctx : Context} (fits : ctx.input.Fits) (pos : Usize) {log : Log} {s : Seen}
    (t : Tracks log s) :
    joined ctx pos log ⦃ next after =>
      Done ctx.input s (joinedAt ctx.input.spec pos.val).next
        (joinedAt ctx.input.spec pos.val).issues next after ⦄ := by
  have room := fits.size
  have size := ctx.input.spec_size
  unfold joined joinedAt
  step with set_operator_spec as ⟨b, hb⟩
  rw [← hb]
  cases b with
  | true =>
    have more := operator_inside hb.symm
    simp only [↓reduceIte]
    step as ⟨i, hi⟩
    step with note_spec t as ⟨after, h⟩
    rw [hi] at h
    exact ⟨hi, h⟩
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  step as ⟨c, hc⟩
  rw [← hc, show (c.val == 38) = decide (c = 38#u32) from beq_of c 38#u32,
    show (c.val == 45) = decide (c = 45#u32) from beq_of c 45#u32]
  by_cases amp : c = 38#u32
  · subst amp
    have inside := code_at hc (by decide)
    rw [ite_eq_left rfl, ite_eq_left (decide_eq_true rfl)]
    step as ⟨i, hi⟩
    step with note_spec t as ⟨after, h⟩
    rw [hi] at h
    exact ⟨hi, h⟩
  rw [ite_eq_right amp, ite_eq_right (show ¬ decide (c = 38#u32) = true by simpa using amp)]
  by_cases dash : c = 45#u32
  · subst dash
    have inside := code_at hc (by decide)
    rw [ite_eq_left rfl, ite_eq_left (decide_eq_true rfl)]
    step as ⟨i, hi⟩
    exact ⟨hi, t⟩
  · rw [ite_eq_right dash, ite_eq_right (show ¬ decide (c = 45#u32) = true by simpa using dash)]
    exact (WP.spec_ok _).mpr ⟨rfl, t⟩

theorem step_generates (ctx : Regex.Context) (nested : Nat → Regex.Read Bool) (invert : Bool)
    (start : Nat) (left : Regex.Read Regex.Operand) :
    Regex.unionStep ctx nested invert start left =
      if rangedAt ctx.input left.next = true then Regex.setRange ctx nested invert start left
      else ⟨false, (joinedAt ctx.input left.next).next, (joinedAt ctx.input left.next).issues⟩ := by
  unfold Regex.unionStep rangedAt joinedAt
  dsimp only
  cases op : Regex.setOperator ctx.input left.next with
  | true =>
    have off : (ctx.input.code left.next == 45 && ctx.input.code (left.next + 1) != 45) = false := by
      rw [Bool.eq_false_iff]
      intro h
      unfold Regex.setOperator at op
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h op
      exact h.2 (op.2.trans h.1)
    rw [off]
    rfl
  | false =>
    by_cases dash : ctx.input.code left.next = 45
    · have next_ : (ctx.input.code (left.next + 1) != 45) = true := by
        rw [bne_iff_ne]
        intro e
        rw [Regex.setOperator, dash, e] at op
        exact absurd op (by decide)
      rw [dash, next_]
      cases Regex.classEnd ctx.input (left.next + 1) <;> rfl
    · have a : (ctx.input.code left.next == 45) = false := beq_eq_false_iff_ne.mpr dash
      have b : (ctx.input.code left.next != 45) = true := bne_iff_ne.mpr dash
      rw [a, b]
      cases ctx.input.code left.next == 38 <;> rfl

def lowIssues (start : Nat) (left : Regex.Read Regex.Operand) : List Regex.Issue :=
  if left.value.character.isNone then [⟨.endpoint, start, left.next⟩] else []

def boundIssues (start second : Nat) (left right : Regex.Read Regex.Operand) : List Regex.Issue :=
  if right.value.character.isNone then [⟨.endpoint, second, right.next⟩]
  else if reversedAt left.value.character right.value.character then
    [⟨.reversedRange, start, right.next⟩]
  else []

theorem range_generates (ctx : Regex.Context) (nested : Nat → Regex.Read Bool) (invert : Bool)
    (start : Nat) (left : Regex.Read Regex.Operand) :
    Regex.setRange ctx nested invert start left =
      let right := Regex.setOperand ctx nested (left.next + 1)
      ⟨right.value.strings, right.next, lowIssues start left ++ right.issues ++
        Regex.complementIssue invert (left.next + 1) right ++
          boundIssues start (left.next + 1) left right⟩ := by
  unfold Regex.setRange lowIssues boundIssues reversedAt
  dsimp only
  generalize Regex.setOperand ctx nested (left.next + 1) = right
  cases left.value.character <;> cases right.value.character <;> rfl

theorem range_end_spec {ctx : Context} (fits : ctx.input.Fits) (c : Class) (item : Item)
    {left right : Regex.Read Regex.Operand} (hl : item.left.character.map (·.val) = left.value.character)
    (hn : item.left.next.val = left.next) (more : left.next < ctx.input.spec.size) {o : Operand}
    {log : Log} {s : Seen} (h : Returns ctx.input s right o log) :
    range_end ctx c item o log ⦃ after => Tracks after (s.note ctx.input.spec (right.issues ++
      Regex.complementIssue c.invert (left.next + 1) right ++
        boundIssues item.start.val (left.next + 1) left right)) ⦄ := by
  have room := fits.size
  have size := ctx.input.spec_size
  unfold range_end
  step as ⟨second, h2⟩
  rw [hn] at h2
  step with complement_spec ctx c second h.done.log as ⟨log1, t1⟩
  rw [← Seen.note_append, h.strings, h.done.next, h2] at t1
  change Tracks log1 (s.note _ (right.issues ++ Regex.complementIssue c.invert (left.next + 1) right))
    at t1
  rw [Seen.note_append]
  unfold boundIssues
  rw [← h.character, ← hl]
  cases character : o.character with
  | none =>
    simp only [↓reduceIte, Option.map_none, Option.isNone_none]
    step with note_spec t1 as ⟨after, g⟩
    rw [h2, h.done.next] at g
    exact g
  | some k =>
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
      Option.map_some]
    step with reversed_spec as ⟨b, hb⟩
    have shown : reversedAt (item.left.character.map (·.val)) (some k.val) = b := hb.symm
    cases b with
    | true =>
      simp only [↓reduceIte]
      rw [ite_eq_left shown]
      step with note_spec t1 as ⟨after, g⟩
      rw [h.done.next] at g
      exact g
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right (show ¬ reversedAt (item.left.character.map (·.val)) (some k.val) = true by
        rw [shown]
        decide)]
      exact (WP.spec_ok _).mpr t1

end seedbed_typescript.check.regex.set
