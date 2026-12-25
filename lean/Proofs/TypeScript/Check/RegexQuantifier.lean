import Proofs.TypeScript.Check.RegexRounding
import Proofs.TypeScript.Check.RegexProperty
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.regex.quantifier

open Spec.TypeScript
open view log context hex property
open seedbed_typescript.check.regex.«name»
open seedbed_typescript.check.number_key.big
open seedbed_typescript.check.number_key.rounding

theorem digits_end_loop_spec {v : View} (fits : v.Fits) (fuel : Nat) :
    ∀ pos : Usize, v.spec.size - pos.val ≤ fuel → digits_end_loop v pos ⦃ r =>
      r.val = v.spec.skip Initial.digit pos.val ⦄ := by
  have room := fits.size
  have size := v.spec_size
  induction fuel with
  | zero =>
    intro pos left
    have off : Initial.digit (v.spec.code pos.val) = false := by
      rw [View.outside (by scalar_tac)]
      decide
    rw [digits_end_loop.eq_def, skip_stop v.spec off]
    step as ⟨c, hc⟩
    step as ⟨b, hb⟩
    rw [hc, off] at hb
    rw [hb]
    exact (WP.spec_ok _).mpr rfl
  | succ fuel ih =>
    intro pos left
    rw [digits_end_loop.eq_def]
    step as ⟨c, hc⟩
    step as ⟨b, hb⟩
    rw [hc] at hb
    cases b with
    | false =>
      rw [skip_stop v.spec hb.symm]
      exact (WP.spec_ok _).mpr rfl
    | true =>
      have inside : pos.val < v.spec.size := by
        by_contra far
        rw [View.outside (by scalar_tac)] at hb
        exact absurd hb (by decide)
      simp only [↓reduceIte]
      step as ⟨next, hn⟩
      rw [skip_step v.spec inside hb.symm, ← hn]
      exact ih next (by scalar_tac)

@[step]
theorem digits_end_spec {v : View} (fits : v.Fits) (start : Usize) :
    digits_end v start ⦃ r => r.val = v.spec.skip Initial.digit start.val ⦄ :=
  digits_end_loop_spec fits _ start (Nat.le_refl _)

theorem skip_all (v : Regex.View) (accept : Nat → Bool) (pos : Nat) :
    ∀ i, pos ≤ i → i < v.skip accept pos → accept (v.code i) = true := by
  induction n : v.size - pos using Nat.strong_induction_on generalizing pos with
  | _ n ih =>
    intro i low high
    rw [Regex.View.skip.eq_def] at high
    split at high
    next inside =>
      split at high
      next hit =>
        rcases Nat.lt_or_eq_of_le low with less_ | same
        · exact ih _ (by scalar_tac) (pos + 1) rfl i less_ high
        · rw [← same]
          exact hit
      · scalar_tac
    · scalar_tac

theorem digit_value_spec (c : U32) (h : Initial.digit c.val = true) :
    digit_value c ⦃ r => r.val.toNat = c.val - 48 ∧ 0 ≤ r.val ∧ r.val.toNat ≤ 9 ⦄ := by
  have range_ : 48 ≤ c.val ∧ c.val ≤ 57 := by simpa [Initial.digit] using h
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
    have zero : c.val = 48 := by
      by_contra other
      have cases_ : c.val = 49 ∨ c.val = 50 ∨ c.val = 51 ∨ c.val = 52 ∨ c.val = 53 ∨ c.val = 54 ∨
        c.val = 55 ∨ c.val = 56 ∨ c.val = 57 := by clear * - range_ other; scalar_tac
      rcases cases_ with e | e | e | e | e | e | e | e | e
      · exact a1 (UScalar.eq_of_val_eq e)
      · exact a2 (UScalar.eq_of_val_eq e)
      · exact a3 (UScalar.eq_of_val_eq e)
      · exact a4 (UScalar.eq_of_val_eq e)
      · exact a5 (UScalar.eq_of_val_eq e)
      · exact a6 (UScalar.eq_of_val_eq e)
      · exact a7 (UScalar.eq_of_val_eq e)
      · exact a8 (UScalar.eq_of_val_eq e)
      · exact a9 (UScalar.eq_of_val_eq e)
    rw [WP.spec_ok, zero]
    decide

def folded (acc : Nat) (l : List Nat) : Nat :=
  l.foldl (fun n c => min Regex.infinity (10 * n + (c - 48))) acc

def width_ : Nat := 1024

theorem infinity_eq : Regex.infinity = 2 ^ width_ :=
  Nat.one_shiftLeft width_

theorem infinity_top : Regex.infinity * 10 + 9 < top := by
  have up : 2 ^ (width_ + 6) ≤ top := top_ge (by decide)
  have one : 1 ≤ 2 ^ width_ := Nat.two_pow_pos _
  rw [Nat.pow_add] at up
  rw [infinity_eq]
  generalize 2 ^ width_ = x at up one ⊢
  scalar_tac

theorem count_value_loop_spec {v : View} (fits : v.Fits) (stop : Usize)
    (high : stop.val ≤ v.spec.size) {limit : Big} (hl : Is limit Regex.infinity) (fuel : Nat) :
    ∀ (value : Big) (n : Nat) (pos : Usize), stop.val - pos.val ≤ fuel → Is value n →
      n ≤ Regex.infinity → (∀ i, pos.val ≤ i → i < stop.val →
        Initial.digit (v.spec.code i) = true) →
      count_value_loop v stop limit value pos ⦃ r =>
        Is r (folded n (v.spec.slice pos.val stop.val)) ∧
          folded n (v.spec.slice pos.val stop.val) ≤ Regex.infinity ⦄ := by
  have room := fits.size
  have size := v.spec_size
  have wide := infinity_top
  induction fuel with
  | zero =>
    intro value n pos left hv few _
    rw [count_value_loop.eq_def, ite_eq_right (by scalar_tac), slice_done _ (by scalar_tac)]
    exact (WP.spec_ok _).mpr ⟨hv, few⟩
  | succ fuel ih =>
    intro value n pos left hv few digits
    rw [count_value_loop.eq_def]
    by_cases more : pos.val < stop.val
    case neg =>
      rw [ite_eq_right (by scalar_tac), slice_done _ (by scalar_tac)]
      exact (WP.spec_ok _).mpr ⟨hv, few⟩
    rw [ite_eq_left (by scalar_tac), slice_step _ more high]
    step as ⟨c, hc⟩
    step with digit_value_spec c (by rw [hc]; exact digits pos.val (Nat.le_refl _) more) as
      ⟨d, hd, low, nine⟩
    rw [hc] at hd
    have ten : (10#i128).val.toNat = 10 := by decide
    have bound : n * 10 + d.val.toNat < top := by
      refine Nat.lt_of_le_of_lt ?_ wide
      exact Nat.add_le_add (Nat.mul_le_mul_right 10 few) nine
    step with scaled_spec hv 10#i128 d (by unfold Digit; decide)
      (by unfold Digit; scalar_tac) (by rw [ten]; exact bound) as ⟨value1, h1⟩
    step with less_spec hl h1 as ⟨b, hb⟩
    have next_ : (if b = true then scaled limit 1#i128 0#i128 else ok value1) ⦃ r =>
        Is r (min Regex.infinity (10 * n + (v.spec.code pos.val - 48))) ⦄ := by
      rw [← hd, Nat.mul_comm 10 n]
      by_cases over : Regex.infinity < n * 10 + d.val.toNat
      · rw [hb, decide_eq_true over, ite_eq_left rfl, Nat.min_eq_left (Nat.le_of_lt over)]
        have same : Regex.infinity * (1#i128).val.toNat + (0#i128).val.toNat = Regex.infinity := by
          rw [show (1#i128).val.toNat = 1 by decide, show (0#i128).val.toNat = 0 by decide,
            Nat.mul_one, Nat.add_zero]
        have := scaled_spec hl 1#i128 0#i128 (by unfold Digit; decide) (by unfold Digit; decide)
          (by rw [same]; exact Nat.lt_of_le_of_lt (by clear * -; scalar_tac) wide)
        rw [same] at this
        exact this
      · rw [hb, decide_eq_false over, ite_eq_right Bool.false_ne_true,
          Nat.min_eq_right (Nat.le_of_not_lt over)]
        exact (WP.spec_ok _).mpr h1
    step with next_ as ⟨value2, h2⟩
    step as ⟨next, hn⟩
    rw [← hn]
    exact ih value2 _ next (by scalar_tac) h2 (Nat.min_le_left _ _)
      (fun i a b => digits i (by scalar_tac) b)

theorem count_value_spec {v : View} (fits : v.Fits) (start stop : Usize)
    (high : stop.val ≤ v.spec.size)
    (digits : ∀ i, start.val ≤ i → i < stop.val → Initial.digit (v.spec.code i) = true) :
    count_value v start stop ⦃ r => ∃ n, Is r n ∧ n ≤ Regex.infinity ∧
      Regex.countValue v.spec start.val stop.val = Regex.roundedCount n ⦄ := by
  unfold count_value
  step with small_nat (v := 1#i128) (by decide) (by decide) as ⟨one, h1⟩
  have same : 1 * 2 ^ (1024#i128).val.toNat = Regex.infinity := by
    rw [infinity_eq, show (1024#i128).val.toNat = width_ by decide, Nat.one_mul]
  step with doubled_spec h1 1024#i128 (by
    rw [same]
    exact Nat.lt_of_le_of_lt (by clear * -; scalar_tac) infinity_top) as ⟨limit, h2⟩
  rw [show 1 * 2 ^ 1024 = Regex.infinity by rw [infinity_eq, Nat.one_mul, width_]] at h2
  step with small_nat (v := 0#i128) (by decide) (by decide) as ⟨zero, h3⟩
  apply WP.spec_mono (count_value_loop_spec fits stop high h2 _ zero _ start (Nat.le_refl _) h3
    (Nat.zero_le _) digits)
  rintro r ⟨a, b⟩
  exact ⟨_, a, b, rfl⟩

structure Counts.Good (v : View) (c : Counts) : Prop where
  low : c.start.val ≤ c.lower.val
  middle : c.lower.val ≤ c.stop.val
  high : c.stop.val ≤ v.spec.size
  first : ∀ i, c.start.val ≤ i → i < c.lower.val → Initial.digit (v.spec.code i) = true
  second : ∀ i, c.lower.val + 1 ≤ i → i < c.stop.val → Initial.digit (v.spec.code i) = true

theorem descending_spec {v : View} (fits : v.Fits) {c : Counts} (good : c.Good v)
    (some_ : c.lower.val < c.stop.val) :
    descending v c ⦃ r => r = decide (Regex.countValue v.spec c.start.val c.lower.val >
      Regex.countValue v.spec (c.lower.val + 1) c.stop.val) ⦄ := by
  have room := fits.size
  have size := v.spec_size
  have h1 := good.middle
  have h2 := good.high
  unfold descending
  step with count_value_spec fits c.start c.lower (by scalar_tac) good.first as ⟨low, m, a1, a2, a3⟩
  step as ⟨i, hi⟩
  step with count_value_spec fits i c.stop h2 (by rw [hi]; exact good.second) as
    ⟨high, n, b1, b2, b3⟩
  rw [hi] at b3
  rw [a3, b3]
  step with less_spec b1 a1 as ⟨b, hb⟩
  by_cases order_ : n < m
  case neg =>
    rw [hb, decide_eq_false order_, ite_eq_right Bool.false_ne_true, WP.spec_ok,
      decide_eq_false (Nat.not_lt.mpr (rounded_mono (Nat.le_of_not_lt order_)))]
  rw [hb, decide_eq_true order_, ite_eq_left rfl]
  step with small_nat (v := 1#i128) (by decide) (by decide) as ⟨one, h1⟩
  have fit {k : Nat} (h : k ≤ Regex.infinity) : Fits k 1 := by
    refine ⟨Nat.lt_of_le_of_lt h ?_, Nat.one_lt_two_pow (by decide), by decide⟩
    rw [infinity_eq]
    exact Nat.pow_lt_pow_right (by decide) (show width_ < broad by decide)
  step with units_spec b1 h1 (fit b2) as ⟨u, hu⟩
  step with units_spec a1 h1 (fit a2) as ⟨w, hw⟩
  apply WP.spec_mono (less_spec hu hw)
  rintro r rfl
  simp only [rounded_lt]

theorem literal_spec (ctx : Context) (complete : Bool) :
    literal ctx complete ⦃ r => r = (!complete && !ctx.spec.mode.wide) ⦄ := by
  unfold literal
  cases complete with
  | true => exact (WP.spec_ok _).mpr rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    step as ⟨b, hb⟩
    rw [show ctx.spec.mode.wide = b from hb.symm]
    cases b <;> rfl

theorem finish_spec {v : View} (fits : v.Fits) (pos stop : Usize) (available : Bool)
    {log : Log} {s : Seen} {issues : List Regex.Issue} (t : Tracks log (s.note v.spec issues)) :
    finish v pos stop available log ⦃ r after =>
      Gives v s (Regex.finishQuantifier v.spec pos.val stop.val available issues) r after ⦄ := by
  have room := fits.size
  have size := v.spec_size
  unfold finish Regex.finishQuantifier
  dsimp only
  step as ⟨c, hc⟩
  rw [← hc]
  have next_ : (if c = 63#u32 then stop + 1#usize else ok stop) ⦃ r =>
      r.val = if (c.val == 63) = true then stop.val + 1 else stop.val ⦄ := by
    by_cases mark : c = 63#u32
    · subst mark
      have inside := code_at hc (by decide)
      rw [ite_eq_left rfl]
      step as ⟨n, hn⟩
      exact hn
    · have off : (c.val == 63) = false :=
        beq_eq_false_iff_ne.mpr fun e => mark (UScalar.eq_of_val_eq e)
      rw [ite_eq_right mark, off]
      exact (WP.spec_ok _).mpr rfl
  step with next_ as ⟨next, hn⟩
  rw [← hn]
  cases available with
  | true =>
    simp only [↓reduceIte, List.append_nil]
    exact (WP.spec_ok _).mpr ⟨rfl, rfl, t⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    step with note_spec t as ⟨after, h⟩
    rw [← Seen.note_append] at h
    exact ⟨rfl, rfl, h⟩

theorem read_counts_spec {v : View} (fits : v.Fits) (start lower : Usize)
    (low : start.val ≤ v.spec.size) (at_ : lower.val = v.spec.skip Initial.digit start.val) :
    read_counts v start lower ⦃ c => c.Good v ∧ c.start = start ∧ c.lower = lower ∧
      c.stop.val = (if (v.spec.code lower.val == 44) = true then
        v.spec.skip Initial.digit (lower.val + 1) else lower.val) ∧
      c.upper = decide (c.stop.val > lower.val + 1) ⦄ := by
  have room := fits.size
  have size := v.spec_size
  have bounds_ := v.spec.skip_bounds Initial.digit low
  rw [← at_] at bounds_
  have first : ∀ i, start.val ≤ i → i < lower.val → Initial.digit (v.spec.code i) = true := by
    rw [at_]
    exact skip_all v.spec _ _
  unfold read_counts
  step as ⟨c, hc⟩
  rw [← hc]
  by_cases comma : c = 44#u32
  · subst comma
    have inside := code_at hc (by decide)
    rw [ite_eq_left rfl, ite_eq_left (show ((44#u32 : U32).val == 44) = true from rfl)]
    step as ⟨i, hi⟩
    step with digits_end_spec fits i as ⟨stop, hstop⟩
    rw [hi] at hstop
    have after := v.spec.skip_bounds Initial.digit (pos := lower.val + 1) (by scalar_tac)
    rw [← hstop] at after ⊢
    refine ⟨⟨bounds_.1, by scalar_tac, after.2, first, ?_⟩, by scalar_tac⟩
    dsimp only
    rw [hstop]
    exact skip_all v.spec _ _
  · have off : (c.val == 44) = false :=
      beq_eq_false_iff_ne.mpr fun e => comma (UScalar.eq_of_val_eq e)
    rw [ite_eq_right comma, off]
    exact (WP.spec_ok _).mpr ⟨⟨bounds_.1, Nat.le_refl _, bounds_.2, first, by
      dsimp only
      intro i a b
      scalar_tac⟩, rfl, rfl, rfl, by simp⟩

theorem vague_spec (v : View) (c : Counts) (closed : Bool) :
    vague v c closed ⦃ r => r = (c.lower.val == c.start.val &&
      !(v.spec.code c.lower.val == 44 && (c.upper || closed))) ⦄ := by
  unfold vague
  by_cases blank : c.lower.val = c.start.val
  · rw [ite_eq_left (UScalar.eq_of_val_eq blank), beq_iff_eq.mpr blank]
    step as ⟨d, hd⟩
    rw [← hd]
    by_cases comma : d = 44#u32
    · subst comma
      rw [ite_eq_left rfl, show ((44#u32 : U32).val == 44) = true from rfl]
      cases c.upper <;> cases closed <;> simp
    · have off : (d.val == 44) = false :=
        beq_eq_false_iff_ne.mpr fun e => comma (UScalar.eq_of_val_eq e)
      rw [ite_eq_right comma, off]
      simp
  · rw [ite_eq_right (fun e => blank (congrArg _ e)), beq_eq_false_iff_ne.mpr blank]
    exact (WP.spec_ok _).mpr rfl

theorem order_spec {v : View} (fits : v.Fits) {c : Counts} (good : c.Good v)
    (up : c.upper = decide (c.stop.val > c.lower.val + 1)) {log : Log} {s : Seen}
    (t : Tracks log s) :
    order v c log ⦃ after => Tracks after (s.note v.spec
      (if (c.lower.val == c.start.val) = true then
        [⟨.countMinimum, c.start.val, c.start.val⟩]
      else if (decide (c.stop.val > c.lower.val + 1) &&
          decide (Regex.countValue v.spec c.start.val c.lower.val >
            Regex.countValue v.spec (c.lower.val + 1) c.stop.val)) = true then
        [⟨.countOrder, c.start.val, c.stop.val⟩] else [])) ⦄ := by
  unfold order
  by_cases blank : c.lower.val = c.start.val
  · rw [ite_eq_left (UScalar.eq_of_val_eq blank), ite_eq_left (beq_iff_eq.mpr blank)]
    exact note_spec t _ _ _ _
  rw [ite_eq_right (fun e => blank (congrArg _ e)), ite_eq_right (fun e => blank (beq_iff_eq.mp e)),
    ← up]
  cases upper : c.upper with
  | false => exact (WP.spec_ok _).mpr t
  | true =>
    simp only [↓reduceIte, Bool.true_and]
    have more := of_decide_eq_true (up.symm.trans upper)
    step with descending_spec fits good (by scalar_tac) as ⟨b, hb⟩
    rw [← hb]
    cases b with
    | true => exact note_spec t _ _ _ _
    | false => exact (WP.spec_ok _).mpr t

theorem bounds_spec {ctx : Context} (fits : ctx.input.Fits) (pos : Usize) (available : Bool)
    (brace : ctx.input.spec.code pos.val = 123) {log : Log} {s : Seen} (t : Tracks log s) :
    bounds ctx pos available log ⦃ r after =>
      Gives ctx.input s (Regex.quantifier ctx.spec pos.val available) r after ⦄ := by
  have room := fits.size
  have size := ctx.input.spec_size
  have inside := View.inside brace (by decide)
  unfold bounds Regex.quantifier
  rw [show ctx.spec.input = ctx.input.spec from rfl]
  dsimp only
  rw [ite_eq_right (show ¬ (ctx.input.spec.code pos.val != 123) = true by rw [brace]; decide)]
  step as ⟨start, hs⟩
  step with digits_end_spec fits start as ⟨lower, hl⟩
  have hl2 := hl
  rw [hs] at hl2
  rw [← hl2, ← hs]
  have test : (lower != start) = !(lower.val == start.val) := by
    rw [Bool.eq_iff_iff]
    simp [UScalar.eq_equiv]
  step with literal_spec as ⟨b, hb⟩
  rw [test, Bool.not_not] at hb
  rw [← hb]
  cases b with
  | true => exact (WP.spec_ok _).mpr ⟨rfl, rfl, t⟩
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  step with read_counts_spec fits start lower (by scalar_tac) hl as ⟨c, good, h1, h2, h3, h4⟩
  rw [← h3]
  step as ⟨d, hd⟩
  rw [← hd]
  have closing : (decide (d = 125#u32)) = (d.val == 125) := by
    rw [Bool.eq_iff_iff]
    simp [UScalar.eq_equiv]
  rw [closing]
  step with vague_spec as ⟨b1, hb1⟩
  rw [h1, h2, h4] at hb1
  rw [← hb1]
  cases b1 with
  | true =>
    simp only [↓reduceIte]
    step with note_spec t as ⟨after, h⟩
    exact ⟨rfl, rfl, h⟩
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  step with literal_spec as ⟨b2, hb2⟩
  rw [← hb2]
  cases b2 with
  | true => exact (WP.spec_ok _).mpr ⟨rfl, rfl, t⟩
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  step with order_spec fits good (by rw [h2]; exact h4) t as ⟨log1, t1⟩
  rw [h1, h2] at t1
  step with expect_spec fits 125#u32 (by decide) c.stop t1 as ⟨next, log2, e1, e2⟩
  rw [← Seen.note_append] at e2
  rw [← e1]
  exact finish_spec fits pos next available e2

@[step]
theorem quantifier_spec {ctx : Context} (fits : ctx.input.Fits) (pos : Usize) (available : Bool)
    (inside : pos.val < ctx.input.spec.size) {log : Log} {s : Seen} (t : Tracks log s) :
    quantifier ctx pos available log ⦃ r after =>
      Gives ctx.input s (Regex.quantifier ctx.spec pos.val available) r after ⦄ := by
  have room := fits.size
  have size := ctx.input.spec_size
  unfold quantifier
  step as ⟨c, hc⟩
  by_cases brace : c = 123#u32
  · subst brace
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact bounds_spec fits pos available hc.symm t
  · rw [ite_eq_left (bne_iff_ne.mpr brace)]
    unfold Regex.quantifier
    dsimp only
    rw [show ctx.spec.input = ctx.input.spec from rfl, ← hc,
      ite_eq_left (show (c.val != 123) = true from
        bne_iff_ne.mpr fun e => brace (UScalar.eq_of_val_eq e))]
    step as ⟨n, hn⟩
    rw [← hn]
    exact finish_spec fits pos n available t

end seedbed_typescript.check.regex.quantifier
