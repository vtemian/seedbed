import SeedbedTypeScript.Funs
import Spec.TypeScript.Full.NumberKey
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.number_key

open Spec.TypeScript Spec.TypeScript.Full

def kept (src : Slice U8) (i stop : Nat) : List Nat :=
  (((src.val.map (·.val)).take stop).drop i).filter (· != 95)

theorem kept_done {src : Slice U8} {i stop : Nat} (h : stop ≤ i) : kept src i stop = [] := by
  rw [kept, List.drop_eq_nil_of_le (Nat.le_trans (List.length_take_le ..) h), List.filter_nil]

theorem kept_step {src : Slice U8} {i stop : Nat} (lt : i < stop) (within : stop ≤ src.val.length)
    {x : U8} (hx : x = src.val[i]'(Nat.lt_of_lt_of_le lt within)) :
    kept src i stop = if x.val = 95 then kept src (i + 1) stop
      else x.val :: kept src (i + 1) stop := by
  have inside : i < ((src.val.map (·.val)).take stop).length := by
    rw [List.length_take, List.length_map]
    exact Nat.lt_min.mpr ⟨lt, Nat.lt_of_lt_of_le lt within⟩
  rw [kept, List.drop_eq_getElem_cons inside, List.getElem_take, List.getElem_map, ← hx,
    List.filter_cons]
  by_cases bar : x.val = 95
  · rw [ite_eq_left bar, ite_eq_right (by rw [bar]; decide)]
    rfl
  · rw [ite_eq_right bar, ite_eq_left (bne_iff_ne.mpr bar)]
    rfl

theorem kept_length (src : Slice U8) (i stop : Nat) : (kept src i stop).length ≤ stop - i := by
  refine Nat.le_trans (List.length_filter_le ..) ?_
  rw [List.length_drop]
  exact Nat.sub_le_sub_right (List.length_take_le ..) i

theorem read_spec {src : Slice U8} {i : Usize} (h : i.val < src.val.length) :
    Slice.index_usize src i ⦃ x => x = src.val[i.val] ⦄ := by
  step as ⟨x, hx⟩
  exact hx

theorem next_spec {src : Slice U8} {i : Usize} (h : i.val < src.val.length) :
    (i + 1#usize) ⦃ r => r.val = i.val + 1 ⦄ := by
  step as ⟨r, hr⟩
  exact hr

def value (c : Nat) : Nat := (hexDigit c).getD 0

theorem value_lt (c : Nat) : value c < 16 := by
  unfold value
  cases h : hexDigit c with
  | none => decide
  | some d => exact hexDigit_lt h

theorem value_zero : ∀ v : BitVec 8, value v.toNat = 0 ∨ v = 49#8 ∨ v = 50#8 ∨ v = 51#8 ∨ v = 52#8 ∨ v = 53#8 ∨ v = 54#8 ∨
    v = 55#8 ∨ v = 56#8 ∨ v = 57#8 ∨ v = 97#8 ∨ v = 65#8 ∨ v = 98#8 ∨
    v = 66#8 ∨ v = 99#8 ∨ v = 67#8 ∨ v = 100#8 ∨ v = 68#8 ∨ v = 101#8 ∨
    v = 69#8 ∨ v = 102#8 ∨ v = 70#8 := by
  decide +kernel

theorem digit_spec (b : U8) :
    digit b ⦃ r => 0 ≤ r.val ∧ r.val.toNat = value b.val ∧ r.val < 16 ⦄ := by
  unfold digit
  split <;> (try exact (WP.spec_ok _).mpr ⟨by decide, by decide +kernel, by decide⟩)
  rw [WP.spec_ok]
  refine ⟨by decide, ?_, by decide⟩
  cases b with
  | mk v =>
    rcases value_zero v with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact h.symm
    all_goals
      subst h
      contradiction

theorem usize_small (i : Usize) : (i.val : Int) ≤ 18446744073709551615 := by
  have a : i.val ≤ Usize.max := by scalar_tac
  rcases Usize.bounds_eq with h | h <;> rw [h] at a <;> scalar_tac

theorem written_loop_spec (src : Slice U8) (stop : Usize) (within : stop.val ≤ src.val.length)
    (fuel : Nat) : ∀ (count : I128) (i : Usize), stop.val - i.val ≤ fuel → 0 ≤ count.val →
      count.val ≤ i.val → written_loop src stop count i ⦃ r =>
        r.val = count.val + (kept src i.val stop.val).length ⦄ := by
  induction fuel with
  | zero =>
    intro count i left _ _
    rw [written_loop.eq_def, ite_eq_right (by scalar_tac), WP.spec_ok, kept_done (by scalar_tac)]
    exact (Int.add_zero _).symm
  | succ fuel ih =>
    intro count i left low high
    rw [written_loop.eq_def]
    by_cases more : i < stop
    · rw [ite_eq_left more]
      have lt : i.val < stop.val := more
      have inside := Nat.lt_of_lt_of_le lt within
      apply WP.spec_bind (read_spec inside)
      intro x hx
      rw [kept_step lt within hx]
      have grow : (if (x != 95#u8) = true then count + 1#i128 else ok count) ⦃ r =>
          r.val = count.val + if x.val = 95 then 0 else 1 ⦄ := by
        clear ih hx
        have wide := usize_small i
        by_cases bar : x = 95#u8
        · rw [bar]
          exact (WP.spec_ok _).mpr (Int.add_zero _).symm
        · rw [ite_eq_left (bne_iff_ne.mpr bar), ite_eq_right (by scalar_tac)]
          step as ⟨r, hr⟩
          exact hr
      apply WP.spec_bind grow
      intro count1 hc
      apply WP.spec_bind (next_spec inside)
      intro j hj
      apply WP.spec_mono (ih count1 j (by clear hx; scalar_tac) (by
        rw [hc]
        split <;> scalar_tac) (by
        rw [hc]
        split <;> scalar_tac))
      intro r hr
      rw [hr, hc, hj]
      split
      · rw [Int.add_zero]
      · rw [List.length_cons]
        clear hr hx hc
        scalar_tac
    · rw [ite_eq_right more, WP.spec_ok, kept_done (by scalar_tac)]
      exact (Int.add_zero _).symm

theorem first_digit_loop_spec (src : Slice U8) (stop : Usize)
    (within : stop.val ≤ src.val.length) (fuel : Nat) :
    ∀ i : Usize, stop.val - i.val ≤ fuel → i.val ≤ stop.val →
      first_digit_loop src stop i ⦃ r => r.val ≤ stop.val ∧
        kept src r.val stop.val = kept src i.val stop.val ∧
        ∀ h : r.val < stop.val, (src.val[r.val]'(Nat.lt_of_lt_of_le h within)).val ≠ 95 ⦄ := by
  induction fuel with
  | zero =>
    intro i left le
    rw [first_digit_loop.eq_def, ite_eq_right (by scalar_tac), WP.spec_ok]
    exact ⟨le, rfl, fun h => absurd h (by scalar_tac)⟩
  | succ fuel ih =>
    intro i left le
    rw [first_digit_loop.eq_def]
    by_cases more : i < stop
    · rw [ite_eq_left more]
      have lt : i.val < stop.val := more
      have inside := Nat.lt_of_lt_of_le lt within
      apply WP.spec_bind (read_spec inside)
      intro x hx
      by_cases bar : x = 95#u8
      · rw [ite_eq_left bar]
        apply WP.spec_bind (next_spec inside)
        intro j hj
        apply WP.spec_mono (ih j (by clear hx; scalar_tac) (by clear hx; scalar_tac))
        rintro r ⟨a, b, c⟩
        refine ⟨a, ?_, c⟩
        rw [b, hj, kept_step lt within hx, bar]
        rfl
      · rw [ite_eq_right bar, WP.spec_ok]
        refine ⟨le, rfl, fun _ eq => bar ?_⟩
        rw [← hx] at eq
        clear hx
        scalar_tac
    · rw [ite_eq_right more, WP.spec_ok]
      exact ⟨le, rfl, fun h => absurd h more⟩

theorem magnitude_step {v b d r : Int} (v0 : 0 ≤ v) (vb : v ≤ b) (d0 : 0 ≤ d)
    (h : r = if v * 10 + d > b then b else v * 10 + d) :
    0 ≤ r ∧ r ≤ b ∧ r.toNat = min b.toNat (v.toNat * 10 + d.toNat) := by
  rw [h]
  split <;> refine ⟨?_, ?_, ?_⟩ <;> scalar_tac

theorem magnitude_loop_spec (src : Slice U8) (stop : Usize) (bound : I128)
    (within : stop.val ≤ src.val.length) (cap : bound.val < 1329227995784915872903807060280344576)
    (fuel : Nat) : ∀ (v : I128) (i : Usize), stop.val - i.val ≤ fuel → 0 ≤ v.val →
      v.val ≤ bound.val → magnitude_loop src stop bound v i ⦃ r => 0 ≤ r.val ∧
        r.val ≤ bound.val ∧ r.val.toNat = (kept src i.val stop.val).foldl
          (fun n d => min bound.val.toNat (n * 10 + (hexDigit d).getD 0)) v.val.toNat ⦄ := by
  induction fuel with
  | zero =>
    intro v i left low high
    rw [magnitude_loop.eq_def, ite_eq_right (by scalar_tac), WP.spec_ok,
      kept_done (by scalar_tac)]
    exact ⟨low, high, rfl⟩
  | succ fuel ih =>
    intro v i left low high
    rw [magnitude_loop.eq_def]
    by_cases more : i < stop
    · rw [ite_eq_left more]
      have lt : i.val < stop.val := more
      have inside := Nat.lt_of_lt_of_le lt within
      apply WP.spec_bind (read_spec inside)
      intro x hx
      rw [kept_step lt within hx]
      have grow : (if (x != 95#u8) = true then do
            let i3 ← v * 10#i128
            let i4 ← digit x
            let value2 ← i3 + i4
            if value2 > bound then ok bound else ok value2
          else ok v) ⦃ r => 0 ≤ r.val ∧ r.val ≤ bound.val ∧ r.val.toNat = if x.val = 95 then v.val.toNat
            else min bound.val.toNat (v.val.toNat * 10 + (hexDigit x.val).getD 0) ⦄ := by
        clear ih hx
        by_cases bar : x = 95#u8
        · rw [bar]
          exact (WP.spec_ok _).mpr ⟨low, high, rfl⟩
        · rw [ite_eq_left (bne_iff_ne.mpr bar), ite_eq_right (by scalar_tac)]
          step as ⟨tens, ht⟩
          apply WP.spec_bind (digit_spec x)
          rintro d ⟨d0, hd, d1⟩
          step as ⟨sum, hs⟩
          change _ = value x.val at hd
          have key := magnitude_step (r := if sum > bound then bound.val else sum.val) low high d0
            (by
              have e : sum.val = v.val * 10 + d.val := by rw [hs, ht]
              rw [← e]
              rfl)
          rw [hd] at key
          by_cases over : sum > bound
          · rw [ite_eq_left over] at key ⊢
            exact (WP.spec_ok _).mpr key
          · rw [ite_eq_right over] at key ⊢
            exact (WP.spec_ok _).mpr key
      apply WP.spec_bind grow
      rintro v1 ⟨a, b, c⟩
      apply WP.spec_bind (next_spec inside)
      intro j hj
      apply WP.spec_mono (ih v1 j (by clear hx c; scalar_tac) a b)
      rintro r ⟨d, e, f⟩
      refine ⟨d, e, ?_⟩
      rw [f, c, hj]
      split
      · rfl
      · rw [List.foldl_cons]
    · rw [ite_eq_right more, WP.spec_ok, kept_done (by scalar_tac)]
      exact ⟨low, high, rfl⟩

theorem magnitude_spec {src : Slice U8} {span : text.Span} {bound : I128}
    (within : span.stop.val ≤ src.val.length) (low : 0 ≤ bound.val)
    (cap : bound.val < 1329227995784915872903807060280344576) :
    magnitude src span bound ⦃ r => r.val = Int.ofNat (NumberKey.readDigits 10 bound.val.toNat
      (kept src span.start.val span.stop.val)) ∧ r.val ≤ bound.val ⦄ := by
  apply WP.spec_mono (magnitude_loop_spec src span.stop bound within cap _ 0#i128 span.start
    (Nat.le_refl _) (Int.le_refl 0) low)
  rintro r ⟨a, b, c⟩
  refine ⟨?_, b⟩
  rw [← Int.toNat_of_nonneg a, c]
  rfl

theorem signed_other {bound c : Nat} {rest : List Nat} (a : c ≠ 45) (b : c ≠ 43) :
    NumberKey.signedExponent bound (c :: rest) =
      Int.ofNat (NumberKey.readDigits 10 bound (c :: rest)) := by
  unfold NumberKey.signedExponent
  split
  · rename_i h
    exact absurd (List.cons.inj h).1 a
  · rename_i h
    exact absurd (List.cons.inj h).1 b
  · rfl

theorem exponent_spec {src : Slice U8} {span : text.Span} {bound : I128}
    (order : span.start.val ≤ span.stop.val) (within : span.stop.val ≤ src.val.length)
    (low : 0 ≤ bound.val) (cap : bound.val < 1329227995784915872903807060280344576) :
    exponent src span bound ⦃ r => r.val = NumberKey.signedExponent bound.val.toNat
      (kept src span.start.val span.stop.val) ∧ -bound.val ≤ r.val ∧ r.val ≤ bound.val ⦄ := by
  rw [exponent]
  apply WP.spec_bind (first_digit_loop_spec src span.stop within _ span.start (Nat.le_refl _) order)
  rintro i ⟨le, same, plain⟩
  rw [← same]
  by_cases more : i < span.stop
  · rw [ite_eq_left more]
    have lt : i.val < span.stop.val := more
    have inside := Nat.lt_of_lt_of_le lt within
    apply WP.spec_bind (next_spec inside)
    intro j hj
    apply WP.spec_bind (read_spec inside)
    intro x hx
    have other := plain lt
    rw [← hx] at other
    rw [kept_step lt within hx, ite_eq_right other]
    have rest := magnitude_spec (src := src) (span := { span with start := j }) (bound := bound)
      within low cap
    have all := magnitude_spec (src := src) (span := { span with start := i }) (bound := bound)
      within low cap
    dsimp only at rest all
    rw [hj] at rest
    rw [kept_step lt within hx, ite_eq_right other] at all
    clear hx same plain
    by_cases minus : x = 45#u8
    · rw [ite_eq_left minus]
      apply WP.spec_bind rest
      rintro m ⟨a, b⟩
      have m0 : 0 ≤ m.val := by rw [a]; exact Int.natCast_nonneg _
      have neg : (-. m) ⦃ r => r.val = -m.val ⦄ := by
        clear a rest all
        step as ⟨r, hr⟩
        exact hr
      apply WP.spec_mono neg
      intro r hr
      rw [hr, minus]
      refine ⟨by rw [a]; rfl, Int.neg_le_neg b, ?_⟩
      clear a rest all
      scalar_tac
    · rw [ite_eq_right minus]
      by_cases plus : x = 43#u8
      · rw [ite_eq_left plus, plus]
        apply WP.spec_mono rest
        rintro r ⟨a, b⟩
        have r0 : 0 ≤ r.val := by rw [a]; exact Int.natCast_nonneg _
        exact ⟨a, by clear a rest all; scalar_tac, b⟩
      · rw [ite_eq_right plus, signed_other (by clear rest all; scalar_tac)
          (by clear rest all; scalar_tac)]
        apply WP.spec_mono all
        rintro r ⟨a, b⟩
        have r0 : 0 ≤ r.val := by rw [a]; exact Int.natCast_nonneg _
        exact ⟨a, by clear a rest all; scalar_tac, b⟩
  · rw [ite_eq_right more]
    have all := magnitude_spec (src := src) (span := { span with start := i }) (bound := bound)
      within low cap
    dsimp only at all
    rw [kept_done (Nat.not_lt.mp more)] at all ⊢
    apply WP.spec_mono all
    rintro r ⟨a, b⟩
    have r0 : 0 ≤ r.val := by rw [a]; exact Int.natCast_nonneg _
    exact ⟨a, by clear a all; scalar_tac, b⟩

end seedbed_typescript.check.number_key
