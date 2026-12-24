import SeedbedTypeScript.Funs
import Spec.TypeScript.Full.NumberKey
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.number_key.render

open Spec.TypeScript.Full

abbrev codes (xs : List U8) : List Nat := xs.map (·.val)

theorem text_one {n : Nat} (h : n < 10) : NumberKey.decimalText n = [48 + n] := by
  unfold NumberKey.decimalText
  rw [Nat.toString_eq_repr, Nat.toList_repr, Nat.toDigits_of_lt_base h, List.map_singleton,
    Nat.toNat_digitChar_of_lt_ten h]

theorem text_more {n : Nat} (h : 10 ≤ n) :
    NumberKey.decimalText n = NumberKey.decimalText (n / 10) ++ [48 + n % 10] := by
  unfold NumberKey.decimalText
  rw [Nat.toString_eq_repr, Nat.toString_eq_repr, Nat.toList_repr, Nat.toList_repr,
    Nat.toDigits_of_base_le (by decide) h, List.map_append, List.map_singleton,
    Nat.toNat_digitChar_of_lt_ten (Nat.mod_lt n (by decide))]

theorem digit_spec {v : I128} (low : 0 ≤ v.val) (high : v.val < 10) :
    digit v ⦃ r => r.val = 48 + v.val.toNat ⦄ := by
  have cases_ : v = 0#i128 ∨ v = 1#i128 ∨ v = 2#i128 ∨ v = 3#i128 ∨ v = 4#i128 ∨ v = 5#i128 ∨
      v = 6#i128 ∨ v = 7#i128 ∨ v = 8#i128 ∨ v = 9#i128 := by scalar_tac
  rcases cases_ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact (WP.spec_ok _).mpr rfl

theorem codes_push {xs : List U8} {x : U8} : codes (xs ++ [x]) = codes xs ++ [x.val] :=
  List.map_append

theorem digits_loop_spec (fuel : Nat) :
    ∀ (reversed : alloc.vec.Vec U8) (count n : I128), 0 ≤ n.val → n.val.toNat < 10 ^ (fuel + 1) →
      count.val = 1 + reversed.val.length → reversed.val.length + fuel ≤ 40 →
      digits_loop reversed count n ⦃ r => 0 ≤ r.2.2.val ∧ r.2.2.val < 10 ∧
        r.2.1.val = 1 + r.1.val.length ∧ r.1.val.length ≤ 40 ∧
        codes r.1.val ++ (NumberKey.decimalText r.2.2.val.toNat).reverse =
          codes reversed.val ++ (NumberKey.decimalText n.val.toNat).reverse ⦄ := by
  induction fuel with
  | zero =>
    intro reversed count n low high hc size
    rw [digits_loop.eq_def, ite_eq_right (by scalar_tac), WP.spec_ok]
    exact ⟨low, by scalar_tac, hc, size, rfl⟩
  | succ fuel ih =>
    intro reversed count n low high hc size
    rw [digits_loop.eq_def]
    by_cases more : n ≥ 10#i128
    · rw [ite_eq_left more]
      have ten : 10 ≤ n.val := by scalar_tac
      step as ⟨i, hi⟩
      have hi1 : i.val = n.val % 10 := by
        rw [hi]
        exact Int.tmod_eq_emod_of_nonneg low
      apply WP.spec_bind (digit_spec (v := i) (by rw [hi1]; exact Int.emod_nonneg _ (by decide))
        (by rw [hi1]; exact Int.emod_lt_of_pos _ (by decide)))
      intro d hd
      have room : reversed.val.length < Usize.max := by scalar_tac
      step as ⟨reversed1, hr⟩
      step as ⟨n1, hn⟩
      have hn1 : n1.val = n.val / 10 := by
        rw [hn]
        exact Int.tdiv_eq_ediv_of_nonneg low
      step as ⟨count1, hc1⟩
      have nat : n1.val.toNat = n.val.toNat / 10 := by
        clear hi hi1 hd hr hn
        scalar_tac
      have rest : i.val.toNat = n.val.toNat % 10 := by
        rw [hi1]
        exact Int.toNat_emod low (by decide)
      have length : reversed1.val.length = reversed.val.length + 1 := by
        rw [hr, List.length_append]
        rfl
      apply WP.spec_mono (ih reversed1 count1 n1 (by rw [hn1]; exact Int.ediv_nonneg low (by decide))
        (by
          rw [nat]
          exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← Nat.pow_succ]; exact high))
        (by rw [hc1, hc, length]; scalar_tac) (by rw [length]; scalar_tac))
      rintro r ⟨a, b, c, d1, e⟩
      refine ⟨a, b, c, d1, ?_⟩
      rw [e, hr, codes_push, hd, nat, rest, text_more (n := n.val.toNat) (by scalar_tac),
        List.reverse_append, List.append_assoc]
      rfl
    · rw [ite_eq_right more, WP.spec_ok]
      exact ⟨low, by scalar_tac, hc, by scalar_tac, rfl⟩

theorem digits_spec {n : I128} (low : 0 ≤ n.val) (high : n.val.toNat ≤ 2 ^ 61) :
    digits n ⦃ r => codes r.reversed.val = (NumberKey.decimalText n.val.toNat).reverse ∧
      r.count.val = (NumberKey.decimalText n.val.toNat).length ∧
      (NumberKey.decimalText n.val.toNat).length ≤ 41 ⦄ := by
  rw [digits]
  apply WP.spec_bind (digits_loop_spec 40 (alloc.vec.Vec.new U8) 1#i128 n low
    (Nat.lt_of_le_of_lt high (by decide)) rfl (by decide))
  rintro ⟨reversed, count, last⟩ ⟨a, b, c, d, e⟩
  dsimp only at a b c d e ⊢
  apply WP.spec_bind (digit_spec a b)
  intro x hx
  have room : reversed.val.length < Usize.max := by scalar_tac
  step as ⟨reversed1, hr⟩
  have same : codes reversed1.val = (NumberKey.decimalText n.val.toNat).reverse := by
    rw [hr, codes_push, hx]
    rw [text_one (by scalar_tac)] at e
    exact e
  have length := congrArg List.length same
  rw [List.length_map, List.length_reverse, hr, List.length_append] at length
  have length1 : reversed.val.length + 1 = (NumberKey.decimalText n.val.toNat).length := length
  exact ⟨same, by rw [c, ← length1]; scalar_tac, by rw [← length1]; scalar_tac⟩

theorem trailing_loop_spec (reversed : Slice U8) (fuel : Nat) (i : Usize)
    (left : reversed.val.length - i.val ≤ fuel) (within : i.val ≤ reversed.val.length) :
    trailing_loop reversed i ⦃ r => r.val ≤ reversed.val.length ∧
      (codes reversed.val).drop r.val =
        ((codes reversed.val).drop i.val).dropWhile (· == 48) ⦄ := by
  induction fuel generalizing i with
  | zero =>
    have done_ : i.val = reversed.val.length := by scalar_tac
    rw [trailing_loop.eq_def]
    dsimp only
    rw [ite_eq_right (by scalar_tac), WP.spec_ok]
    refine ⟨within, ?_⟩
    rw [done_, List.drop_eq_nil_of_le (by rw [List.length_map])]
    rfl
  | succ fuel ih =>
    rw [trailing_loop.eq_def]
    dsimp only
    by_cases lt : i < Slice.len reversed
    · rw [ite_eq_left lt]
      have inside : i.val < reversed.val.length := by scalar_tac
      step as ⟨x, hx⟩
      have split : (codes reversed.val).drop i.val =
          x.val :: (codes reversed.val).drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons (by rw [List.length_map]; exact inside), List.getElem_map, hx]
      rw [split]
      by_cases zero : x = 48#u8
      · rw [ite_eq_left zero]
        step as ⟨j, hj⟩
        apply WP.spec_mono (ih j (by scalar_tac) (by scalar_tac))
        rintro r ⟨a, b⟩
        refine ⟨a, ?_⟩
        rw [b, hj, List.dropWhile_cons, zero]
        rfl
      · rw [ite_eq_right zero, WP.spec_ok]
        have other : (x.val == 48) = false :=
          beq_eq_false_iff_ne.mpr fun eq => zero (by scalar_tac)
        rw [List.dropWhile_cons, other]
        exact ⟨within, split⟩
    · rw [ite_eq_right lt, WP.spec_ok]
      refine ⟨within, ?_⟩
      rw [List.drop_eq_nil_of_le (by rw [List.length_map]; scalar_tac)]
      rfl

def mark (left : Int) (xs : List Nat) : List Nat :=
  if 0 ≤ left ∧ left < xs.length then xs.take left.toNat ++ [46] ++ xs.drop left.toNat else xs

theorem mark_minus {left : Int} (h : left < 0) (xs : List Nat) : mark left xs = xs := by
  rw [mark, ite_eq_right fun both => absurd both.1 (Int.not_le.mpr h)]

theorem mark_cons (left : Int) (x : Nat) (xs : List Nat) :
    mark left (x :: xs) = (if left = 0 then [46] else []) ++ [x] ++ mark (left - 1) xs := by
  by_cases zero : left = 0
  · rw [zero, mark_minus (left := 0 - 1) (by decide), ite_eq_left rfl, mark,
      ite_eq_left ⟨Int.le_refl 0, by rw [List.length_cons]; scalar_tac⟩]
    rfl
  · rw [ite_eq_right zero, mark, mark, List.length_cons]
    by_cases both : 0 ≤ left ∧ left < (xs.length + 1 : Nat)
    · obtain ⟨n, hn⟩ : ∃ n : Nat, left = (n + 1 : Nat) :=
        ⟨left.toNat - 1, by have := both.1; scalar_tac⟩
      rw [ite_eq_left both, ite_eq_left (by rw [hn] at both ⊢; constructor <;> scalar_tac), hn]
      have back : ((n + 1 : Nat) : Int) - 1 = n := by scalar_tac
      rw [back]
      rfl
    · rw [ite_eq_right both, ite_eq_right (by
        intro other
        exact both ⟨by scalar_tac, by scalar_tac⟩)]
      rfl

def shownTail (xs : List Nat) (low i : Nat) : List Nat := ((xs.take i).drop low).reverse

theorem shown_step {xs : List Nat} {low i : Nat} (h : i < xs.length) (le : low ≤ i) :
    shownTail xs low (i + 1) = xs[i] :: shownTail xs low i := by
  unfold shownTail
  rw [List.take_succ_eq_append_getElem h, List.drop_append_of_le_length (by
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt h)]
    exact le), List.reverse_append]
  rfl

theorem pointed_loop_spec (reversed : Slice U8) (low : Usize) (fuel : Nat) :
    ∀ (out : alloc.vec.Vec U8) (left : I128) (i : Usize), i.val ≤ fuel + low.val →
      low.val ≤ i.val → i.val ≤ reversed.val.length → out.val.length + 2 * i.val ≤ 1000 →
      left.val ≤ 1000 → -1000 ≤ left.val - i.val →
      pointed_loop reversed low out left i ⦃ r =>
        codes r.1.val = codes out.val ++ mark left.val (shownTail (codes reversed.val) low.val i.val) ∧
        r.2.val = left.val - (i.val - low.val : Nat) ⦄ := by
  have stop : ∀ (out : alloc.vec.Vec U8) (left : I128) (i : Usize), i.val = low.val →
      codes out.val = codes out.val ++
        mark left.val (shownTail (codes reversed.val) low.val i.val) ∧
        left.val = left.val - (i.val - low.val : Nat) := by
    intro out left i eq
    have none : shownTail (codes reversed.val) low.val i.val = [] := by
      unfold shownTail
      rw [eq, List.drop_eq_nil_of_le (List.length_take_le ..)]
      rfl
    have empty : mark left.val [] = [] := by
      rw [mark, ite_eq_right fun both => absurd (Int.lt_of_le_of_lt both.1 both.2) (by decide)]
    rw [none, empty, List.append_nil, eq, Nat.sub_self]
    exact ⟨rfl, (Int.sub_zero _).symm⟩
  induction fuel with
  | zero =>
    intro out left i le ge _ _ _ _
    rw [pointed_loop.eq_def, ite_eq_right (by scalar_tac), WP.spec_ok]
    exact stop out left i (by scalar_tac)
  | succ fuel ih =>
    intro out left i le ge within room high low_
    rw [pointed_loop.eq_def]
    by_cases more : i > low
    · rw [ite_eq_left more]
      have first : (if left = 0#i128 then alloc.vec.Vec.push out 46#u8 else ok out) ⦃ r =>
          codes r.val = codes out.val ++ (if left.val = 0 then [46] else []) ∧
          r.val.length ≤ out.val.length + 1 ⦄ := by
        by_cases zero : left = 0#i128
        · rw [ite_eq_left zero]
          have cap : out.val.length < Usize.max := by scalar_tac
          step as ⟨r, hr⟩
          rw [hr, codes_push, zero]
          exact ⟨rfl, by rw [List.length_append]; exact Nat.le_refl _⟩
        · rw [ite_eq_right zero, WP.spec_ok, ite_eq_right (by scalar_tac), List.append_nil]
          exact ⟨rfl, Nat.le_succ _⟩
      apply WP.spec_bind first
      rintro out1 ⟨h1, l1⟩
      have bounds : ∀ a : Nat, i.val = a + 1 → a ≤ fuel + low.val ∧ low.val ≤ a ∧
          a < reversed.val.length ∧ out1.val.length + 1 + 2 * a ≤ 1000 ∧
          -1000 ≤ left.val - 1 - a ∧
          left.val - 1 - (a - low.val : Nat) = left.val - (a + 1 - low.val : Nat) := by
        intro a eq
        clear h1 ih stop first
        rw [eq] at le ge within room low_
        have some_ : low.val < a + 1 := by rw [← eq]; exact more
        clear eq more
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> scalar_tac
      have cap : out1.val.length < Usize.max := by
        clear h1 ih stop first bounds
        scalar_tac
      have down : left.val - 1 ≥ -1001 := by
        clear h1 ih stop first bounds
        scalar_tac
      have pred : (i - 1#usize) ⦃ r => i.val = r.val + 1 ⦄ := by
        clear h1 ih stop first bounds
        step as ⟨r, hr⟩
        scalar_tac
      clear first room low_
      apply WP.spec_bind pred
      intro i1 back
      obtain ⟨b1, b2, inside, b4, b5, b6⟩ := bounds i1.val back
      clear bounds
      have look : Slice.index_usize reversed i1 ⦃ r => r = reversed.val[i1.val] ⦄ := by
        clear h1 ih stop
        step as ⟨x, hx⟩
        exact hx
      apply WP.spec_bind look
      intro x hx
      have add : alloc.vec.Vec.push out1 x ⦃ r => r.val = out1.val ++ [x] ⦄ := by
        clear h1 ih stop
        step as ⟨r, hr⟩
        exact hr
      apply WP.spec_bind add
      intro out2 h2
      have less_ : (left - 1#i128) ⦃ r => r.val = left.val - 1 ⦄ := by
        clear h1 ih stop h2
        step as ⟨r, hr⟩
        exact hr
      apply WP.spec_bind less_
      intro left1 hl
      have length : out2.val.length = out1.val.length + 1 := by
        rw [h2, List.length_append]
        rfl
      apply WP.spec_mono (ih out2 left1 i1 b1 b2 (Nat.le_of_lt inside) (by rw [length]; exact b4)
        (by rw [hl]; exact Int.le_trans (Int.sub_le_self _ (by decide)) high) (by rw [hl]; exact b5))
      rintro r ⟨a, b⟩
      constructor
      · rw [a, h2, codes_push, h1, back, shown_step (by rw [List.length_map]; exact inside) b2,
          mark_cons, hl, List.getElem_map, hx]
        simp only [List.append_assoc]
      · rw [b, hl, back]
        exact b6
    · rw [ite_eq_right more, WP.spec_ok]
      exact stop out left i (by scalar_tac)

theorem zeros_loop_spec (n : Nat) :
    ∀ (out : alloc.vec.Vec U8) (left : I128), left.val.toNat = n → out.val.length + n ≤ 1000 →
      zeros_loop out left ⦃ r => codes r.val = codes out.val ++ List.replicate n 48 ⦄ := by
  induction n with
  | zero =>
    intro out left hl _
    rw [zeros_loop.eq_def, ite_eq_right (by scalar_tac), WP.spec_ok]
    exact (List.append_nil _).symm
  | succ n ih =>
    intro out left hl room
    rw [zeros_loop.eq_def, ite_eq_left (by scalar_tac)]
    have cap : out.val.length < Usize.max := by scalar_tac
    step as ⟨out1, h1⟩
    step as ⟨left1, h2⟩
    apply WP.spec_mono (ih out1 left1 (by scalar_tac) (by
      rw [h1, List.length_append]
      change out.val.length + 1 + n ≤ 1000
      scalar_tac))
    intro r hr
    rw [hr, h1, codes_push, List.append_assoc, List.replicate_succ]
    rfl

theorem mark_length (left : Int) (xs : List Nat) : (mark left xs).length ≤ xs.length + 1 := by
  rw [mark]
  split
  · rw [List.length_append, List.length_append, List.length_take, List.length_drop]
    change min _ _ + 1 + _ ≤ _
    scalar_tac
  · exact Nat.le_succ _

theorem pointed_spec {out : alloc.vec.Vec U8} {reversed : Slice U8} {low : Usize} {left : I128}
    {shown : List Nat} (same : ((codes reversed.val).drop low.val).reverse = shown)
    (within : low.val ≤ reversed.val.length) (size : reversed.val.length ≤ 41)
    (room : out.val.length ≤ 500) (high : left.val ≤ 900) (below : -900 ≤ left.val) :
    pointed out reversed low left ⦃ r => codes r.1.val = codes out.val ++ mark left.val shown ∧
      r.2.val = left.val - shown.length ⦄ := by
  rw [pointed]
  have len : (Slice.len reversed).val = reversed.val.length := Slice.len_val reversed
  apply WP.spec_mono (pointed_loop_spec reversed low (Slice.len reversed).val out left
    (Slice.len reversed) (Nat.le_add_right _ _) (by rw [len]; exact within) (Nat.le_of_eq len)
    (by rw [len]; scalar_tac) (by scalar_tac) (by rw [len]; scalar_tac))
  rintro r ⟨a, b⟩
  have all : shownTail (codes reversed.val) low.val (Slice.len reversed).val = shown := by
    rw [shownTail, len, List.take_of_length_le (by rw [List.length_map]), same]
  have length : shown.length = reversed.val.length - low.val := by
    rw [← same, List.length_reverse, List.length_drop, List.length_map]
  rw [all] at a
  rw [len] at b
  exact ⟨a, by rw [b, length]⟩

theorem deref_val (v : alloc.vec.Vec U8) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem exponent_spec {out : alloc.vec.Vec U8} {power : I128} (room : out.val.length ≤ 400)
    (low : -900 ≤ power.val) (high : power.val ≤ 900) :
    exponent out power ⦃ r => codes r.val = codes out.val ++
      ([101, if power.val < 0 then 45 else 43] ++ NumberKey.decimalText power.val.natAbs) ⦄ := by
  rw [exponent]
  have cap : out.val.length < Usize.max := by scalar_tac
  step as ⟨out1, h1⟩
  have cap1 : out1.val.length < Usize.max := by
    rw [h1, List.length_append]
    change out.val.length + 1 < Usize.max
    scalar_tac
  have sign : (if power < 0#i128 then do
        let out3 ← alloc.vec.Vec.push out1 45#u8
        let size1 ← -. power
        ok (out3, size1)
      else do
        let out3 ← alloc.vec.Vec.push out1 43#u8
        ok (out3, power)) ⦃ r => codes r.1.val =
          codes out.val ++ [101, if power.val < 0 then 45 else 43] ∧
          r.2.val = power.val.natAbs ∧ r.1.val.length = out.val.length + 2 ⦄ := by
    by_cases neg : power < 0#i128
    · rw [ite_eq_left neg, ite_eq_left (by clear h1; scalar_tac)]
      step as ⟨out3, h3⟩
      step as ⟨size, hs⟩
      refine ⟨?_, by clear h1 h3; scalar_tac, by rw [h3, h1]; simp⟩
      rw [h3, codes_push, h1, codes_push, List.append_assoc]
      rfl
    · rw [ite_eq_right neg, ite_eq_right (by clear h1; scalar_tac)]
      step as ⟨out3, h3⟩
      refine ⟨?_, by clear h1 h3; scalar_tac, by rw [h3, h1]; simp⟩
      rw [h3, codes_push, h1, codes_push, List.append_assoc]
      rfl
  apply WP.spec_bind sign
  rintro ⟨out2, size⟩ ⟨a, b, c⟩
  dsimp only at a b c ⊢
  have nat : size.val.toNat = power.val.natAbs := by rw [b]; rfl
  apply WP.spec_bind (digits_spec (n := size) (by rw [b]; exact Int.natCast_nonneg _) (by
    rw [nat]
    exact Nat.le_trans (m := 900) (by clear a b c nat sign h1; scalar_tac) (by decide)))
  rintro written ⟨same, _, count⟩
  rw [nat] at same count
  have length := congrArg List.length same
  rw [List.length_map, List.length_reverse] at length
  apply WP.spec_bind (pointed_spec (reversed := alloc.vec.Vec.deref written.reversed)
    (shown := NumberKey.decimalText power.val.natAbs) (low := 0#usize) (left := (-1)#i128)
    (by
      rw [deref_val, same]
      exact List.reverse_reverse _)
    (Nat.zero_le _) (by rw [deref_val, length]; exact count)
    (by rw [c]; exact Nat.le_trans (Nat.add_le_add_right room 2) (by decide))
    (by decide) (by decide))
  rintro ⟨r, _⟩ ⟨d, _⟩
  dsimp only at d
  change (ok r) ⦃ _ ⦄
  rw [WP.spec_ok, d, a, mark_minus (by decide), List.append_assoc]

theorem mark_one (xs : List Nat) :
    mark 1 xs = if xs.length ≤ 1 then xs else xs.take 1 ++ [46] ++ xs.drop 1 := by
  rw [mark]
  by_cases one : xs.length ≤ 1
  · rw [ite_eq_left one, ite_eq_right (by scalar_tac)]
  · rw [ite_eq_right one, ite_eq_left (by scalar_tac)]
    rfl

theorem render_spec {out : alloc.vec.Vec U8} {number : rounding.Decimal} {n : Nat}
    (room : out.val.length ≤ 100) (low : 0 ≤ number.value.val)
    (high : number.value.val.toNat ≤ 2 ^ 61) (value : number.value.val.toNat = n)
    (s0 : -500 ≤ number.scale.val) (s1 : number.scale.val ≤ 500) :
    render out number ⦃ r => codes r.val =
      codes out.val ++ NumberKey.render n number.scale.val ⦄ := by
  rw [render]
  apply WP.spec_bind (digits_spec low high)
  rintro written ⟨same, count, size⟩
  rw [value] at same count size
  clear value high
  unfold NumberKey.render
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  generalize NumberKey.decimalText n = raw at *
  have length := congrArg List.length same
  rw [List.length_map, List.length_reverse] at length
  have sum : (number.scale + written.count) ⦃ r => r.val = number.scale.val + raw.length ⦄ := by
    have few : (raw.length : Int) ≤ 41 := Int.ofNat_le.mpr size
    have some_ : 0 ≤ (raw.length : Int) := Int.natCast_nonneg _
    rw [← count] at few some_ ⊢
    clear same length count size
    step as ⟨r, hr⟩
    exact hr
  apply WP.spec_bind sum
  intro point hp
  rw [← hp]
  have p0 : -500 ≤ point.val := by rw [hp]; scalar_tac
  have p1 : point.val ≤ 541 := by rw [hp]; scalar_tac
  clear hp count sum s0 s1
  apply WP.spec_bind (trailing_loop_spec (alloc.vec.Vec.deref written.reversed)
    written.reversed.val.length 0#usize (by rw [deref_val]; exact Nat.sub_le _ _) (Nat.zero_le _))
  rintro cut ⟨within, drops⟩
  rw [deref_val, same] at drops
  change _ = (raw.reverse).dropWhile _ at drops
  have tail : ((codes (alloc.vec.Vec.deref written.reversed).val).drop cut.val).reverse =
      (raw.reverse.dropWhile (· == 48)).reverse := by
    rw [deref_val, same, drops]
  have width : (alloc.vec.Vec.deref written.reversed).val.length ≤ 41 := by
    rw [deref_val, length]
    exact size
  have shorter : ((raw.reverse.dropWhile (· == 48)).reverse).length ≤ 41 := by
    rw [← tail, List.length_reverse, List.length_drop, List.length_map]
    exact Nat.le_trans (Nat.sub_le _ _) width
  generalize (raw.reverse.dropWhile (· == 48)).reverse = shown at *
  clear drops same length size
  have scientific : (do
      let (out1, _) ← pointed out (alloc.vec.Vec.deref written.reversed) cut 1#i128
      let i ← point - 1#i128
      exponent out1 i) ⦃ r => codes r.val = codes out.val ++
        ((if shown.length ≤ 1 then shown else shown.take 1 ++ [46] ++ shown.drop 1) ++
          [101, if point.val - 1 < 0 then 45 else 43] ++
          NumberKey.decimalText (point.val - 1).natAbs) ⦄ := by
    apply WP.spec_bind (pointed_spec (left := 1#i128) tail within width (by scalar_tac)
      (by decide) (by decide))
    rintro ⟨out1, _⟩ ⟨a, _⟩
    dsimp only at a ⊢
    have less_ : (point - 1#i128) ⦃ r => r.val = point.val - 1 ⦄ := by
      clear a tail
      step as ⟨r, hr⟩
      exact hr
    apply WP.spec_bind less_
    intro i hi
    have l1 := congrArg List.length a
    rw [List.length_map, List.length_append, List.length_map] at l1
    have l2 := mark_length (1#i128).val shown
    apply WP.spec_mono (exponent_spec (out := out1) (power := i)
      (by rw [l1]; clear a tail; scalar_tac) (by rw [hi]; scalar_tac) (by rw [hi]; scalar_tac))
    intro r hr
    rw [hr, a, hi]
    change codes out.val ++ mark 1 shown ++ _ = _
    rw [mark_one]
    simp only [List.append_assoc]
  have middle : -6 < point.val → (do
      let out1 ← alloc.vec.Vec.push out 48#u8
      let out2 ← alloc.vec.Vec.push out1 46#u8
      let i ← -. point
      let v ← zeros out2 i
      let (out3, _) ← pointed v (alloc.vec.Vec.deref written.reversed) cut (-1)#i128
      ok out3) ⦃ r => codes r.val = codes out.val ++
        ([48, 46] ++ List.replicate (-point.val).toNat 48 ++ shown) ⦄ := by
    intro close
    have cap : out.val.length < Usize.max := by scalar_tac
    clear scientific
    have tail_ := tail
    clear tail
    step as ⟨out1, h1⟩
    have e1 : out1.val.length = out.val.length + 1 := by rw [h1, List.length_append]; rfl
    have cap1 : out1.val.length < Usize.max := by rw [e1]; scalar_tac
    step as ⟨out2, h2⟩
    have e2 : out2.val.length = out.val.length + 2 := by rw [h2, List.length_append, e1]; rfl
    have neg : (-. point) ⦃ r => r.val = -point.val ⦄ := by
      clear h1 h2
      step as ⟨r, hr⟩
      exact hr
    apply WP.spec_bind neg
    intro i hi
    have few : (-point.val).toNat ≤ 6 := by clear h1 h2; scalar_tac
    apply WP.spec_bind (zeros_loop_spec (-point.val).toNat out2 i (by rw [hi]) (by
      rw [e2]
      clear h1 h2
      scalar_tac))
    intro v hv
    have e3 := congrArg List.length hv
    rw [List.length_map, List.length_append, List.length_map, List.length_replicate, e2] at e3
    exact WP.spec_bind (pointed_spec (left := (-1)#i128) tail_ within width
      (by rw [e3]; clear h1 h2 hv tail_; scalar_tac) (by decide) (by decide)) (by
        rintro ⟨r, _⟩ ⟨a, _⟩
        dsimp only at a
        change (ok r) ⦃ _ ⦄
        rw [WP.spec_ok, a, mark_minus (by decide), hv, h2, codes_push, h1, codes_push]
        simp only [List.append_assoc]
        rfl)
  by_cases pos : 0#i128 < point
  · rw [ite_eq_left pos]
    by_cases few : point ≤ 21#i128
    · rw [ite_eq_left few, ite_eq_left (show 0 < point.val ∧ point.val ≤ 21 from ⟨pos, few⟩)]
      clear scientific middle
      apply WP.spec_bind (pointed_spec (left := point) tail within width (by scalar_tac)
        (by clear tail; scalar_tac) (by clear tail; scalar_tac))
      rintro ⟨out1, left⟩ ⟨a, b⟩
      dsimp only at a b
      have l1 := congrArg List.length a
      rw [List.length_map, List.length_append, List.length_map] at l1
      have l2 := mark_length point.val shown
      have e : left.val.toNat = point.val.toNat - shown.length := by
        clear a tail
        scalar_tac
      apply WP.spec_mono (zeros_loop_spec (point.val.toNat - shown.length) out1 left e (by
        rw [l1]
        clear a tail
        scalar_tac))
      intro r hr
      rw [hr, a, mark, List.append_assoc]
      by_cases inside : point.val.toNat < shown.length
      · rw [ite_eq_left inside, ite_eq_left (by clear a tail hr; scalar_tac),
          Nat.sub_eq_zero_of_le (Nat.le_of_lt inside), List.replicate_zero, List.append_nil]
      · rw [ite_eq_right inside, ite_eq_right (by clear a tail hr; scalar_tac)]
    · have off : ¬(0 < point.val ∧ point.val ≤ 21) := fun h => few h.2
      have not_ : ¬(-6 < point.val ∧ point.val ≤ 0) := fun h => Int.not_le.mpr pos h.2
      rw [ite_eq_right few, ite_eq_right off, ite_eq_right not_]
      have over : ¬point ≤ 0#i128 := fun h => Int.not_le.mpr pos h
      by_cases near : (-6)#i128 < point
      · rw [ite_eq_left near, ite_eq_right over]
        exact scientific
      · rw [ite_eq_right near]
        exact scientific
  · rw [ite_eq_right pos, ite_eq_right (fun h : 0 < point.val ∧ point.val ≤ 21 => pos h.1)]
    have under : point ≤ 0#i128 := Int.not_lt.mp pos
    by_cases near : (-6)#i128 < point
    · rw [ite_eq_left near, ite_eq_left under,
        ite_eq_left (show -6 < point.val ∧ point.val ≤ 0 from ⟨near, under⟩)]
      exact middle near
    · rw [ite_eq_right near, ite_eq_right (fun h : -6 < point.val ∧ point.val ≤ 0 => near h.1)]
      exact scientific

end seedbed_typescript.check.number_key.render
