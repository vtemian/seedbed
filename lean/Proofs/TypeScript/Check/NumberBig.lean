import SeedbedTypeScript.Funs
import Spec.TypeScript.Full.NumberKey
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.number_key.big

def radix : Nat := 1152921504606846976

theorem base_val : BASE.val = 1152921504606846976 := by
  unfold BASE
  rfl

def total : List I128 → Nat
  | [] => 0
  | d :: ds => d.val.toNat + radix * total ds

def Digit (d : I128) : Prop := 0 ≤ d.val ∧ d.val < 1152921504606846976

def room : Nat := 200

def top : Nat := radix ^ room

structure Is (b : Big) (n : Nat) : Prop where
  value : total b.limbs.val = n
  digits : ∀ d ∈ b.limbs.val, Digit d
  size : b.limbs.val.length ≤ room

theorem total_append (xs ys : List I128) :
    total (xs ++ ys) = total xs + radix ^ xs.length * total ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [List.cons_append, total, total, ih, List.length_cons, Nat.pow_succ]
    ring

theorem total_lt {xs : List I128} (h : ∀ d ∈ xs, Digit d) : total xs < radix ^ xs.length := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hs := ih (fun d m => h d (List.mem_cons_of_mem _ m))
    rw [total, List.length_cons, Nat.pow_succ]
    have hr : x.val.toNat < radix := by
      unfold radix
      have := hx.1
      have := hx.2
      scalar_tac
    calc x.val.toNat + radix * total xs < radix + radix * total xs := by
          exact Nat.add_lt_add_right hr _
      _ = radix * (total xs + 1) := by ring
      _ ≤ radix * radix ^ xs.length := Nat.mul_le_mul_left _ hs
      _ = radix ^ xs.length * radix := by ring

theorem digit_nat {d : I128} (h : Digit d) : (d.val.toNat : Int) = d.val ∧ d.val.toNat < radix := by
  have low := h.1
  have high := h.2
  unfold radix
  constructor <;> scalar_tac

theorem small_spec (v : I128) (low : 0 ≤ v.val) (high : v.val < 1329227995784915872903807060280344576) :
    small v ⦃ r => Is r v.val.toNat ⦄ := by
  rw [small]
  have base := base_val
  step as ⟨rest, h1⟩
  step as ⟨one, h2⟩
  step as ⟨carry, h3⟩
  step as ⟨two, h4⟩
  rw [base, Int.tmod_eq_emod_of_nonneg low] at h1
  rw [base, Int.tdiv_eq_ediv_of_nonneg low] at h3
  have dr : Digit rest := by
    constructor <;> scalar_tac
  have dc : Digit carry := by
    constructor <;> scalar_tac
  have items : two.val = [rest, carry] := by
    simp_all
  refine ⟨?_, ?_, ?_⟩
  · rw [items]
    simp only [total, Nat.mul_zero, Nat.add_zero]
    unfold radix
    scalar_tac
  · rw [items]
    simp [dr, dc]
  · rw [items]
    change 2 ≤ 200
    decide

theorem limb_spec (b : Big) (i : Usize) :
    limb b i ⦃ r => r = (b.limbs.val[i.val]?).getD 0#i128 ⦄ := by
  rw [limb]
  split
  · rename_i lt
    have inside : i.val < b.limbs.val.length := by scalar_tac
    step as ⟨x, h⟩
    rw [h, List.getElem?_eq_getElem inside]
    simp
  · rename_i ge
    have outside : b.limbs.val.length ≤ i.val := by scalar_tac
    rw [WP.spec_ok, List.getElem?_eq_none outside]
    rfl

theorem carry_step {d f c : Int} (d0 : 0 ≤ d) (d1 : d < 1152921504606846976)
    (f0 : 0 ≤ f) (f1 : f < 1152921504606846976) (c1 : c < 1152921504606846976) :
    0 ≤ d * f ∧ d * f + c < 1329227995784915872903807060280344576 := by
  constructor
  · exact Int.mul_nonneg d0 f0
  · have := Int.mul_le_mul (Int.le_sub_one_of_lt d1) (Int.le_sub_one_of_lt f1) f0 (by decide)
    have : d * f ≤ 1329227995784915870597964051066650625 := this
    linarith

theorem scaled_loop_spec (v : alloc.vec.Vec I128) (factor : I128)
    (hv : ∀ d ∈ v.val, Digit d) (hf : Digit factor)
    (fuel : Nat) (limbs : alloc.vec.Vec I128) (carry : I128) (i : Usize)
    (left : v.val.length - i.val ≤ fuel) (within : i.val ≤ v.val.length)
    (digits : ∀ d ∈ limbs.val, Digit d) (hc : Digit carry)
    (size : limbs.val.length = i.val) (n : Nat)
    (sum : total limbs.val + radix ^ i.val *
      (carry.val.toNat + factor.val.toNat * total (v.val.drop i.val)) = n) :
    scaled_loop v factor limbs carry i ⦃ r =>
      (∀ d ∈ r.1.val, Digit d) ∧ Digit r.2 ∧ r.1.val.length = v.val.length ∧
      total r.1.val + radix ^ v.val.length * r.2.val.toNat = n ⦄ := by
  have base := base_val
  induction fuel generalizing limbs carry i with
  | zero =>
    rw [scaled_loop.eq_def]
    dsimp only
    have stop : i.val = v.val.length := by scalar_tac
    rw [ite_eq_right (by scalar_tac)]
    refine (WP.spec_ok _).mpr ⟨digits, hc, by rw [size, stop], ?_⟩
    rw [stop, List.drop_length] at sum
    simpa [total] using sum
  | succ fuel ih =>
    rw [scaled_loop.eq_def]
    dsimp only
    split
    · rename_i lt
      have inside : i.val < v.val.length := by scalar_tac
      step as ⟨d, hd⟩
      have eq : d = v.val[i.val] := by simp [hd]
      have dd : Digit d := by rw [eq]; exact hv _ (List.getElem_mem inside)
      obtain ⟨low, high⟩ := carry_step dd.1 dd.2 hf.1 hf.2 hc.2
      step as ⟨m, hm⟩
      step as ⟨t, ht⟩
      step as ⟨rest, hrest⟩
      step as ⟨limbs1, hl⟩
      step as ⟨carry1, hc1⟩
      step as ⟨j, hj⟩
      have pos : 0 ≤ t.val := by rw [ht, hm]; exact Int.add_nonneg low hc.1
      rw [base, Int.tmod_eq_emod_of_nonneg pos] at hrest
      rw [base, Int.tdiv_eq_ediv_of_nonneg pos] at hc1
      have bound : t.val < 1329227995784915872903807060280344576 := by rw [ht, hm]; exact high
      have dr : Digit rest := by constructor <;> scalar_tac
      have dc : Digit carry1 := by constructor <;> scalar_tac
      refine ih limbs1 carry1 j (by scalar_tac) (by scalar_tac) ?_ dc ?_ ?_
      · rw [hl]
        intro x mem
        rcases List.mem_append.mp mem with old | new
        · exact digits x old
        · rw [List.mem_singleton.mp new]
          exact dr
      · rw [hl, List.length_append, size, hj]
        rfl
      · have split : t.val.toNat = rest.val.toNat + radix * carry1.val.toNat := by
          unfold radix
          scalar_tac
        have whole : t.val.toNat = d.val.toNat * factor.val.toNat + carry.val.toNat := by
          rw [ht, hm, Int.toNat_add low hc.1, Int.toNat_mul dd.1 hf.1]
        rw [← sum, hl, total_append, size, hj, Nat.pow_succ, List.drop_eq_getElem_cons inside,
          total, ← eq]
        simp only [total, Nat.mul_zero, Nat.add_zero]
        have key : rest.val.toNat + radix * carry1.val.toNat =
            d.val.toNat * factor.val.toNat + carry.val.toNat := split.symm.trans whole
        calc total limbs.val + radix ^ i.val * rest.val.toNat + radix ^ i.val * radix *
              (carry1.val.toNat + factor.val.toNat * total (v.val.drop (i.val + 1))) =
            total limbs.val + radix ^ i.val * ((rest.val.toNat + radix * carry1.val.toNat) +
              radix * (factor.val.toNat * total (v.val.drop (i.val + 1)))) := by ring
          _ = _ := by rw [key]; ring
    · rename_i ge
      have stop : i.val = v.val.length := by scalar_tac
      refine (WP.spec_ok _).mpr ⟨digits, hc, by rw [size, stop], ?_⟩
      rw [stop, List.drop_length] at sum
      simpa [total] using sum

theorem usize_room : 200 < Usize.max := by scalar_tac

theorem capacity (n : Usize) : (alloc.vec.Vec.with_capacity I128 n).val = [] := rfl

theorem scaled_spec {b : Big} {n : Nat} (h : Is b n) (factor add : I128) (hf : Digit factor)
    (ha : Digit add) (fits : n * factor.val.toNat + add.val.toNat < top) :
    scaled b factor add ⦃ r => Is r (n * factor.val.toNat + add.val.toNat) ⦄ := by
  have small := h.size
  unfold room at small
  rw [scaled]
  change (do
    let i1 ← alloc.vec.Vec.len b.limbs + 1#usize
    _) ⦃ _ ⦄
  step as ⟨i1, h1⟩
  apply WP.spec_bind (scaled_loop_spec b.limbs factor h.digits hf b.limbs.val.length
    (alloc.vec.Vec.with_capacity I128 i1) add 0#usize (by scalar_tac) (by scalar_tac)
    (by rw [capacity]; exact fun _ m => absurd m List.not_mem_nil) ha
    (by rw [capacity]; rfl) (n * factor.val.toNat + add.val.toNat)
    (by
      rw [capacity, show (0#usize).val = 0 from rfl, List.drop_zero, h.value, total]
      ring))
  rintro ⟨limbs, carry⟩ ⟨digits, last, size, sum⟩
  dsimp only at digits last size sum
  change (if carry > 0#i128 then _ else _) ⦃ _ ⦄
  split
  · rename_i more
    have grown : b.limbs.val.length < 200 := by
      by_contra full
      have eq : b.limbs.val.length = 200 := by scalar_tac
      have one : 1 ≤ carry.val.toNat := by scalar_tac
      have big : top ≤ radix ^ b.limbs.val.length * carry.val.toNat := by
        rw [eq]
        exact Nat.le_mul_of_pos_right _ one
      have : top ≤ n * factor.val.toNat + add.val.toNat := by
        rw [← sum]
        exact Nat.le_trans big (Nat.le_add_left _ _)
      exact absurd fits (Nat.not_lt.mpr this)
    step as ⟨more, hmore⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hmore, total_append, size, ← sum]
      simp [total]
    · rw [hmore]
      intro x mem
      rcases List.mem_append.mp mem with old | new
      · exact digits x old
      · rw [List.mem_singleton.mp new]
        exact last
    · rw [hmore, List.length_append, size]
      exact grown
  · rename_i none
    have zero : carry.val.toNat = 0 := by
      have := last.1
      scalar_tac
    refine (WP.spec_ok _).mpr ⟨?_, digits, ?_⟩
    · rw [← sum, zero, Nat.mul_zero, Nat.add_zero]
    · rw [size]
      exact h.size

def at_ (xs : List I128) (i : Nat) : Nat := ((xs[i]?).getD 0#i128).val.toNat

theorem limb_nat {b : Big} (digits : ∀ d ∈ b.limbs.val, Digit d) (i : Usize) :
    limb b i ⦃ r => Digit r ∧ r.val.toNat = at_ b.limbs.val i.val ⦄ := by
  apply WP.spec_mono (limb_spec b i)
  rintro r rfl
  refine ⟨?_, rfl⟩
  cases found : b.limbs.val[i.val]? with
  | none => exact ⟨by decide, by decide⟩
  | some d => exact digits d (List.mem_of_getElem? found)

theorem at_total (xs : List I128) (i : Nat) :
    total (xs.drop i) = at_ xs i + radix * total (xs.drop (i + 1)) := by
  by_cases lt : i < xs.length
  · rw [List.drop_eq_getElem_cons lt, total, at_, List.getElem?_eq_getElem lt]
    rfl
  · have ge := Nat.not_lt.mp lt
    rw [List.drop_eq_nil_of_le ge, List.drop_eq_nil_of_le (Nat.le_succ_of_le ge), at_,
      List.getElem?_eq_none ge]
    rfl

theorem total_split (xs : List I128) (i : Nat) :
    total xs = total (xs.take i) + radix ^ i * total (xs.drop i) := by
  by_cases le : i ≤ xs.length
  · conv_lhs => rw [← List.take_append_drop i xs]
    rw [total_append, List.length_take, Nat.min_eq_left le]
  · have ge := Nat.le_of_lt (Nat.not_le.mp le)
    rw [List.take_of_length_le ge, List.drop_eq_nil_of_le ge]
    simp [total]

theorem radix_pos : 0 < radix := by
  unfold radix
  decide

theorem take_lt {xs : List I128} (h : ∀ d ∈ xs, Digit d) (i : Nat) :
    total (xs.take i) < radix ^ i := by
  have low := total_lt (xs := xs.take i) fun d m => h d (List.mem_of_mem_take m)
  exact Nat.lt_of_lt_of_le low (Nat.pow_le_pow_right radix_pos (List.length_take_le ..))

theorem order {xs ys : List I128} (hx : ∀ d ∈ xs, Digit d) (i : Nat)
    (lt : total (xs.drop i) < total (ys.drop i)) : total xs < total ys := by
  rw [total_split xs i, total_split ys i]
  calc total (xs.take i) + radix ^ i * total (xs.drop i)
      < radix ^ i + radix ^ i * total (xs.drop i) := Nat.add_lt_add_right (take_lt hx i) _
    _ = radix ^ i * (total (xs.drop i) + 1) := by ring
    _ ≤ radix ^ i * total (ys.drop i) := Nat.mul_le_mul_left _ lt
    _ ≤ _ := Nat.le_add_left _ _

theorem digit_lt {x y : I128} (dx : Digit x) (dy : Digit y) (h : x < y) :
    x.val.toNat < y.val.toNat := by
  have := dx.1
  have := dy.1
  scalar_tac

theorem less_loop_spec {a b : Big} (ha : ∀ d ∈ a.limbs.val, Digit d)
    (hb : ∀ d ∈ b.limbs.val, Digit d) (fuel : Nat) (i : Usize) (le : i.val ≤ fuel)
    (same : total (a.limbs.val.drop i.val) = total (b.limbs.val.drop i.val)) :
    less_loop a b i ⦃ r => r = decide (total a.limbs.val < total b.limbs.val) ⦄ := by
  induction fuel generalizing i with
  | zero =>
    have zero : i.val = 0 := Nat.le_zero.mp le
    rw [less_loop.eq_def, ite_eq_right (by scalar_tac)]
    rw [zero, List.drop_zero, List.drop_zero] at same
    rw [WP.spec_ok, same]
    simp
  | succ fuel ih =>
    rw [less_loop.eq_def]
    split
    · rename_i pos
      step as ⟨j, hj⟩
      apply WP.spec_bind (limb_nat ha j)
      rintro left ⟨dl, el⟩
      apply WP.spec_bind (limb_nat hb j)
      rintro right ⟨dr, er⟩
      have next : i.val = j.val + 1 := by scalar_tac
      have sa := at_total a.limbs.val j.val
      have sb := at_total b.limbs.val j.val
      rw [← next, ← el] at sa
      rw [← next, ← er, ← same] at sb
      by_cases eq : left = right
      · rw [eq, bne_self_eq_false]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih j (Nat.le_of_succ_le_succ (by rw [next] at le; exact le)) (by rw [sa, sb, eq])
      · rw [bne_iff_ne.mpr eq]
        simp only [↓reduceIte]
        rw [WP.spec_ok]
        by_cases lt : left < right
        · have small : total (a.limbs.val.drop j.val) < total (b.limbs.val.drop j.val) := by
            rw [sa, sb]
            exact Nat.add_lt_add_right (digit_lt dl dr lt) _
          simp [lt, order ha j.val small]
        · have gt : right < left := by
            clear sa sb next hj same
            scalar_tac
          have small : total (b.limbs.val.drop j.val) < total (a.limbs.val.drop j.val) := by
            rw [sa, sb]
            exact Nat.add_lt_add_right (digit_lt dr dl gt) _
          simp [lt, Nat.le_of_lt (order hb j.val small)]
    · have zero : i.val = 0 := by scalar_tac
      rw [zero, List.drop_zero, List.drop_zero] at same
      rw [WP.spec_ok, same]
      simp

theorem width_spec (a b : Big) :
    width a b ⦃ r => a.limbs.val.length ≤ r.val ∧ b.limbs.val.length ≤ r.val ∧
      (r.val = a.limbs.val.length ∨ r.val = b.limbs.val.length) ⦄ := by
  rw [width]
  split <;> rw [WP.spec_ok] <;> refine ⟨?_, ?_, ?_⟩ <;> scalar_tac

theorem less_spec {a b : Big} {m n : Nat} (ha : Is a m) (hb : Is b n) :
    less a b ⦃ r => r = decide (m < n) ⦄ := by
  rw [less]
  apply WP.spec_bind (width_spec a b)
  rintro i ⟨left, right, _⟩
  rw [← ha.value, ← hb.value]
  exact less_loop_spec ha.digits hb.digits i.val i (Nat.le_refl _)
    (by rw [List.drop_eq_nil_of_le left, List.drop_eq_nil_of_le right])

theorem borrow_step {d la lb o o' p r A B sum a' b' : Nat}
    (digit : d + lb + o = la + r * o')
    (old : sum + p * (la + r * a') + B = A + p * (lb + r * b' + o)) :
    sum + p * d + p * r * a' + B = A + p * r * (b' + o') := by
  have key : p * (d + lb + o) = p * (la + r * o') := by rw [digit]
  have e1 : p * (d + lb + o) = p * d + p * lb + p * o := by ring
  have e2 : p * (la + r * o') = p * la + p * r * o' := by ring
  have e3 : p * (la + r * a') = p * la + p * r * a' := by ring
  have e4 : p * (lb + r * b' + o) = p * lb + p * r * b' + p * o := by ring
  have e5 : p * r * (b' + o') = p * r * b' + p * r * o' := by ring
  rw [e1, e2] at key
  rw [e3, e4] at old
  rw [e5]
  linarith

theorem minus_loop_spec {a b : Big} (ha : ∀ d ∈ a.limbs.val, Digit d)
    (hb : ∀ d ∈ b.limbs.val, Digit d) (stop : Usize)
    (la : a.limbs.val.length ≤ stop.val) (lb : b.limbs.val.length ≤ stop.val)
    (fuel : Nat) (limbs : alloc.vec.Vec I128) (borrow : I128) (i : Usize)
    (left : stop.val - i.val ≤ fuel) (within : i.val ≤ stop.val)
    (digits : ∀ d ∈ limbs.val, Digit d) (hc : borrow.val = 0 ∨ borrow.val = 1)
    (size : limbs.val.length = i.val)
    (sum : total limbs.val + radix ^ i.val * total (a.limbs.val.drop i.val) +
        total b.limbs.val =
      total a.limbs.val +
        radix ^ i.val * (total (b.limbs.val.drop i.val) + borrow.val.toNat)) :
    minus_loop a b stop limbs borrow i ⦃ r =>
      (∀ d ∈ r.val, Digit d) ∧ r.val.length = stop.val ∧
      ∃ o, total r.val + total b.limbs.val = total a.limbs.val + radix ^ stop.val * o ⦄ := by
  have base := base_val
  have finish (eq : i.val = stop.val) : (∀ d ∈ limbs.val, Digit d) ∧
      limbs.val.length = stop.val ∧
      ∃ o, total limbs.val + total b.limbs.val = total a.limbs.val + radix ^ stop.val * o := by
    refine ⟨digits, by rw [size, eq], borrow.val.toNat, ?_⟩
    rw [eq, List.drop_eq_nil_of_le la, List.drop_eq_nil_of_le lb] at sum
    simpa [total] using sum
  induction fuel generalizing limbs borrow i with
  | zero =>
    rw [minus_loop.eq_def, ite_eq_right (by scalar_tac)]
    exact (WP.spec_ok _).mpr (finish (by scalar_tac))
  | succ fuel ih =>
    rw [minus_loop.eq_def]
    split
    · rename_i lt
      apply WP.spec_bind (limb_nat ha i)
      rintro x ⟨dx, ex⟩
      apply WP.spec_bind (limb_nat hb i)
      rintro y ⟨dy, ey⟩
      have x0 := dx.1
      have x1 := dx.2
      have y0 := dy.1
      have y1 := dy.2
      have o0 : 0 ≤ borrow.val := by rcases hc with h | h <;> scalar_tac
      have o1 : borrow.val ≤ 1 := by rcases hc with h | h <;> scalar_tac
      step as ⟨z, hz⟩
      have again (d o : I128) (hd : Digit d) (ho : o.val = 0 ∨ o.val = 1)
          (digit : d.val.toNat + y.val.toNat + borrow.val.toNat =
            x.val.toNat + radix * o.val.toNat) (more : alloc.vec.Vec I128)
          (hm : more.val = limbs.val ++ [d]) : (do
            let j ← i + 1#usize
            minus_loop a b stop more o j) ⦃ r =>
          (∀ d ∈ r.val, Digit d) ∧ r.val.length = stop.val ∧
          ∃ o, total r.val + total b.limbs.val =
            total a.limbs.val + radix ^ stop.val * o ⦄ := by
        step as ⟨j, hj⟩
        have next : radix ^ j.val = radix ^ i.val * radix := by rw [hj, Nat.pow_succ]
        rw [at_total a.limbs.val i.val, at_total b.limbs.val i.val, ← ex, ← ey] at sum
        have fresh := borrow_step digit sum
        have sum1 : total more.val + radix ^ j.val * total (a.limbs.val.drop j.val) +
            total b.limbs.val = total a.limbs.val +
              radix ^ j.val * (total (b.limbs.val.drop j.val) + o.val.toNat) := by
          rw [hm, total_append, size, next, hj]
          simpa [total] using fresh
        have digits1 : ∀ d ∈ more.val, Digit d := by
          rw [hm]
          intro x mem
          rcases List.mem_append.mp mem with old | new
          · exact digits x old
          · rw [List.mem_singleton.mp new]
            exact hd
        have size1 : more.val.length = j.val := by
          rw [hm, List.length_append, size, hj]
          rfl
        refine ih more o j (by scalar_tac) (by scalar_tac) digits1 ho size1 sum1 ?_
        intro eq
        refine ⟨digits1, by rw [size1, eq], o.val.toNat, ?_⟩
        rw [eq, List.drop_eq_nil_of_le la, List.drop_eq_nil_of_le lb] at sum1
        simpa [total] using sum1
      by_cases low : x < z
      · simp only [low, ↓reduceIte]
        step as ⟨u, hu⟩
        step as ⟨d, hd⟩
        step as ⟨more, hm⟩
        refine again d 1#i128 ?_ (Or.inr rfl) ?_ more hm
        · constructor <;> scalar_tac
        · unfold radix
          scalar_tac
      · simp only [low, ↓reduceIte]
        step as ⟨d, hd⟩
        step as ⟨more, hm⟩
        refine again d 0#i128 ?_ (Or.inl rfl) ?_ more hm
        · constructor <;> scalar_tac
        · unfold radix
          scalar_tac
    · exact (WP.spec_ok _).mpr (finish (by scalar_tac))

theorem minus_spec {a b : Big} {m n : Nat} (ha : Is a m) (hb : Is b n) (le : n ≤ m) :
    minus a b ⦃ r => Is r (m - n) ⦄ := by
  rw [minus]
  apply WP.spec_bind (width_spec a b)
  rintro stop ⟨la, lb, eq⟩
  apply WP.spec_bind (minus_loop_spec ha.digits hb.digits stop la lb stop.val
    (alloc.vec.Vec.with_capacity I128 stop) 0#i128 0#usize (by scalar_tac) (by scalar_tac)
    (by rw [capacity]; exact fun _ m => absurd m List.not_mem_nil) (Or.inl rfl)
    (by rw [capacity]; rfl)
    (by
      rw [capacity, show (0#usize).val = 0 from rfl, List.drop_zero, List.drop_zero,
        show (0#i128).val.toNat = 0 from rfl, total]
      ring))
  rintro out ⟨digits, size, o, sum⟩
  have bound := total_lt digits
  rw [size] at bound
  rw [ha.value, hb.value] at sum
  refine (WP.spec_ok _).mpr ⟨?_, digits, ?_⟩
  · cases o with
    | zero => scalar_tac
    | succ o =>
      rw [Nat.mul_succ] at sum
      exact absurd bound (by scalar_tac)
  · change out.val.length ≤ room
    rw [size]
    have := ha.size
    have := hb.size
    rcases eq with eq | eq <;> rw [eq] <;> assumption

theorem raised_loop_spec (factor : I128) (hf : Digit factor) (pos : 0 < factor.val.toNat)
    (fuel : Nat) (count : I128) (le : count.val.toNat ≤ fuel) {b : Big} {n : Nat} (h : Is b n)
    (fits : n * factor.val.toNat ^ count.val.toNat < top) :
    raised_loop factor count b ⦃ r => Is r (n * factor.val.toNat ^ count.val.toNat) ⦄ := by
  induction fuel generalizing count b n with
  | zero =>
    have zero : count.val.toNat = 0 := Nat.le_zero.mp le
    rw [raised_loop.eq_def, ite_eq_right (by scalar_tac), WP.spec_ok, zero, Nat.pow_zero,
      Nat.mul_one]
    exact h
  | succ fuel ih =>
    rw [raised_loop.eq_def]
    split
    · rename_i more
      obtain ⟨k, hk⟩ : ∃ k, count.val.toNat = k + 1 := ⟨count.val.toNat - 1, by scalar_tac⟩
      have grown : n * factor.val.toNat ^ (k + 1) =
          (n * factor.val.toNat + (0#i128).val.toNat) * factor.val.toNat ^ k := by
        rw [show (0#i128).val.toNat = 0 from rfl, Nat.pow_succ]
        ring
      rw [hk, grown] at fits ⊢
      have one : n * factor.val.toNat + (0#i128).val.toNat < top :=
        Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.pow_pos pos)) fits
      apply WP.spec_bind (scaled_spec h factor 0#i128 hf ⟨by decide, by decide⟩ one)
      intro c hc
      step as ⟨less, hl⟩
      have eq : less.val.toNat = k := by scalar_tac
      rw [← eq] at fits ⊢
      exact ih less (by scalar_tac) hc fits
    · have zero : count.val.toNat = 0 := by scalar_tac
      rw [WP.spec_ok, zero, Nat.pow_zero, Nat.mul_one]
      exact h

theorem parts {c : I128} (h : 0 < c.val) {k : I128} (hk : 0 < k.val) :
    ∃ q r : Nat, (c.val.tdiv k.val).toNat = q ∧ (c.val.tmod k.val).toNat = r ∧
      c.val.toNat = k.val.toNat * q + r := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  have c0 := Int.le_of_lt h
  rw [Int.tdiv_eq_ediv_of_nonneg c0, Int.tmod_eq_emod_of_nonneg c0]
  have q0 := Int.ediv_nonneg c0 (Int.le_of_lt hk)
  have r0 := Int.emod_nonneg c.val (Int.ne_of_gt hk)
  have eq := Int.mul_ediv_add_emod c.val k.val
  apply Int.ofNat_inj.mp
  push_cast
  rw [Int.toNat_of_nonneg c0, Int.toNat_of_nonneg q0, Int.toNat_of_nonneg r0,
    Int.toNat_of_nonneg (Int.le_of_lt hk), eq]

theorem doubled_spec {b : Big} {n : Nat} (h : Is b n) (count : I128)
    (fits : n * 2 ^ count.val.toNat < top) :
    doubled b count ⦃ r => Is r (n * 2 ^ count.val.toNat) ⦄ := by
  rw [doubled]
  split
  · have zero : count.val.toNat = 0 := by scalar_tac
    rw [WP.spec_ok, zero, Nat.pow_zero, Nat.mul_one]
    exact h
  · rename_i more
    obtain ⟨q, r, hq, hr, eq⟩ := parts (c := count) (k := 59#i128) (by scalar_tac) (by decide)
    have whole : n * 2 ^ count.val.toNat =
        n * (576460752303423488#i128).val.toNat ^ q * (2#i128).val.toNat ^ r := by
      rw [eq, Nat.pow_add, Nat.pow_mul, Nat.mul_assoc]
      rfl
    rw [whole] at fits ⊢
    step as ⟨i, hi⟩
    have hi1 : i.val.toNat = q := by rw [hi]; exact hq
    rw [raised, ← hi1]
    rw [← hi1] at fits
    apply WP.spec_bind (raised_loop_spec _ ⟨by decide, by decide⟩ (by decide) _ i
      (Nat.le_refl _) h (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _
        (Nat.pow_pos (by decide))) fits))
    intro c hc
    step as ⟨j, hj⟩
    have hj1 : j.val.toNat = r := by rw [hj]; exact hr
    rw [raised, ← hj1]
    rw [← hj1] at fits
    exact raised_loop_spec _ ⟨by decide, by decide⟩ (by decide) _ j (Nat.le_refl _) hc fits

theorem tens_spec {b : Big} {n : Nat} (h : Is b n) (count : I128)
    (fits : n * 10 ^ count.val.toNat < top) :
    tens b count ⦃ r => Is r (n * 10 ^ count.val.toNat) ⦄ := by
  rw [tens]
  split
  · have zero : count.val.toNat = 0 := by scalar_tac
    rw [WP.spec_ok, zero, Nat.pow_zero, Nat.mul_one]
    exact h
  · rename_i more
    obtain ⟨q, r, hq, hr, eq⟩ := parts (c := count) (k := 15#i128) (by scalar_tac) (by decide)
    have whole : n * 10 ^ count.val.toNat =
        n * (1000000000000000#i128).val.toNat ^ q * (10#i128).val.toNat ^ r := by
      rw [eq, Nat.pow_add, Nat.pow_mul, Nat.mul_assoc]
      rfl
    rw [whole] at fits ⊢
    step as ⟨i, hi⟩
    have hi1 : i.val.toNat = q := by rw [hi]; exact hq
    rw [raised, ← hi1]
    rw [← hi1] at fits
    apply WP.spec_bind (raised_loop_spec _ ⟨by decide, by decide⟩ (by decide) _ i
      (Nat.le_refl _) h (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _
        (Nat.pow_pos (by decide))) fits))
    intro c hc
    step as ⟨j, hj⟩
    have hj1 : j.val.toNat = r := by rw [hj]; exact hr
    rw [raised, ← hj1]
    rw [← hj1] at fits
    exact raised_loop_spec _ ⟨by decide, by decide⟩ (by decide) _ j (Nat.le_refl _) hc fits

theorem divide_spec (fuel : Nat) (bits : Usize) (le : bits.val ≤ fuel) (small : bits.val ≤ 120)
    {a b : Big} {m n : Nat} (ha : Is a m) (hb : Is b n) (pos : 0 < n)
    (reach : m < n * 2 ^ bits.val) (fits : 2 * m < top) :
    divide a b bits ⦃ r => 0 ≤ r.quotient.val ∧ r.quotient.val.toNat = m / n ∧
      Is r.rest (m % n) ⦄ := by
  induction fuel generalizing bits b n with
  | zero =>
    have zero : bits = 0#usize := by scalar_tac
    subst zero
    rw [divide.eq_def, ite_eq_left rfl]
    have lt : m < n := by simpa using reach
    refine (WP.spec_ok _).mpr ⟨Int.le_refl 0, ?_, ?_⟩
    · rw [Nat.div_eq_of_lt lt]
      rfl
    · rw [Nat.mod_eq_of_lt lt]
      exact ha
  | succ fuel ih =>
    rw [divide.eq_def]
    by_cases zero : bits = 0#usize
    · subst zero
      rw [ite_eq_left rfl]
      have lt : m < n := by simpa using reach
      refine (WP.spec_ok _).mpr ⟨Int.le_refl 0, ?_, ?_⟩
      · rw [Nat.div_eq_of_lt lt]
        rfl
      · rw [Nat.mod_eq_of_lt lt]
        exact ha
    · rw [ite_eq_right zero]
      apply WP.spec_bind (less_spec ha hb)
      rintro _ rfl
      by_cases lt : m < n
      · rw [decide_eq_true lt]
        simp only [↓reduceIte]
        refine (WP.spec_ok _).mpr ⟨Int.le_refl 0, ?_, ?_⟩
        · rw [Nat.div_eq_of_lt lt]
          rfl
        · rw [Nat.mod_eq_of_lt lt]
          exact ha
      · rw [decide_eq_false lt]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ge := Nat.not_lt.mp lt
        have two : n * (2#i128).val.toNat + (0#i128).val.toNat = 2 * n := by
          change n * 2 + 0 = 2 * n
          ring
        apply WP.spec_bind (scaled_spec hb 2#i128 0#i128 ⟨by decide, by decide⟩
          ⟨by decide, by decide⟩ (by
            rw [two]
            exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 ge) fits))
        rw [two]
        intro b2 h2
        step as ⟨k, hk⟩
        have more : bits.val = k.val + 1 := by scalar_tac
        have next : m < 2 * n * 2 ^ k.val := by
          rw [more, Nat.pow_succ] at reach
          calc m < n * (2 ^ k.val * 2) := reach
            _ = 2 * n * 2 ^ k.val := by ring
        have k1 : k.val ≤ fuel := by
          clear reach next hk
          scalar_tac
        have k2 : k.val ≤ 120 := by
          clear reach next hk
          scalar_tac
        clear hk
        apply WP.spec_bind (ih k k1 k2 h2
          (Nat.mul_pos (by decide) pos) next)
        rintro half ⟨q0, hq, rest⟩
        have bound : m / (2 * n) < 2 ^ 120 := by
          have : m / (2 * n) < 2 ^ k.val :=
            (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide) pos)).mpr
              (by rw [Nat.mul_comm]; exact next)
          exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) k2)
        rw [← hq] at bound
        have q1 : half.quotient.val < 1329227995784915872903807060280344576 := by
          clear hq next reach more two
          scalar_tac
        step as ⟨twice, ht⟩
        apply WP.spec_bind (less_spec rest hb)
        rintro _ rfl
        have parts : m % (2 * n) = m % n + n * (m / n % 2) := by
          rw [Nat.mul_comm 2 n, Nat.mod_mul]
        have quarter : m / (2 * n) = m / n / 2 := by
          rw [Nat.mul_comm, Nat.div_div_eq_div_mul]
        have small := Nat.mod_lt m pos
        have split := Nat.div_add_mod (m / n) 2
        rcases Nat.mod_two_eq_zero_or_one (m / n) with even | odd
        · rw [even, Nat.mul_zero, Nat.add_zero] at parts
          rw [even] at split
          rw [parts, decide_eq_true small]
          simp only [↓reduceIte]
          rw [parts] at rest
          refine (WP.spec_ok _).mpr ⟨?_, ?_, rest⟩
          · change 0 ≤ twice.val
            rw [ht]
            exact Int.mul_nonneg (by decide) q0
          · change twice.val.toNat = m / n
            rw [← split, ← quarter, ← hq, ht, Int.toNat_mul (by decide) q0]
            rfl
        · rw [odd, Nat.mul_one] at parts
          rw [odd] at split
          have big : ¬ m % (2 * n) < n := by
            rw [parts]
            exact Nat.not_lt.mpr (Nat.le_add_left _ _)
          rw [decide_eq_false big]
          simp only [Bool.false_eq_true, ↓reduceIte]
          step as ⟨one, ho⟩
          apply WP.spec_bind (minus_spec rest hb (Nat.not_lt.mp big))
          intro final done_
          rw [parts, Nat.add_sub_cancel] at done_
          have t0 : 0 ≤ 2 * half.quotient.val := Int.mul_nonneg (by decide) q0
          refine (WP.spec_ok _).mpr ⟨?_, ?_, done_⟩
          · change 0 ≤ one.val
            rw [ho, ht]
            exact Int.add_nonneg t0 (by decide)
          · change one.val.toNat = m / n
            rw [← split, ← quarter, ← hq, ho, ht]
            rw [Int.toNat_add t0 (by decide), Int.toNat_mul (by decide) q0]
            rfl

open Spec.TypeScript.Full

theorem nearest_spec {a b : Big} {m n : Nat} (ha : Is a m) (hb : Is b n) (pos : 0 < n)
    (reach : m < n * 2 ^ 120) (fits : 2 * m < top) (wide : 2 * n < top) :
    nearest a b ⦃ r => 0 ≤ r.val ∧ r.val.toNat = NumberKey.nearest m n ⦄ := by
  rw [nearest]
  apply WP.spec_bind (divide_spec 120 120#usize (Nat.le_refl _) (Nat.le_refl _) ha hb pos
    reach fits)
  rintro found ⟨q0, hq, rest⟩
  have small := Nat.mod_lt m pos
  have two : m % n * (2#i128).val.toNat + (0#i128).val.toNat = m % n * 2 := rfl
  apply WP.spec_bind (scaled_spec rest 2#i128 0#i128 ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ (by
      rw [two, Nat.mul_comm]
      exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left small (by decide)) wide))
  rw [two]
  intro twice ht
  have bound : m / n < 2 ^ 120 := (Nat.div_lt_iff_lt_mul pos).mpr (by
    rw [Nat.mul_comm]
    exact reach)
  rw [← hq] at bound
  have q1 : found.quotient.val < 1329227995784915872903807060280344576 := by scalar_tac
  have up : (found.quotient + 1#i128) ⦃ r => 0 ≤ r.val ∧ r.val.toNat = m / n + 1 ⦄ := by
    step as ⟨r, hr⟩
    rw [← hq]
    constructor <;> scalar_tac
  have down : (ok found.quotient) ⦃ r => 0 ≤ r.val ∧ r.val.toNat = m / n ⦄ :=
    (WP.spec_ok _).mpr ⟨q0, hq⟩
  have parity : found.quotient.val.tmod 2 = (m / n % 2 : Nat) := by
    rw [Int.tmod_eq_emod_of_nonneg q0, ← hq]
    scalar_tac
  apply WP.spec_bind (less_spec hb ht)
  rintro _ rfl
  rw [NumberKey.nearest]
  by_cases over : n < m % n * 2
  · rw [decide_eq_true over]
    simp only [↓reduceIte, Bool.true_or]
    exact up
  · rw [decide_eq_false over]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    apply WP.spec_bind (less_spec ht hb)
    rintro _ rfl
    by_cases under : m % n * 2 < n
    · rw [decide_eq_true under, beq_eq_false_iff_ne.mpr (Nat.ne_of_lt under)]
      simp only [↓reduceIte, Bool.false_and, Bool.false_eq_true]
      exact down
    · have tie : m % n * 2 = n := Nat.le_antisymm (Nat.not_lt.mp over) (Nat.not_lt.mp under)
      rw [decide_eq_false under, beq_iff_eq.mpr tie]
      simp only [↓reduceIte, Bool.true_and, Bool.false_eq_true]
      step as ⟨half, hh⟩
      by_cases odd : m / n % 2 = 1
      · have one : half = 1#i128 := by
          have : half.val = 1 := by rw [hh]; exact parity.trans (by rw [odd]; rfl)
          scalar_tac
        rw [ite_eq_left one, beq_iff_eq.mpr odd]
        simp only [↓reduceIte]
        exact up
      · have other : half ≠ 1#i128 := by
          intro eq
          rw [eq] at hh
          have := parity.symm.trans hh.symm
          exact odd (Int.ofNat_inj.mp this)
        rw [ite_eq_right other, beq_eq_false_iff_ne.mpr odd]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact down

end seedbed_typescript.check.number_key.big
