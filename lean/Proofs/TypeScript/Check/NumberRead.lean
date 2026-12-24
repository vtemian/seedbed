import Proofs.TypeScript.Check.NumberBody
import Proofs.TypeScript.Check.NumberDecimal
import Proofs.TypeScript.Check.NumberRender
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.number_key

open Spec.TypeScript Spec.TypeScript.Full

theorem body_step_spec {b : Body} {s : Split} (h : Reads b s) (x : U8)
    (c0 : b.count.val ≤ 18446744073709551615) (f0 : b.fraction.val ≤ 18446744073709551615) :
    body_step b x ⦃ r => Reads r (if x.val = 95 then s else s.add x.val) ⦄ := by
  rw [body_step]
  by_cases bar : x = 95#u8
  · rw [ite_eq_left bar, bar]
    exact (WP.spec_ok _).mpr h
  · have other : x.val ≠ 95 := by clear h; scalar_tac
    rw [ite_eq_right bar, ite_eq_right other]
    by_cases dot : x = 46#u8
    · rw [ite_eq_left dot]
      by_cases on : b.pointed = true
      · rw [ite_eq_left on]
        rw [h.pointed] at on
        exact digit_step_spec h x (Or.inl on) c0 f0
      · rw [ite_eq_right on, WP.spec_ok]
        rw [h.pointed] at on
        rcases s with ⟨w, _ | f⟩
        · have e : Split.add ⟨w, none⟩ x.val = ⟨w, some []⟩ := by rw [dot]; rfl
          rw [e]
          exact ⟨h.value, h.count, h.fraction, h.dropped, rfl⟩
        · exact absurd rfl on
    · rw [ite_eq_right dot]
      exact digit_step_spec h x (Or.inr (by clear h; scalar_tac)) c0 f0

theorem mark_spec (x : U8) :
    exponent_mark x ⦃ r => r = !(x.val != 69 && x.val != 101) ⦄ := by
  rw [exponent_mark]
  by_cases low : x = 101#u8
  · rw [ite_eq_left low, low]
    exact (WP.spec_ok _).mpr rfl
  · have other : x.val ≠ 101 := by scalar_tac
    rw [ite_eq_right low, WP.spec_ok, bne_iff_ne.mpr other, Bool.and_true, bne, Bool.not_not]
    by_cases high : x = 69#u8
    · rw [high]
      rfl
    · rw [decide_eq_false high, beq_eq_false_iff_ne.mpr (by scalar_tac)]

theorem reads_count {b : Body} {s : Split} (h : Reads b s) :
    b.count.val ≤ s.text.length ∧ b.fraction.val ≤ s.text.length := by
  constructor
  · rw [h.count]
    exact Int.ofNat_le.mpr (List.IsSuffix.length_le (List.dropWhile_suffix _))
  · rw [h.fraction]
    refine Int.ofNat_le.mpr ?_
    unfold Split.text
    rw [List.length_append]
    exact Nat.le_add_left _ _

theorem add_length (s : Split) (c : Nat) : (s.add c).text.length ≤ s.text.length + 1 := by
  rcases s with ⟨w, _ | f⟩
  · change (Split.text (if c = 46 then _ else _)).length ≤ _
    split
    · exact Nat.le_succ _
    · change (w ++ [c] ++ []).length ≤ (w ++ []).length + 1
      rw [List.append_nil, List.append_nil, List.length_append]
      exact Nat.le_refl _
  · change (w ++ (f ++ [c])).length ≤ (w ++ f).length + 1
    rw [← List.append_assoc, List.length_append]
    exact Nat.le_refl _

def early (c : Nat) : Bool := c != 69 && c != 101

theorem body_loop_spec (src : Slice U8) (stop : Usize) (within : stop.val ≤ src.val.length)
    (fuel : Nat) : ∀ (b : Body) (s : Split) (i : Usize), Reads b s → s.text.length ≤ i.val →
      stop.val - i.val ≤ fuel → i.val ≤ stop.val →
      body_loop src stop b i ⦃ r => r.2.val ≤ stop.val ∧
        Reads r.1 (((kept src i.val stop.val).takeWhile early).foldl Split.add s) ∧
        (((kept src i.val stop.val).takeWhile early).foldl Split.add s).text.length ≤ stop.val ∧
        kept src r.2.val stop.val = ((kept src i.val stop.val).dropWhile early).drop 1 ⦄ := by
  induction fuel with
  | zero =>
    intro b s i h size left le
    rw [body_loop.eq_def, ite_eq_right (by clear h; scalar_tac), WP.spec_ok,
      kept_done (by clear h; scalar_tac)]
    exact ⟨le, h, Nat.le_trans size le, rfl⟩
  | succ fuel ih =>
    intro b s i h size left le
    rw [body_loop.eq_def]
    by_cases more : i < stop
    · rw [ite_eq_left more]
      have lt : i.val < stop.val := more
      have inside := Nat.lt_of_lt_of_le lt within
      apply WP.spec_bind (read_spec inside)
      intro x hx
      apply WP.spec_bind (mark_spec x)
      rintro _ rfl
      change (if (!early x.val) = true then _ else _) ⦃ _ ⦄
      cases go : early x.val with
      | false =>
        rw [ite_eq_left (by rfl)]
        apply WP.spec_bind (next_spec inside)
        intro j hj
        rw [WP.spec_ok]
        have other : x.val ≠ 95 := by
          intro eq
          rw [eq] at go
          exact absurd go (by decide)
        rw [kept_step lt within hx, ite_eq_right other, List.takeWhile_cons, List.dropWhile_cons, go]
        dsimp only
        rw [hj]
        exact ⟨lt, h, Nat.le_trans size le, rfl⟩
      | true =>
        rw [ite_eq_right (by decide)]
        obtain ⟨c0, f0⟩ := reads_count h
        have wide := usize_small i
        have cast : (s.text.length : Int) ≤ i.val := Int.ofNat_le.mpr size
        apply WP.spec_bind (body_step_spec h x (Int.le_trans c0 (Int.le_trans cast wide))
          (Int.le_trans f0 (Int.le_trans cast wide)))
        intro b1 h1
        apply WP.spec_bind (next_spec inside)
        intro j hj
        have next := ih b1 _ j h1 (by
          rw [hj]
          split
          · exact Nat.le_succ_of_le size
          · exact Nat.le_trans (add_length _ _) (Nat.succ_le_succ size)) (by
            clear h h1 hx c0 f0 ih
            scalar_tac) (by rw [hj]; exact lt)
        rw [hj] at next
        rw [kept_step lt within hx]
        by_cases bar : x.val = 95
        · rw [ite_eq_left bar] at next ⊢
          exact next
        · rw [ite_eq_right bar] at next ⊢
          rw [List.takeWhile_cons, List.dropWhile_cons, go]
          exact next
    · rw [ite_eq_right more, WP.spec_ok, kept_done (Nat.not_lt.mp more)]
      exact ⟨le, h, Nat.le_trans size le, rfl⟩

theorem empty_spec : empty ⦃ r => Reads r ⟨[], none⟩ ⦄ := by
  rw [empty]
  apply WP.spec_bind (big.small_spec 0#i128 (by decide) (by decide))
  intro b hb
  exact (WP.spec_ok _).mpr ⟨hb, rfl, rfl, rfl, rfl⟩

inductive Shows : rounding.Rounded → List Nat → Prop
  | zero : Shows .Zero [48]
  | infinite : Shows .Infinite [73, 110, 102, 105, 110, 105, 116, 121]
  | finite {d : rounding.Decimal} {n : Nat} : 0 ≤ d.value.val → d.value.val.toNat ≤ 2 ^ 61 →
      rounding.Near d.scale.val → d.value.val.toNat = n →
      Shows (.Finite d) (NumberKey.render n d.scale.val)

theorem written_zero {c : Nat} : NumberKey.writtenBelow c 0 = [48] := by
  rw [NumberKey.writtenBelow, ite_eq_left rfl]

theorem written_infinite {c u : Nat} (some_ : u ≠ 0) (big : c ≤ u) :
    NumberKey.writtenBelow c u = [73, 110, 102, 105, 110, 105, 116, 121] := by
  rw [NumberKey.writtenBelow, ite_eq_right some_, ite_eq_left big]

theorem written_finite {c u : Nat} (some_ : u ≠ 0) (lt : u < c) :
    NumberKey.writtenBelow c u = NumberKey.render
      (NumberKey.shortest u 16 (NumberKey.leading u)).1
      (NumberKey.shortest u 16 (NumberKey.leading u)).2 := by
  rw [NumberKey.writtenBelow, ite_eq_right some_, ite_eq_right (Nat.not_le.mpr lt)]

theorem rounded_shows {n d : Nat} {num den : big.Big} (hn : big.Is num n) (hd : big.Is den d)
    (fit : rounding.Fits n d) :
    rounding.rounded num den ⦃ r => Shows r (NumberKey.decimalKey n d) ⦄ := by
  apply WP.spec_mono (rounding.rounded_spec hn hd fit)
  intro r hr
  rw [NumberKey.decimalKey, NumberKey.written]
  generalize NumberKey.roundedUnits n d = u at *
  cases r with
  | Zero =>
    rw [show u = 0 from hr, written_zero]
    exact .zero
  | Infinite =>
    rw [written_infinite hr.1 hr.2]
    exact .infinite
  | Finite s =>
    obtain ⟨some_, lt, shown⟩ := hr
    rw [written_finite some_ lt, ← shown.scale]
    exact .finite shown.low shown.high shown.near shown.value

theorem append_spec {out : alloc.vec.Vec U8} (s : Slice U8)
    (room : out.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s ⦃ v =>
      render.codes v.val = render.codes out.val ++ render.codes s.val ⦄ := by
  rw [alloc.vec.Vec.extend_from_slice, dite_eq_left (by exact room)]
  apply WP.spec_bind (List.clone_spec (l := s.val) (fun _ _ => rfl))
  intro copy eq
  rw [WP.spec_ok]
  have all : (out.val ++ copy.val).map (fun x : U8 => x.val) =
      render.codes out.val ++ render.codes s.val := by rw [List.map_append, eq.1]
  unfold render.codes
  rw [alloc.vec.Vec.from_val]
  exact all

theorem word_spec {out : alloc.vec.Vec U8} (room : out.val.length + 8 ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out (Array.to_slice (Array.make 8#usize [
      73#u8, 110#u8, 102#u8, 105#u8, 110#u8, 105#u8, 116#u8, 121#u8])) ⦃ v =>
      render.codes v.val = render.codes out.val ++ [73, 110, 102, 105, 110, 105, 116, 121] ⦄ :=
  append_spec _ room

theorem text_spec {out : alloc.vec.Vec U8} {r : rounding.Rounded} {l : List Nat} (h : Shows r l)
    (room : out.val.length ≤ 100) :
    text out r ⦃ v => render.codes v.val = render.codes out.val ++ l ⦄ := by
  have cap : out.val.length < Usize.max := by scalar_tac
  unfold text
  cases h with
  | zero =>
    step as ⟨v, hv⟩
    rw [hv, render.codes_push]
    rfl
  | infinite =>
    dsimp only
    rw [lift]
    apply WP.spec_bind ((WP.spec_ok _).mpr rfl)
    rintro _ rfl
    exact word_spec (out := out) (by scalar_tac)
  | finite a b c d => exact render.render_spec room a b d c.1 c.2

def significant (s : Split) : List Nat :=
  if (s.digits.drop limit).any (· != 48) then s.digits.take limit ++ [49] else s.digits.take limit

def position (raw : List Nat) (s : Split) : Int :=
  NumberKey.signedExponent (raw.length + 400) ((raw.dropWhile early).drop 1) -
    Int.ofNat (s.fraction.getD []).length + Int.ofNat s.digits.length

theorem decimal_shape (raw : List Nat) (s : Split)
    (hs : s = (raw.takeWhile early).foldl Split.add ⟨[], none⟩) :
    NumberKey.decimal raw = if s.digits = [] ∨ position raw s < -323 then [48]
      else if position raw s > 309 then [73, 110, 102, 105, 110, 105, 116, 121]
      else NumberKey.decimalKey
        (NumberKey.readDigits 10 (16 ^ (limit + 1)) (significant s) *
          rounding.up (position raw s - Int.ofNat (significant s).length))
        (rounding.down (position raw s - Int.ofNat (significant s).length)) := by
  have parts : (raw.takeWhile early).span (· != 46) =
      ((raw.takeWhile early).takeWhile (· != 46), (raw.takeWhile early).dropWhile (· != 46)) :=
    List.span_eq_takeWhile_dropWhile _ _
  have text : s.digits = ((raw.takeWhile early).takeWhile (· != 46) ++
      ((raw.takeWhile early).dropWhile (· != 46)).drop 1).dropWhile (· == 48) := by
    rw [hs, split_none, parts]
    unfold Split.digits Split.text
    dsimp only
    cases (raw.takeWhile early).dropWhile (· != 46) <;> rfl
  have tail : (s.fraction.getD []).length =
      ((raw.takeWhile early).dropWhile (· != 46)).length - 1 := by
    rw [hs, split_none, parts]
    dsimp only
    cases (raw.takeWhile early).dropWhile (· != 46) <;> rfl
  unfold NumberKey.decimal
  rw [show raw.span (fun b => b != 69 && b != 101) = (raw.takeWhile early, raw.dropWhile early)
    from List.span_eq_takeWhile_dropWhile _ _]
  dsimp only
  rw [parts]
  dsimp only
  rw [← text, ← tail, List.splitAt_eq]
  unfold significant position NumberKey.ratio
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff]

def deepest : Nat := 1424

theorem finish_spec {v : big.Big} {ds : List Nat} (h : big.Is v (reads ds))
    (short : ds.length ≤ limit + 1) {scale : I128} (low : -1424 ≤ scale.val)
    (high : scale.val ≤ 309) :
    (do
      let b ← big.tens v scale
      let b1 ← big.small 1#i128
      let i ← -. scale
      let b2 ← big.tens b1 i
      rounding.rounded b b2) ⦃ r => Shows r (NumberKey.decimalKey
        (NumberKey.readDigits 10 (16 ^ (limit + 1)) ds * rounding.up scale.val)
        (rounding.down scale.val)) ⦄ := by
  rw [reads_capped ds short]
  have few : reads ds < 2 ^ (4 * (limit + 1)) :=
    Nat.lt_of_lt_of_le (reads_lt ds) (Nat.le_trans (Nat.pow_le_pow_right (by decide) short)
      limit_room)
  have up_ : rounding.up scale.val ≤ 2 ^ rounding.reachable :=
    rounding.ten_le (by clear few h; scalar_tac)
  have down_ : rounding.down scale.val ≤ 2 ^ (4 * deepest) :=
    rounding.shrink (c := 4) (by decide) (Nat.mul_le_mul_left 4 (by unfold deepest; clear few h; scalar_tac))
  have num := rounding.scaled_lt (c := rounding.broad) few up_ (by decide)
  have den : rounding.down scale.val < 2 ^ rounding.broad :=
    Nat.lt_of_le_of_lt down_ (Nat.pow_lt_pow_right (by decide) (by decide))
  apply WP.spec_bind (big.tens_spec h scale (rounding.fits_top num (by decide)))
  intro b hb
  apply WP.spec_bind rounding.one_spec
  intro b1 hb1
  have neg : (-. scale) ⦃ r => r.val = -scale.val ⦄ := by
    clear few up_ down_ num den h hb
    step as ⟨r, hr⟩
    exact hr
  apply WP.spec_bind neg
  intro i hi
  have spec := big.tens_spec hb1 i (by
    rw [hi, Nat.one_mul]
    exact rounding.fits_top den (by decide))
  rw [hi, Nat.one_mul] at spec
  apply WP.spec_bind spec
  intro b2 hb2
  exact rounded_shows hb hb2 ⟨num, den, rounding.ten_pos _⟩

theorem body_spec {src : Slice U8} {span : text.Span}
    (order : span.start.val ≤ span.stop.val) (within : span.stop.val ≤ src.val.length) :
    body src span ⦃ r => r.2.val ≤ span.stop.val ∧
      Reads r.1 (((kept src span.start.val span.stop.val).takeWhile early).foldl
        Split.add ⟨[], none⟩) ∧
      (((kept src span.start.val span.stop.val).takeWhile early).foldl
        Split.add ⟨[], none⟩).text.length ≤ span.stop.val ∧
      kept src r.2.val span.stop.val =
        ((kept src span.start.val span.stop.val).dropWhile early).drop 1 ⦄ := by
  rw [body]
  apply WP.spec_bind empty_spec
  intro b0 h0
  exact body_loop_spec src span.stop within _ b0 ⟨[], none⟩ span.start h0
    (Nat.zero_le _) (Nat.le_refl _) order

theorem decimal_spec {src : Slice U8} {span : text.Span}
    (order : span.start.val ≤ span.stop.val) (within : span.stop.val ≤ src.val.length) :
    decimal src span ⦃ r => Shows r
      (NumberKey.decimal (kept src span.start.val span.stop.val)) ⦄ := by
  rw [decimal]
  apply WP.spec_bind (body_spec order within)
  rintro ⟨b, start⟩ ⟨le, h, size, rest⟩
  dsimp only at le h size rest
  change (do
    let i ← written_loop src span.stop 0#i128 span.start
    let i1 ← i + 400#i128
    let i2 ← exponent src { span with start } i1
    let power ← i2 - b.fraction
    let place ← power + b.count
    if b.count = 0#i128 then ok .Zero
    else if place < (-323)#i128 then ok .Zero
    else if place > 309#i128 then ok .Infinite
    else if b.dropped = true then do
      let i3 ← place - KEPT
      let scale ← i3 - 1#i128
      let v ← big.scaled b.value 10#i128 1#i128
      let b1 ← big.tens v scale
      let b2 ← big.small 1#i128
      let i4 ← -. scale
      let b3 ← big.tens b2 i4
      rounding.rounded b1 b3
    else do
      let few ← if b.count < KEPT then ok b.count else ok KEPT
      let scale ← place - few
      let b1 ← big.tens b.value scale
      let b2 ← big.small 1#i128
      let i3 ← -. scale
      let b3 ← big.tens b2 i3
      rounding.rounded b1 b3) ⦃ _ ⦄
  have length := kept_length src span.start.val span.stop.val
  have wide := usize_small span.stop
  apply WP.spec_bind (written_loop_spec src span.stop within _ 0#i128 span.start (Nat.le_refl _)
    (Int.le_refl 0) (Int.natCast_nonneg _))
  intro w hw
  obtain ⟨c0, f0⟩ := reads_count h
  generalize kept src span.start.val span.stop.val = raw at *
  rw [decimal_shape raw _ rfl]
  generalize (raw.takeWhile early).foldl Split.add ⟨[], none⟩ = s at *
  have hw1 : w.val = raw.length := by rw [hw]; exact Int.zero_add _
  have len1 : (raw.length : Int) ≤ 18446744073709551615 :=
    Int.le_trans (Int.ofNat_le.mpr (Nat.le_trans length (Nat.sub_le _ _))) wide
  have len0 : 0 ≤ (raw.length : Int) := Int.natCast_nonneg _
  have size1 : (s.text.length : Int) ≤ 18446744073709551615 :=
    Int.le_trans (Int.ofNat_le.mpr size) wide
  have c1 : 0 ≤ b.count.val := by rw [h.count]; exact Int.natCast_nonneg _
  have f1 : 0 ≤ b.fraction.val := by rw [h.fraction]; exact Int.natCast_nonneg _
  have sum : (w + 400#i128) ⦃ r => r.val = raw.length + 400 ⦄ := by
    rw [← hw1] at len0 len1 ⊢
    clear * - len0 len1
    step as ⟨r, hr⟩
    exact hr
  apply WP.spec_bind sum
  intro i1 hi1
  apply WP.spec_bind (exponent_spec (span := { span with start }) le within
    (by rw [hi1]; clear * - len0; scalar_tac) (by rw [hi1]; clear * - len1; scalar_tac))
  rintro e ⟨he, e0, e1⟩
  have bound : i1.val.toNat = raw.length + 400 := by rw [hi1]; rfl
  dsimp only at he
  rw [bound, rest] at he
  rw [hi1] at e0 e1
  have near0 : -18446744073709552015 ≤ e.val := by clear * - e0 len1; scalar_tac
  have near1 : e.val ≤ 18446744073709552015 := by clear * - e1 len1; scalar_tac
  have f2 : b.fraction.val ≤ 18446744073709551615 := Int.le_trans f0 size1
  have c2 : b.count.val ≤ 18446744073709551615 := Int.le_trans c0 size1
  have minus : (e - b.fraction) ⦃ r => r.val = e.val - b.fraction.val ⦄ := by
    clear * - near0 near1 f1 f2
    step as ⟨r, hr⟩
    exact hr
  apply WP.spec_bind minus
  intro power hp
  have plus : (power + b.count) ⦃ r => r.val = position raw s ⦄ := by
    have p0 : -36893488147419103630 ≤ power.val := by
      rw [hp]; clear * - near0 near1 f1 f2; scalar_tac
    have p1 : power.val ≤ 18446744073709552015 := by
      rw [hp]; clear * - near0 near1 f1 f2; scalar_tac
    have add : (power + b.count) ⦃ r => r.val = power.val + b.count.val ⦄ := by
      clear * - p0 p1 c1 c2
      step as ⟨r, hr⟩
      exact hr
    apply WP.spec_mono add
    intro r hr
    rw [hr, hp, he, h.fraction, h.count, position]
    rfl
  apply WP.spec_bind plus
  intro place hplace
  rw [← hplace]
  clear minus plus sum hp he e0 e1 hi1 bound rest hw hw1
  have vacant : b.count = 0#i128 ↔ s.digits = [] := by
    constructor
    · intro eq
      have count := h.count
      rw [eq] at count
      exact List.eq_nil_of_length_eq_zero (Int.ofNat_inj.mp count.symm)
    · intro eq
      have count := h.count
      rw [eq] at count
      change b.count.val = 0 at count
      clear * - count
      scalar_tac
  by_cases none : b.count = 0#i128
  · rw [ite_eq_left none, ite_eq_left (show s.digits = [] ∨ place.val < -323 from Or.inl (vacant.mp none)), WP.spec_ok]
    exact .zero
  · rw [ite_eq_right none]
    by_cases tiny : place < (-323)#i128
    · rw [ite_eq_left tiny, ite_eq_left (show s.digits = [] ∨ place.val < -323 from Or.inr tiny), WP.spec_ok]
      exact .zero
    · rw [ite_eq_right tiny, ite_eq_right (fun either : s.digits = [] ∨ place.val < -323 =>
        either.elim (fun eq => none (vacant.mpr eq)) tiny)]
      by_cases huge : place > 309#i128
      · rw [ite_eq_left huge, ite_eq_left (show place.val > 309 from huge), WP.spec_ok]
        exact .infinite
      · rw [ite_eq_right huge, ite_eq_right (show ¬place.val > 309 from huge)]
        have low : -323 ≤ place.val := Int.not_lt.mp tiny
        have high : place.val ≤ 309 := Int.not_lt.mp huge
        have front : (s.digits.take limit).length ≤ limit := List.length_take_le ..
        have cut := kept_val
        have total : (limit : Nat) = 1100 := rfl
        by_cases over : b.dropped = true
        · rw [ite_eq_left over]
          rw [h.dropped] at over
          have full : (s.digits.take limit).length = limit := by
            rw [List.length_take]
            refine Nat.min_eq_left (Nat.not_lt.mp fun short => ?_)
            rw [List.drop_eq_nil_of_le (Nat.le_of_lt short)] at over
            exact Bool.false_ne_true over
          have sig : significant s = s.digits.take limit ++ [49] := by
            rw [significant, ite_eq_left over]
          have many : (significant s).length = limit + 1 := by
            rw [sig, List.length_append, full]
            rfl
          have first : (place - KEPT) ⦃ r => r.val = place.val - 1100 ⦄ := by
            have full : KEPT.val = 1100 := cut
            clear * - low high full
            step as ⟨r, hr⟩
            scalar_tac
          apply WP.spec_bind first
          intro i3 h3
          have second : (i3 - 1#i128) ⦃ r => r.val = place.val - 1101 ⦄ := by
            clear * - h3 low high
            step as ⟨r, hr⟩
            scalar_tac
          apply WP.spec_bind second
          intro scale hs
          have spec := big.scaled_spec h.value 10#i128 1#i128 ⟨by decide, by decide⟩
            ⟨by decide, by decide⟩ (fits_scaled front (a := 1) (by decide))
          apply WP.spec_bind spec
          intro v hv
          have hv1 : big.Is v (reads (significant s)) := by
            rw [sig, reads_push]
            exact hv
          have e : place.val - Int.ofNat (significant s).length = scale.val := by
            rw [many, hs]
            rfl
          rw [e]
          exact finish_spec hv1 (Nat.le_of_eq many)
            (by rw [hs]; clear * - low high; scalar_tac)
            (by rw [hs]; clear * - low high; scalar_tac)
        · rw [ite_eq_right over]
          rw [h.dropped] at over
          have sig : significant s = s.digits.take limit := by
            rw [significant, ite_eq_right over]
          have pick : (if b.count < KEPT then ok b.count else ok KEPT) ⦃ r =>
              r.val = (s.digits.take limit).length ⦄ := by
            rw [List.length_take]
            have count := h.count
            by_cases lt : b.count < KEPT
            · rw [ite_eq_left lt, WP.spec_ok, count]
              have lt1 : b.count.val < KEPT.val := lt
              rw [cut, count] at lt1
              rw [Nat.min_eq_right (Nat.le_of_lt (Int.ofNat_lt.mp lt1))]
            · rw [ite_eq_right lt, WP.spec_ok, cut]
              have ge : ¬b.count.val < KEPT.val := lt
              rw [cut, count] at ge
              rw [Nat.min_eq_left (Int.ofNat_le.mp (Int.not_lt.mp ge))]
          apply WP.spec_bind pick
          intro few hfew
          have front1 : few.val ≤ 1100 := by rw [hfew]; exact Int.ofNat_le.mpr front
          have front0 : 0 ≤ few.val := by rw [hfew]; exact Int.natCast_nonneg _
          have last : (place - few) ⦃ r => r.val = place.val - few.val ⦄ := by
            clear * - low high front0 front1
            step as ⟨r, hr⟩
            exact hr
          apply WP.spec_bind last
          intro scale hs
          have e : place.val - Int.ofNat (significant s).length = scale.val := by
            rw [sig, hs, hfew]
            rfl
          rw [e]
          have value := h.value
          rw [← sig] at value
          exact finish_spec value (by rw [sig]; exact Nat.le_succ_of_le front)
            (by rw [hs]; clear * - low high front0 front1; scalar_tac)
            (by rw [hs]; clear * - low high front0 front1; scalar_tac)

end seedbed_typescript.check.number_key
