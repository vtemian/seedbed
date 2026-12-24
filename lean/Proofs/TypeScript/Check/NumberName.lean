import Proofs.TypeScript.Check.NumberInteger
import Proofs.TypeScript.Lexical.NumericLiteral
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.number_key

open Spec.TypeScript Spec.TypeScript.Full

theorem kept_bytes (src : Slice U8) (span : text.Span) :
    kept src span.start.val span.stop.val =
      ((specSpan span).bytes (specSource src)).filter (· != 95) := by
  rw [kept, List.drop_take]
  rfl

theorem prefix_bytes {src : Source} {pos : Nat} {n : NumericLiteral}
    (h : numericLiteral src pos = .ok (some n)) (other : n.radix ≠ .decimal) :
    pos + 2 < n.stop ∧ ∃ x, src[pos]? = some 48 ∧ src[pos + 1]? = some x ∧ x ≠ 95 := by
  rcases numericLiteral_iff.mp h with ⟨radix, run, hr, rfl⟩ | ⟨_, body, _, rfl, _⟩
  · obtain ⟨hp, hd⟩ := prefixedInteger_iff.mp hr
    obtain ⟨zero, marker, _, _⟩ := integerPrefix_iff.mp hp
    obtain ⟨x, hx, mark⟩ := Option.bind_eq_some_iff.mp marker
    refine ⟨?_, x, zero, hx, ?_⟩
    · have far := (requiredDigits_progress (requiredDigits_iff.mpr hd)).1
      refine Nat.lt_of_lt_of_le far ?_
      unfold prefixedNumber bigintSuffix
      dsimp only
      split
      · exact Nat.le_refl _
      next stop hs => rw [(matchBytes_bounds hs).1]; exact Nat.le_succ _
    · rintro rfl
      contradiction
  · refine absurd ?_ other
    unfold decimalNumber
    rfl

theorem kept_prefix {src : Slice U8} {start stop : Nat} {x : Nat} (far : start + 2 < stop)
    (within : stop ≤ src.val.length) (zero : (specSource src)[start]? = some 48)
    (marker : (specSource src)[start + 1]? = some x) (other : x ≠ 95) :
    kept src (start + 2) stop = (kept src start stop).drop 2 := by
  have lt0 : start < stop := by scalar_tac
  have lt1 : start + 1 < stop := by scalar_tac
  have in0 := Nat.lt_of_lt_of_le lt0 within
  have in1 := Nat.lt_of_lt_of_le lt1 within
  have v0 : (src.val[start]).val = 48 := by
    change (src.val.map (·.val))[start]? = _ at zero
    rw [List.getElem?_map, List.getElem?_eq_getElem in0] at zero
    exact Option.some.inj zero
  have v1 : (src.val[start + 1]).val = x := by
    change (src.val.map (·.val))[start + 1]? = _ at marker
    rw [List.getElem?_map, List.getElem?_eq_getElem in1] at marker
    exact Option.some.inj marker
  rw [kept_step lt0 within rfl, v0, ite_eq_right (by decide), kept_step lt1 within rfl, v1,
    ite_eq_right other]
  rfl

def signed (negative : Bool) (key : List Nat) : List Nat :=
  if negative then 45 :: key else key

theorem signed_codes {out : alloc.vec.Vec U8} {negative : Bool} {key : List Nat}
    (h : render.codes out.val = signed negative []) :
    render.codes out.val ++ key = signed negative key := by
  rw [h]
  cases negative <;> rfl

theorem sign_spec (negative : Bool) :
    (if negative then alloc.vec.Vec.push (alloc.vec.Vec.new U8) 45#u8
      else ok (alloc.vec.Vec.new U8)) ⦃ v => render.codes v.val = signed negative [] ∧
        v.val.length ≤ 100 ⦄ := by
  cases negative with
  | false => exact (WP.spec_ok _).mpr ⟨rfl, Nat.zero_le _⟩
  | true =>
    rw [ite_eq_left rfl]
    step as ⟨v, hv⟩
    rw [hv]
    exact ⟨rfl, by decide⟩

theorem base_spec {r : scanner.digits.Radix} :
    base r ⦃ b => 0 ≤ b.val ∧ b.val ≤ 16 ∧
      b.val.toNat = (scanner.digits.specRadix r).base ⦄ := by
  cases r <;> exact (WP.spec_ok _).mpr ⟨by decide, by decide, rfl⟩

theorem prefixed_spec {src : Slice U8} {span : text.Span} {r : scanner.digits.Radix}
    {out : alloc.vec.Vec U8} (room : out.val.length ≤ 100)
    (far : span.start.val + 2 < span.stop.val) (within : span.stop.val ≤ src.val.length)
    (same : kept src (span.start.val + 2) span.stop.val =
      (kept src span.start.val span.stop.val).drop 2) :
    (do
      let i ← span.start + 2#usize
      let i1 ← base r
      let value ← integer src { span with start := i } i1
      let b1 ← big.small 1#i128
      let r2 ← rounding.rounded value b1
      let v ← text out r2
      ok (some v)) ⦃ v => v.map (fun v => render.codes v.val) = some (render.codes out.val ++
        NumberKey.decimalKey (NumberKey.readDigits (scanner.digits.specRadix r).base
          (2 ^ NumberKey.widest) ((kept src span.start.val span.stop.val).drop 2)) 1) ⦄ := by
  have move : (span.start + 2#usize) ⦃ i => i.val = span.start.val + 2 ⦄ := by
    step as ⟨i, hi⟩
    exact hi
  apply WP.spec_bind move
  intro i hi
  apply WP.spec_bind base_spec
  rintro b ⟨b0, b1, hb⟩
  apply WP.spec_bind (integer_spec (span := { span with start := i }) within b0 b1)
  rintro value ⟨hv, le⟩
  dsimp only at hv le
  rw [hi, same, hb] at hv le
  apply WP.spec_bind rounding.one_spec
  intro one h1
  apply WP.spec_bind (rounded_shows hv h1 (whole_fits le))
  intro r2 hr
  apply WP.spec_bind (text_spec hr room)
  intro v eq
  exact (WP.spec_ok _).mpr (congrArg some eq)

theorem read_decimal {src : Slice U8} {span : text.Span} {n : NumericLiteral}
    (found : replayNumber (specSource src) (specSpan span) = some n) (h : n.radix = .decimal) :
    NumberKey.read (specSource src) (specSpan span) =
      some (NumberKey.decimal (kept src span.start.val span.stop.val)) := by
  rw [NumberKey.read, found, Option.map_some, ← kept_bytes]
  dsimp only
  rw [ite_eq_left (beq_iff_eq.mpr h)]

theorem read_prefixed {src : Slice U8} {span : text.Span} {n : NumericLiteral} {r : Radix}
    (found : replayNumber (specSource src) (specSpan span) = some n) (h : n.radix = r)
    (other : r ≠ .decimal) :
    NumberKey.read (specSource src) (specSpan span) =
      some (NumberKey.decimalKey (NumberKey.readDigits r.base (2 ^ NumberKey.widest)
        ((kept src span.start.val span.stop.val).drop 2)) 1) := by
  rw [NumberKey.read, found, Option.map_some, ← kept_bytes]
  dsimp only
  rw [h, ite_eq_right (fun eq => other (beq_iff_eq.mp eq))]

theorem read_missing {src : Slice U8} {span : text.Span}
    (h : replayNumber (specSource src) (specSpan span) = none) :
    NumberKey.read (specSource src) (specSpan span) = none := by
  rw [NumberKey.read, h, Option.map_none]

theorem number_key_spec (src : Slice U8) (span : text.Span) (negative : Bool) :
    number_key src span negative ⦃ r => r.map (fun v => render.codes v.val) =
      (NumberKey.read (specSource src) (specSpan span)).map (signed negative) ⦄ := by
  rw [number_key]
  apply WP.spec_bind (scanner.number.scan_numeric_literal_spec src span.start)
  intro got hit
  have reads : ∀ n, replayNumber (specSource src) (specSpan span) = some n ↔
      numericLiteral (specSource src) span.start.val = .ok (some n) ∧
        n.stop = span.stop.val ∧ n.bigint = false := fun n => replayNumber_iff
  have missing (h : ∀ n, ¬(numericLiteral (specSource src) span.start.val = .ok (some n) ∧
      n.stop = span.stop.val ∧ n.bigint = false)) :
      NumberKey.read (specSource src) (specSpan span) = none :=
    read_missing <| Option.eq_none_iff_forall_ne_some.mpr fun n eq => h n ((reads n).mp eq)
  cases got with
  | Err e =>
    rw [missing (by rintro n ⟨eq, _⟩; rw [← hit] at eq; contradiction)]
    exact (WP.spec_ok _).mpr rfl
  | Ok o =>
    cases o with
    | none =>
      rw [missing (by
        rintro n ⟨eq, _⟩
        rw [← hit] at eq
        change Except.ok none = _ at eq
        exact Option.some_ne_none n (Except.ok.inj eq).symm)]
      exact (WP.spec_ok _).mpr rfl
    | some info =>
      change Except.ok (some (scanner.number.specNumber info)) = _ at hit
      have unique : ∀ n, numericLiteral (specSource src) span.start.val = .ok (some n) →
          n = scanner.number.specNumber info := by
        intro n eq
        rw [← hit] at eq
        exact (Option.some.inj (Except.ok.inj eq)).symm
      dsimp only
      by_cases stop : info.stop = span.stop
      · rw [ite_eq_right (by rw [stop, bne_self_eq_false]; exact Bool.false_ne_true)]
        cases big : info.bigint with
        | true =>
          rw [missing (by
            rintro n ⟨eq, _, plain⟩
            rw [unique n eq] at plain
            exact Bool.false_ne_true (plain.symm.trans big))]
          exact (WP.spec_ok _).mpr rfl
        | false =>
          have found : replayNumber (specSource src) (specSpan span) =
              some (scanner.number.specNumber info) :=
            (reads _).mpr ⟨hit.symm, congrArg UScalar.val stop, big⟩
          have progress := numericLiteral_progress hit.symm
          change span.start.val < info.stop.val ∧ info.stop.val ≤ _ at progress
          rw [stop, specSource, List.length_map] at progress
          rw [ite_eq_right Bool.false_ne_true]
          apply WP.spec_bind (sign_spec negative)
          rintro out ⟨sign, room⟩
          have prefixed (other : (scanner.number.specNumber info).radix ≠ .decimal) :
              span.start.val + 2 < span.stop.val ∧
              kept src (span.start.val + 2) span.stop.val =
                (kept src span.start.val span.stop.val).drop 2 := by
            obtain ⟨far, x, zero, marker, ne⟩ := prefix_bytes hit.symm other
            change _ < info.stop.val at far
            rw [stop] at far
            exact ⟨far, kept_prefix far progress.2 zero marker ne⟩
          have finish {r : scanner.digits.Radix} (eq : info.radix = r)
              (other : scanner.digits.specRadix r ≠ .decimal) :=
            prefixed_spec (r := r) room
              (prefixed (by change scanner.digits.specRadix info.radix ≠ _; rw [eq]; exact other)).1
              progress.2
              (prefixed (by change scanner.digits.specRadix info.radix ≠ _; rw [eq]; exact other)).2
          cases radix : info.radix with
          | Decimal =>
            apply WP.spec_bind ((WP.spec_ok _).mpr rfl)
            rintro _ rfl
            change (do
              let r2 ← decimal src span
              let v ← text out r2
              ok (some v)) ⦃ _ ⦄
            apply WP.spec_bind (decimal_spec (Nat.le_of_lt progress.1) progress.2)
            intro r hr
            apply WP.spec_bind (text_spec hr room)
            intro v eq
            rw [WP.spec_ok, Option.map_some, eq, signed_codes sign,
              read_decimal found (congrArg scanner.digits.specRadix radix), Option.map_some]
          | _ =>
            apply WP.spec_bind ((WP.spec_ok _).mpr rfl)
            rintro _ rfl
            refine WP.spec_mono (finish radix (by decide)) ?_
            intro v eq
            rw [eq, signed_codes sign, read_prefixed found
              (congrArg scanner.digits.specRadix radix) (by decide), Option.map_some]
      · rw [ite_eq_left (bne_iff_ne.mpr stop)]
        rw [missing (by
          rintro n ⟨eq, last, _⟩
          rw [unique n eq] at last
          exact stop (UScalar.eq_of_val_eq last))]
        exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.check.number_key
