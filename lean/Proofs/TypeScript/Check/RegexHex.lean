import Proofs.TypeScript.Check.RegexContext
import Spec.TypeScript.Regex.Hex
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.regex.hex

open Spec.TypeScript
open view log context

theorem beyond_eq : Regex.beyond = 1114112 := rfl

@[step]
theorem hex_digit_spec (c : U32) :
    hex_digit c ⦃ r => r.map (·.val) = hexDigit c.val ⦄ := by
  unfold hex_digit hexDigit
  split_ifs <;> first
    | (exfalso; scalar_tac)
    | (step as ⟨d, hd⟩; simp [hd])
    | simp

@[step]
theorem rest_spec (v : View) (pos : Usize) :
    rest v pos ⦃ r => r.val = v.spec.size - pos.val ⦄ := by
  unfold rest
  step as ⟨n, hn⟩
  split
  · step as ⟨d, hd⟩
    rw [hd, hn]
  · rw [WP.spec_ok]
    scalar_tac

theorem hex_run_loop_spec {v : View} (fits : v.Fits) (fuel : Nat) :
    ∀ (value : U32) (pos left : Usize), left.val = fuel → value.val ≤ Regex.beyond →
      hex_run_loop v value pos left ⦃ r => r.1.val = (v.spec.hexRun pos.val value.val fuel).value ∧
        r.2.val = (v.spec.hexRun pos.val value.val fuel).next ∧ r.1.val ≤ Regex.beyond ⦄ := by
  induction fuel with
  | zero =>
    intro value pos left none low
    rw [hex_run_loop.eq_def, ite_eq_right (by scalar_tac), WP.spec_ok]
    exact ⟨rfl, rfl, low⟩
  | succ fuel ih =>
    intro value pos left some_ low
    rw [hex_run_loop.eq_def, ite_eq_left (by scalar_tac), Regex.View.hexRun]
    step as ⟨c, hc⟩
    rw [← hc]
    step as ⟨d, hd⟩
    rw [← hd]
    cases d with
    | none =>
      simp only [Option.map_none, WP.spec_ok]
      exact ⟨trivial, trivial, low⟩
    | some d =>
      have small := hexDigit_lt hd.symm
      have inside : pos.val < v.units.val.length := by
        apply code_at hc
        by_contra big
        have none : hexDigit c.val = none := by
          unfold hexDigit
          rw [beyond_eq] at big
          rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac),
            ite_eq_right (by scalar_tac)]
        rw [none] at hd
        contradiction
      have room := fits.size
      rw [beyond_eq] at low
      simp only [Option.map_some]
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      have cap : (if b > BEYOND then ok BEYOND else ok b : Result U32) ⦃ r =>
          r.val = min Regex.beyond (value.val * 16 + d.val) ⦄ := by
        have limit := beyond_val
        rw [beyond_eq] at limit ⊢
        split <;> rw [WP.spec_ok] <;> scalar_tac
      step with cap as ⟨n, hn⟩
      step as ⟨next, hp⟩
      step as ⟨fewer, hf⟩
      have again := ih n next fewer (by scalar_tac) (by rw [hn]; exact Nat.min_le_left _ _)
      rw [hn, hp] at again
      exact again

@[step]
theorem hex_run_spec {v : View} (fits : v.Fits) (start count : Usize) :
    hex_run v start count ⦃ r =>
      v.spec.hexRun start.val 0 count.val = ⟨r.value.val, r.next.val⟩ ∧
      r.value.val ≤ Regex.beyond ⦄ := by
  unfold hex_run
  step with hex_run_loop_spec fits count.val 0#u32 start count rfl (by simp) as ⟨a, b, h1, h2, h3⟩
  exact ⟨by rw [h1, h2], h3⟩

theorem hexRun_inside (v : Regex.View) (pos acc fuel : Nat) :
    (v.hexRun pos acc fuel).next ≤ max pos v.size := by
  induction fuel generalizing pos acc with
  | zero => simp [Regex.View.hexRun]
  | succ fuel ih =>
    rw [Regex.View.hexRun]
    split
    · exact Nat.le_max_left _ _
    next d hit =>
      have inside : pos < v.size := by
        by_contra far
        have : v.code pos = Regex.beyond := by
          have : v.units.size ≤ pos := Nat.le_of_not_lt far
          simp [Regex.View.code, this]
        rw [this] at hit
        contradiction
      exact Nat.le_trans (ih _ _) (by scalar_tac)

def close (v : Regex.View) (pos : Nat) : Regex.Fault :=
  if pos ≥ v.size then .unexpectedEnd else .escapeBrace

@[step]
theorem unclosed_spec (v : View) (pos : Usize) :
    unclosed v pos ⦃ r => r.spec = close v.spec pos.val ⦄ := by
  unfold unclosed close
  step as ⟨n, hn⟩
  rw [← hn]
  split
  · rw [ite_eq_left (by scalar_tac)]
    exact (WP.spec_ok _).mpr rfl
  · rw [ite_eq_right (by scalar_tac)]
    exact (WP.spec_ok _).mpr rfl

def digitsFault (start : Nat) (r : HexRun) : Option Regex.Fault :=
  if r.next == start then some .hexDigitExpected
  else if r.value == Regex.beyond then some .escapeScalar else none

@[step]
theorem digits_fault_spec (start : Usize) (run : Point) :
    digits_fault start run ⦃ r => r.map Fault.spec =
      digitsFault start.val ⟨run.value.val, run.next.val⟩ ⦄ := by
  unfold digits_fault digitsFault
  have limit := beyond_val
  by_cases empty : run.next.val = start.val
  · simp [UScalar.eq_equiv, empty, Fault.spec]
  · by_cases big : run.value.val = Regex.beyond <;>
      simp [UScalar.eq_equiv, empty, limit, big, Fault.spec]

theorem braced_generates (ctx : Regex.Context) (pos : Nat) :
    Regex.bracedHex ctx pos =
      let v := ctx.input
      let start := pos + 3
      let r := v.hexRun start 0 (v.size - start)
      let fault := digitsFault start r
      let closed := v.code r.next == 125
      let stop := if closed then r.next + 1 else r.next
      ⟨if closed && fault.isNone then r.value else Regex.beyond, stop,
        (fault.map fun f => Regex.Issue.mk f start r.next).toList ++
          (if closed then [] else [⟨close v r.next, r.next, r.next⟩]) ++
          (if ctx.mode.wide then [] else [⟨.legacyUnicode, pos, stop⟩])⟩ := by
  unfold Regex.bracedHex digitsFault close
  dsimp only
  generalize ctx.input.hexRun (pos + 3) 0 (ctx.input.size - (pos + 3)) = r
  by_cases empty : r.next == pos + 3
  · have at_ : r.next = pos + 3 := beq_iff_eq.mp empty
    simp [at_]
  · by_cases big : r.value == Regex.beyond
    · simp [empty, big]
    · by_cases closed : ctx.input.code r.next == 125 <;> simp [empty, big, closed]

structure Done (v : View) (s : Seen) (next : Nat) (issues : List Regex.Issue)
    (stop : Usize) (after : Log) : Prop where
  next : stop.val = next
  log : Tracks after (s.note v.spec issues)

theorem noted_spec {ctx : Context} {log : Log} {s : Seen} (t : Tracks log s) (start : Usize)
    (digits : Option Fault) (run : Point) : (match digits with
      | none => ok (log, run)
      | some found => do
        let log2 ← note log ctx.input found start run.next
        ok (log2, run) : Result (Log × Point)) ⦃ after r => r = run ∧
        Tracks after (s.note ctx.input.spec ((digits.map Fault.spec).map
          fun f => Regex.Issue.mk f start.val run.next.val).toList) ⦄ := by
  cases digits with
  | none => simpa using t
  | some f =>
    step as ⟨after, ha⟩
    exact ha

theorem braced_spec {ctx : Context} (fits : ctx.input.Fits) (pos : Usize)
    (open_ : pos.val + 2 < ctx.input.spec.size) {log : Log} {s : Seen} (t : Tracks log s) :
    braced ctx pos log ⦃ r after => r.value.val = (Regex.bracedHex ctx.spec pos.val).value ∧
      Done ctx.input s (Regex.bracedHex ctx.spec pos.val).next
        (Regex.bracedHex ctx.spec pos.val).issues r.next after ⦄ := by
  have room := fits.size
  have size := ctx.input.spec_size
  have limit := beyond_val
  rw [braced_generates]
  dsimp only
  unfold braced
  step as ⟨start, hs⟩
  step as ⟨left, hl⟩
  step as ⟨run, found, _⟩
  rw [hl, hs] at found
  change ctx.spec.input.hexRun _ _ (ctx.spec.input.size - _) = _ at found
  rw [found, ← hs]
  step as ⟨digits, hd⟩
  rw [← hd]
  step with noted_spec t start digits run as ⟨log1, run1, same, t1⟩
  subst same
  step as ⟨c, hc⟩
  change c.val = ctx.spec.input.code run1.next.val at hc
  rw [← hc]
  by_cases closed : c = 125#u32
  · subst closed
    have inside := code_at hc (by decide)
    simp only [↓reduceIte]
    step as ⟨next, hn⟩
    step as ⟨w, hw⟩
    have mode : ctx.spec.mode.wide = w := hw.symm
    rw [mode]
    have last : (if w then ok log1 else note log1 ctx.input Fault.LegacyUnicode pos next) ⦃ r =>
        Tracks r (s.note ctx.input.spec ((Option.map (fun f => Regex.Issue.mk f start.val run1.next.val)
          (digits.map Fault.spec)).toList ++ if w then [] else
            [⟨.legacyUnicode, pos.val, run1.next.val + 1⟩])) ⦄ := by
      rw [Seen.note_append]
      cases w with
      | true => simpa using t1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← hn]
        exact note_spec t1 _ _ _ _
    step with last as ⟨log3, t3⟩
    cases digits with
    | none => exact (WP.spec_ok _).mpr ⟨rfl, hn, t3⟩
    | some f => exact (WP.spec_ok _).mpr ⟨limit, hn, t3⟩
  · have other : (c.val == 125) = false := by
      rw [beq_eq_false_iff_ne]
      exact fun h => closed (UScalar.eq_of_val_eq h)
    simp only [closed, other, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    rw [Std.bind_ok]
    step as ⟨f, hf⟩
    step with note_spec t1 as ⟨log2, t2⟩
    rw [hf, ← Seen.note_append] at t2
    step as ⟨w, hw⟩
    have mode : ctx.spec.mode.wide = w := hw.symm
    rw [mode]
    cases w with
    | true =>
      simp only [↓reduceIte, List.append_nil]
      simp only [Std.bind_ok, WP.spec_ok]
      exact ⟨limit, rfl, t2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      step with note_spec t2 as ⟨log3, t3⟩
      rw [← Seen.note_append] at t3
      exact ⟨limit, rfl, t3⟩

def pairAt (v : Regex.View) (r : HexRun) : Option (Nat × Nat) :=
  if 0xD800 ≤ r.value ∧ r.value < 0xDC00 ∧ r.next + 6 < v.size ∧
      v.code r.next = 92 ∧ v.code (r.next + 1) = 117 then
    let low := v.hexRun (r.next + 2) 0 4
    if low.next = r.next + 6 ∧ 0xDC00 ≤ low.value ∧ low.value < 0xE000 then
      some (0x10000 + (r.value - 0xD800) * 1024 + (low.value - 0xDC00), low.next)
    else none
  else none

theorem within {c : U32} {a b : U32} :
    (if a <= c then if c <= b then ok true else ok false else ok false : Result Bool) ⦃ r =>
      r = decide (a.val ≤ c.val ∧ c.val ≤ b.val) ⦄ := by
  split_ifs <;> simp <;> scalar_tac

@[step]
theorem paired_spec {v : View} (fits : v.Fits) (high : Point) :
    paired v high ⦃ r => r.map (fun p => (p.value.val, p.next.val)) =
      pairAt v.spec ⟨high.value.val, high.next.val⟩ ⦄ := by
  have room := fits.size
  have size := v.spec_size
  unfold paired pairAt
  step with within as ⟨top, ht⟩
  by_cases range : 55296 ≤ high.value.val ∧ high.value.val ≤ 56319
  case neg =>
    rw [ht]
    rw [ite_eq_right (by simpa using range), ite_eq_right (by rintro ⟨a, b, _⟩; exact range ⟨a, by scalar_tac⟩)]
    exact (WP.spec_ok _).mpr rfl
  rw [ht, ite_eq_left (by simpa using range)]
  step as ⟨left, hl⟩
  by_cases far : left ≤ 6#usize
  · rw [ite_eq_left far, ite_eq_right (by rintro ⟨_, _, c, _⟩; scalar_tac)]
    exact (WP.spec_ok _).mpr rfl
  rw [ite_eq_right far]
  step as ⟨slash, h1⟩
  by_cases a : slash = 92#u32
  case neg =>
    rw [ite_eq_left (bne_iff_ne.mpr a), ite_eq_right (by
      rintro ⟨_, _, _, d, _⟩
      rw [← h1] at d
      exact a (UScalar.eq_of_val_eq d))]
    exact (WP.spec_ok _).mpr rfl
  subst a
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step as ⟨letter, h2⟩
  by_cases b : letter = 117#u32
  case neg =>
    rw [ite_eq_left (bne_iff_ne.mpr b), ite_eq_right (by
      rintro ⟨_, _, _, _, d⟩
      rw [← h2] at d
      exact b (UScalar.eq_of_val_eq d))]
    exact (WP.spec_ok _).mpr rfl
  subst b
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_left ⟨range.1, by scalar_tac, by scalar_tac, h1.symm, h2.symm⟩]
  step as ⟨second, hs⟩
  step as ⟨low, found, _⟩
  rw [hs] at found
  have reach : high.next.val + 6 ≤ Usize.max := by scalar_tac
  step as ⟨want, hw⟩
  rw [found, ← hw]
  by_cases same : low.next = want
  case neg =>
    rw [ite_eq_left (bne_iff_ne.mpr same), ite_eq_right (fun h => same (UScalar.eq_of_val_eq h.1))]
    exact (WP.spec_ok _).mpr rfl
  subst same
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step with within as ⟨bottom, hb⟩
  by_cases range2 : 56320 ≤ low.value.val ∧ low.value.val ≤ 57343
  case neg =>
    rw [hb]
    rw [ite_eq_right (by simpa using range2), ite_eq_right (by rintro ⟨a, b⟩; exact range2 ⟨a, by scalar_tac⟩)]
    exact (WP.spec_ok _).mpr rfl
  rw [hb, ite_eq_left (by simpa using range2), ite_eq_left ⟨range2.1, by scalar_tac⟩]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step as ⟨e, he⟩
  simp [he, hc, hb, ha, hd]

theorem fixed_generates (ctx : Regex.Context) (pos count : Nat) :
    Regex.fixedHex ctx pos count =
      let r := ctx.input.hexRun (pos + 2) 0 count
      if r.next != pos + 2 + count then
        ⟨Regex.beyond, r.next, [⟨.hexDigitExpected, r.next, r.next⟩]⟩
      else match if ctx.mode.wide then pairAt ctx.input r else none with
        | some p => ⟨p.1, p.2, []⟩
        | none => ⟨r.value, r.next, []⟩ := by
  unfold Regex.fixedHex pairAt
  dsimp only
  generalize ctx.input.hexRun (pos + 2) 0 count = r
  split
  · rfl
  cases wide : ctx.mode.wide with
  | false => simp
  | true =>
    simp only [true_and, ↓reduceIte]
    split
    · split <;> rfl
    · rfl

theorem fixed_spec {ctx : Context} (fits : ctx.input.Fits) (pos count : Usize)
    (low : pos.val ≤ ctx.input.spec.size) (few : count.val ≤ 4)
    {log : Log} {s : Seen} (t : Tracks log s) :
    fixed ctx pos count log ⦃ r after =>
      r.value.val = (Regex.fixedHex ctx.spec pos.val count.val).value ∧
      Done ctx.input s (Regex.fixedHex ctx.spec pos.val count.val).next
        (Regex.fixedHex ctx.spec pos.val count.val).issues r.next after ⦄ := by
  have room := fits.size
  have size := ctx.input.spec_size
  have limit := beyond_val
  rw [fixed_generates]
  dsimp only
  unfold fixed
  step as ⟨start, hs⟩
  step as ⟨run, found, _⟩
  rw [hs] at found
  change ctx.spec.input.hexRun _ _ _ = _ at found
  have bound := (ctx.spec.input.hexRun_bounds (pos.val + 2) 0 count.val).1
  rw [found] at bound ⊢
  dsimp only at bound ⊢
  step as ⟨width, hw⟩
  by_cases whole : width = count
  · have full : (run.next.val != pos.val + 2 + count.val) = false := by
      simp only [bne_eq_false_iff_eq]
      scalar_tac
    simp only [whole, full, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    step as ⟨w, hw⟩
    have mode : ctx.spec.mode.wide = w := hw.symm
    rw [mode]
    cases w with
    | false => exact (WP.spec_ok _).mpr ⟨rfl, rfl, t⟩
    | true =>
      simp only [↓reduceIte]
      step as ⟨pair, hp⟩
      change _ = pairAt ctx.spec.input _ at hp
      rw [← hp]
      cases pair <;> exact (WP.spec_ok _).mpr ⟨rfl, rfl, t⟩
  · have cut : (run.next.val != pos.val + 2 + count.val) = true := by
      simp only [bne_iff_ne]
      scalar_tac
    simp only [cut, ↓reduceIte]
    rw [ite_eq_left (bne_iff_ne.mpr whole)]
    step with note_spec t as ⟨after, ha⟩
    exact ⟨limit, rfl, ha⟩

@[step]
theorem hex_escape_spec {ctx : Context} (fits : ctx.input.Fits) (pos : Usize)
    (low : pos.val ≤ ctx.input.spec.size) {log : Log} {s : Seen} (t : Tracks log s) :
    hex_escape ctx pos log ⦃ r after => r.value.val = (Regex.hexEscape ctx.spec pos.val).value ∧
      Done ctx.input s (Regex.hexEscape ctx.spec pos.val).next
        (Regex.hexEscape ctx.spec pos.val).issues r.next after ⦄ := by
  unfold hex_escape Regex.hexEscape
  step as ⟨a, ha⟩
  change a.val = ctx.spec.input.code _ at ha
  rw [← ha]
  by_cases short : a = 120#u32
  · subst short
    exact fixed_spec fits pos 2#usize low (by decide) t
  have other : (a.val == 120) = false := by
    rw [beq_eq_false_iff_ne]
    exact fun h => short (UScalar.eq_of_val_eq h)
  simp only [short, other, Bool.false_eq_true, ↓reduceIte]
  step as ⟨b, hb⟩
  change b.val = ctx.spec.input.code _ at hb
  rw [← hb]
  by_cases brace : b = 123#u32
  · subst brace
    have inside := code_at hb (by decide)
    rw [← View.spec_size] at inside
    exact braced_spec fits pos inside t
  have other : (b.val == 123) = false := by
    rw [beq_eq_false_iff_ne]
    exact fun h => brace (UScalar.eq_of_val_eq h)
  simp only [brace, other, Bool.false_eq_true, ↓reduceIte]
  exact fixed_spec fits pos 4#usize low (by decide) t

end seedbed_typescript.check.regex.hex
