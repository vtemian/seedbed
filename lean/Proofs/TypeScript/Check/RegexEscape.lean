import Proofs.TypeScript.Check.RegexName
import Spec.TypeScript.Regex.Escape
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.regex.escape

open Spec.TypeScript
open view log context hex
open seedbed_typescript.check.regex.«name»

theorem octal_digit_eq (c : U32) :
    octal_digit c = ok (decide (48 ≤ c.val) && decide (c.val ≤ 55)) := by
  unfold octal_digit
  by_cases a : 48 ≤ c.val
  · by_cases b : c.val ≤ 55
    · rw [ite_eq_left (by scalar_tac), ite_eq_left (by scalar_tac)]
      simp [a, b]
    · rw [ite_eq_left (by scalar_tac), ite_eq_right (by scalar_tac)]
      simp [b]
  · rw [ite_eq_right (by scalar_tac)]
    simp [a]

def octalValue (first second third : Nat) : Nat × Nat :=
  if 48 ≤ second ∧ second ≤ 55 then
    if first ≤ 51 ∧ 48 ≤ third ∧ third ≤ 55 then
      (((first - 48) * 8 + (second - 48)) * 8 + (third - 48), 3)
    else ((first - 48) * 8 + (second - 48), 2)
  else (first - 48, 1)

def octalCode (c : Nat) : Bool := decide (48 ≤ c) && decide (c ≤ 55)

theorem octal_below {c : Nat} (h : octalCode c = true) : 48 ≤ c ∧ c ≤ 55 := by
  simpa [octalCode] using h

theorem octal_above {c : Nat} (h : octalCode c = false) : ¬ (48 ≤ c ∧ c ≤ 55) := by
  simpa [octalCode] using h

theorem octal_known {v : View} {i : Nat} (h : v.spec.code i ≤ 55) : i < v.spec.size := by
  rw [v.spec_size]
  apply View.inside rfl
  intro far
  rw [far] at h
  exact absurd h (by decide)

theorem octal_generates (v : View) (pos : Nat) (atom : Bool)
    (high : v.spec.code (pos + 1) ≤ 55) :
    Regex.octal v.spec pos atom =
      if v.spec.code (pos + 1) = 48 ∧ Initial.digit (v.spec.code (pos + 2)) = false then
        ⟨0, pos + 2, []⟩
      else
        let r := octalValue (v.spec.code (pos + 1)) (v.spec.code (pos + 2)) (v.spec.code (pos + 3))
        ⟨r.1, pos + 1 + r.2,
          [⟨if (atom || v.spec.code (pos + 1) == 48) = true then .octalEscape else .classOctal, pos,
            pos + 1 + r.2⟩]⟩ := by
  have one := octal_known high
  unfold Regex.octal octalValue
  dsimp only
  have test (n : Nat) : (decide (48 ≤ n) && decide (n ≤ 55)) = octalCode n := rfl
  simp only [test]
  by_cases zero : v.spec.code (pos + 1) = 48 ∧ Initial.digit (v.spec.code (pos + 2)) = false
  · rw [ite_eq_left zero, ite_eq_left (by simp [zero.1, zero.2])]
  rw [ite_eq_right zero, ite_eq_right (by simpa using zero)]
  cases two : octalCode (v.spec.code (pos + 2)) with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, octal_above two]
    rw [slice_step _ (Nat.lt_succ_self _) one, slice_done _ (Nat.le_refl _)]
    simp
  | true =>
    have in2 := octal_known (octal_below two).2
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, octal_below two, and_self]
    cases three : octalCode (v.spec.code (pos + 3)) with
    | false =>
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, octal_above three, and_false]
      rw [slice_step _ (by scalar_tac) (by scalar_tac), slice_step _ (by scalar_tac) (by scalar_tac),
        slice_done _ (by scalar_tac)]
      simp
    | true =>
      have in3 := octal_known (octal_below three).2
      simp only [Bool.and_true, octal_below three, and_self, and_true, decide_eq_true_eq]
      by_cases few : v.spec.code (pos + 1) ≤ 51
      · simp only [few, ↓reduceIte]
        rw [slice_step _ (by scalar_tac) (by scalar_tac),
          slice_step _ (by scalar_tac) (by scalar_tac),
          slice_step _ (by scalar_tac) (by scalar_tac), slice_done _ (by scalar_tac)]
        simp
      · simp only [few, ↓reduceIte]
        rw [slice_step _ (by scalar_tac) (by scalar_tac),
          slice_step _ (by scalar_tac) (by scalar_tac), slice_done _ (by scalar_tac)]
        simp

theorem tail_spec {v : View} (fits : v.Fits) (pos : Usize) (atom : Bool)
    (inside : pos.val + 1 < v.spec.size) (first second third : U32)
    (low : 48 ≤ first.val) (high : first.val ≤ 55) {log : Log} {s : Seen} (t : Tracks log s) :
    (do
      let value ← first - 48#u32
      let next ← pos + 2#usize
      let b ← octal_digit second
      let (value1, next1) ←
        if b
        then
          do
          let i ← value * 8#u32
          let i1 ← second - 48#u32
          let value2 ← i + i1
          let next2 ← next + 1#usize
          if first <= 51#u32
          then
            let b1 ← octal_digit third
            if b1
            then
              let i2 ← value2 * 8#u32
              let i3 ← third - 48#u32
              let value3 ← i2 + i3
              let next3 ← next2 + 1#usize
              ok (value3, next3)
            else ok (value2, next2)
          else ok (value2, next2)
        else ok (value, next)
      let fault ←
        if atom
        then ok Fault.OctalEscape
        else
          if first = 48#u32
          then ok Fault.OctalEscape
          else ok Fault.ClassOctal
      let log1 ← note log v fault pos next1
      ok (({ value := value1, next := next1 } : Point), log1)) ⦃ r after =>
        let q := octalValue first.val second.val third.val
        r.value.val = q.1 ∧ Done v s (pos.val + 1 + q.2)
          [⟨if (atom || first.val == 48) = true then .octalEscape else .classOctal, pos.val,
            pos.val + 1 + q.2⟩] r.next after ⦄ := by
  have room := fits.size
  have size := v.spec_size
  have fault : (if atom = true then ok Fault.OctalEscape else
      if first = 48#u32 then ok Fault.OctalEscape else ok Fault.ClassOctal : Result Fault) ⦃ f =>
        f.spec = if (atom || first.val == 48) = true then .octalEscape else .classOctal ⦄ := by
    cases atom with
    | true => exact (WP.spec_ok _).mpr rfl
    | false =>
      by_cases h : first = 48#u32
      · subst h
        exact (WP.spec_ok _).mpr rfl
      · have : first.val ≠ 48 := fun e => h (UScalar.eq_of_val_eq e)
        simp [h, this, Fault.spec]
  unfold octalValue
  step as ⟨value, hv⟩
  step as ⟨next, hn⟩
  simp only [octal_digit_eq, Std.bind_ok, Bool.and_eq_true, decide_eq_true_eq]
  by_cases two : 48 ≤ second.val ∧ second.val ≤ 55
  case neg =>
    simp only [two, ↓reduceIte, Std.bind_ok]
    step with fault as ⟨f, hf⟩
    step with note_spec t as ⟨after, h⟩
    rw [hf, hn] at h
    exact ⟨hv, hn, h⟩
  simp only [two, and_self, ↓reduceIte]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨value2, hv2⟩
  step as ⟨next2, hn2⟩
  have at2 : next2.val = pos.val + 1 + 2 := by scalar_tac
  have is2 : value2.val = (first.val - 48) * 8 + (second.val - 48) := by scalar_tac
  by_cases few : first.val ≤ 51
  case neg =>
    rw [ite_eq_right (show ¬ first ≤ 51#u32 by scalar_tac)]
    simp only [few, false_and, ↓reduceIte, Std.bind_ok]
    step with fault as ⟨f, hf⟩
    step with note_spec t as ⟨after, h⟩
    rw [hf, at2] at h
    exact ⟨is2, at2, h⟩
  rw [ite_eq_left (show first ≤ 51#u32 by scalar_tac)]
  simp only [few, true_and]
  by_cases three : 48 ≤ third.val ∧ third.val ≤ 55
  case neg =>
    simp only [three, ↓reduceIte, Std.bind_ok]
    step with fault as ⟨f, hf⟩
    step with note_spec t as ⟨after, h⟩
    rw [hf, at2] at h
    exact ⟨is2, at2, h⟩
  simp only [three, and_self, ↓reduceIte]
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨value3, hv3⟩
  step as ⟨next3, hn3⟩
  have at3 : next3.val = pos.val + 1 + 3 := by scalar_tac
  step with fault as ⟨f, hf⟩
  step with note_spec t as ⟨after, h⟩
  rw [hf, at3] at h
  exact ⟨by scalar_tac, at3, h⟩

theorem octal_spec {v : View} (fits : v.Fits) (pos : Usize) (atom : Bool)
    (low : 48 ≤ v.spec.code (pos.val + 1)) (high : v.spec.code (pos.val + 1) ≤ 55)
    {log : Log} {s : Seen} (t : Tracks log s) :
    octal v pos atom log ⦃ r after => r.value.val = (Regex.octal v.spec pos.val atom).value ∧
      Done v s (Regex.octal v.spec pos.val atom).next (Regex.octal v.spec pos.val atom).issues
        r.next after ⦄ := by
  have room := fits.size
  have size := v.spec_size
  have inside := octal_known high
  rw [octal_generates v pos.val atom high]
  unfold octal
  step as ⟨first, h1⟩
  step as ⟨second, h2⟩
  step as ⟨third, h3⟩
  rw [← h1, ← h2, ← h3]
  rw [← h1] at low high
  by_cases zero : first = 48#u32
  case neg =>
    rw [ite_eq_right zero, ite_eq_right (show ¬ (first.val = 48 ∧ Initial.digit second.val = false) from
      fun h => zero (UScalar.eq_of_val_eq h.1))]
    exact tail_spec fits pos atom inside first second third low high t
  rw [ite_eq_left zero]
  have same : first.val = 48 := by rw [zero]; rfl
  step as ⟨b, hb⟩
  rw [← hb]
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, same, and_self]
    step as ⟨next, hn⟩
    exact ⟨rfl, hn, t⟩
  | true =>
    rw [ite_eq_left rfl, ite_eq_right (show ¬ (first.val = 48 ∧ true = false) by simp)]
    exact tail_spec fits pos atom inside first second third low high t

def alpha (c : Nat) : Bool := (decide (65 ≤ c) && decide (c ≤ 90)) || (decide (97 ≤ c) && decide (c ≤ 122))

theorem alpha_eq (c : U32) :
    (if 65#u32 ≤ c then if c ≤ 90#u32 then ok true
      else if 97#u32 ≤ c then if c ≤ 122#u32 then ok true else ok false else ok false
      else if 97#u32 ≤ c then if c ≤ 122#u32 then ok true else ok false else ok false : Result Bool) =
      ok (alpha c.val) := by
  unfold alpha
  split_ifs <;> congr 1 <;> simp <;> scalar_tac

theorem control_generates (ctx : Regex.Context) (pos : Nat) (atom : Bool) :
    Regex.control ctx pos atom =
      if alpha (ctx.input.code (pos + 2)) = true then ⟨ctx.input.code (pos + 2) % 32, pos + 3, []⟩
      else if ctx.mode.wide = true then
        ⟨ctx.input.code (pos + 2), pos + 2, [⟨.controlEscape, pos, pos + 2⟩]⟩
      else if atom = true then ⟨92, pos + 1, []⟩
      else ⟨ctx.input.code (pos + 2), pos + 2, []⟩ := rfl

theorem control_spec {ctx : Context} (fits : ctx.input.Fits) (pos : Usize) (atom : Bool)
    (inside : pos.val + 1 < ctx.input.spec.size) {log : Log} {s : Seen} (t : Tracks log s) :
    control ctx pos atom log ⦃ r after =>
      r.value.val = (Regex.control ctx.spec pos.val atom).value ∧
      Done ctx.input s (Regex.control ctx.spec pos.val atom).next
        (Regex.control ctx.spec pos.val atom).issues r.next after ⦄ := by
  have room := fits.size
  have size := ctx.input.spec_size
  unfold control
  rw [control_generates]
  step as ⟨c, hc⟩
  change c.val = ctx.spec.input.code _ at hc
  rw [← hc, alpha_eq, Std.bind_ok]
  cases letter : alpha c.val with
  | true =>
    have known : pos.val + 2 < ctx.input.units.val.length := by
      apply code_at hc
      by_contra far
      have big : 0x110000 ≤ c.val := Nat.le_of_not_lt far
      simp only [alpha, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at letter
      scalar_tac
    simp only [↓reduceIte]
    step as ⟨i, hi⟩
    step as ⟨n, hn⟩
    exact ⟨hi, hn, t⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    step as ⟨w, hw⟩
    have mode : ctx.spec.mode.wide = w := hw.symm
    rw [mode]
    cases w with
    | true =>
      simp only [↓reduceIte]
      step as ⟨n, hn⟩
      step with note_spec t as ⟨after, h⟩
      rw [hn] at h
      exact ⟨hn, h⟩
    | false =>
      cases atom with
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        step as ⟨n, hn⟩
        exact ⟨rfl, hn, t⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        step as ⟨n, hn⟩
        exact ⟨hn, t⟩

def marks (c : Nat) : Bool :=
  (decide (39 ≤ c) && decide (c ≤ 43)) || (decide (91 ≤ c) && decide (c ≤ 94)) ||
    (decide (123 ≤ c) && decide (c ≤ 125))

theorem marks_table (c : Nat) (other : c ∉ [34, 36, 46, 47, 63]) :
    [39, 34, 94, 36, 47, 92, 46, 42, 43, 63, 40, 41, 91, 93, 123, 125, 124].contains c = marks c := by
  by_cases small : c < 128
  · have all : ∀ d < 128, d ∉ [34, 36, 46, 47, 63] →
        [39, 34, 94, 36, 47, 92, 46, 42, 43, 63, 40, 41, 91, 93, 123, 125, 124].contains d =
          marks d := by decide +kernel
    exact all c small other
  · have low : ∀ d ∈ [39, 34, 94, 36, 47, 92, 46, 42, 43, 63, 40, 41, 91, 93, 123, 125, 124],
        d < 128 := by decide
    have off : marks c = false := by
      simp only [marks, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      refine ⟨⟨.inr ?_, .inr ?_⟩, .inr ?_⟩ <;> scalar_tac
    rw [off, List.contains_eq_mem, decide_eq_false_iff_not]
    exact fun h => small (low c h)

@[step]
theorem escaped_literal_spec (c : U32) :
    escaped_literal c ⦃ r => r.map (·.val) = Regex.escapedLiteral c.val ⦄ := by
  unfold escaped_literal
  split
  any_goals exact (WP.spec_ok _).mpr (by decide)
  next h8 h9 h10 h11 h12 h13 h34 h36 h46 h47 h63 =>
    have a : c.val ≠ 98 := fun e => h8 (UScalar.eq_of_val_eq e)
    have b : c.val ≠ 116 := fun e => h9 (UScalar.eq_of_val_eq e)
    have d : c.val ≠ 110 := fun e => h10 (UScalar.eq_of_val_eq e)
    have e : c.val ≠ 118 := fun e => h11 (UScalar.eq_of_val_eq e)
    have f : c.val ≠ 102 := fun e => h12 (UScalar.eq_of_val_eq e)
    have g : c.val ≠ 114 := fun e => h13 (UScalar.eq_of_val_eq e)
    have i : c.val ≠ 34 := fun e => h34 (UScalar.eq_of_val_eq e)
    have j : c.val ≠ 36 := fun e => h36 (UScalar.eq_of_val_eq e)
    have k : c.val ≠ 46 := fun e => h46 (UScalar.eq_of_val_eq e)
    have l : c.val ≠ 47 := fun e => h47 (UScalar.eq_of_val_eq e)
    have m : c.val ≠ 63 := fun e => h63 (UScalar.eq_of_val_eq e)
    have table : Regex.escapedLiteral c.val =
        if [39, 34, 94, 36, 47, 92, 46, 42, 43, 63, 40, 41, 91, 93, 123, 125, 124].contains c.val
          then some c.val else none := by
      unfold Regex.escapedLiteral
      split <;> first
        | rfl
        | contradiction
    rw [table]
    clear table
    have same := marks_table c.val (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
    rw [same]
    clear * -
    unfold marks
    split_ifs <;> first
      | exact (WP.spec_ok _).mpr rfl
      | (exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *; scalar_tac)

def plainAt (ctx : Regex.Context) (pos c : Nat) : Regex.Read Nat :=
  if c = 56 ∨ c = 57 then ⟨c, pos + 2, [⟨.classDecimal, pos, pos + 2⟩]⟩
  else match Regex.escapedLiteral c with
    | some value => ⟨value, pos + 2, []⟩
    | none => if ctx.mode.wide = true then ⟨c, pos + 2, [⟨.identityEscape, pos, pos + 2⟩]⟩
      else ⟨c, pos + 2, []⟩

theorem plain_spec {ctx : Context} (fits : ctx.input.Fits) (pos : Usize)
    (inside : pos.val < ctx.input.spec.size) (c : U32) {log : Log} {s : Seen} (t : Tracks log s) :
    plain ctx pos c log ⦃ r after => r.value.val = (plainAt ctx.spec pos.val c.val).value ∧
      Done ctx.input s (plainAt ctx.spec pos.val c.val).next
        (plainAt ctx.spec pos.val c.val).issues r.next after ⦄ := by
  have room := fits.size
  have size := ctx.input.spec_size
  unfold plain plainAt
  step as ⟨n, hn⟩
  split
  · rw [ite_eq_left (by decide)]
    simp only [Std.bind_ok, ↓reduceIte]
    step with note_spec t as ⟨after, h⟩
    rw [hn] at h
    exact ⟨hn, h⟩
  · rw [ite_eq_left (by decide)]
    simp only [Std.bind_ok, ↓reduceIte]
    step with note_spec t as ⟨after, h⟩
    rw [hn] at h
    exact ⟨hn, h⟩
  next d a b =>
  rw [ite_eq_right (show ¬ (c.val = 56 ∨ c.val = 57) from fun h =>
    h.elim (fun e => a (UScalar.eq_of_val_eq e)) (fun e => b (UScalar.eq_of_val_eq e)))]
  simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
  step as ⟨o, ho⟩
  rw [← ho]
  cases o with
  | some value => exact (WP.spec_ok _).mpr ⟨rfl, hn, t⟩
  | none =>
    simp only [Option.map_none]
    step as ⟨w, hw⟩
    have mode : ctx.spec.mode.wide = w := hw.symm
    rw [mode]
    cases w with
    | true =>
      simp only [↓reduceIte]
      step with note_spec t as ⟨after, h⟩
      rw [hn] at h
      exact ⟨hn, h⟩
    | false => exact (WP.spec_ok _).mpr ⟨rfl, hn, t⟩

theorem character_generates (ctx : Regex.Context) (pos : Nat) (atom : Bool) :
    Regex.characterEscape ctx pos atom =
      let c := ctx.input.code (pos + 1)
      if c = 99 then Regex.control ctx pos atom
      else if c = 117 ∨ c = 120 then Regex.hexEscape ctx pos
      else if octalCode c = true then Regex.octal ctx.input pos atom
      else plainAt ctx pos c := by
  unfold Regex.characterEscape plainAt octalCode
  simp only [beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  split_ifs <;> try rfl
  all_goals
    generalize Regex.escapedLiteral (ctx.input.code (pos + 1)) = o
    cases o <;> simp_all

@[step]
theorem character_escape_spec {ctx : Context} (fits : ctx.input.Fits) (pos : Usize) (atom : Bool)
    (inside : pos.val < ctx.input.spec.size) {log : Log} {s : Seen} (t : Tracks log s) :
    character_escape ctx pos atom log ⦃ r after =>
      r.value.val = (Regex.characterEscape ctx.spec pos.val atom).value ∧
      Done ctx.input s (Regex.characterEscape ctx.spec pos.val atom).next
        (Regex.characterEscape ctx.spec pos.val atom).issues r.next after ⦄ := by
  have size := ctx.input.spec_size
  unfold character_escape
  rw [character_generates]
  step as ⟨c, hc⟩
  change c.val = ctx.spec.input.code _ at hc
  rw [← hc]
  have next_ (h : c.val < Regex.beyond) : pos.val + 1 < ctx.input.spec.size := by
    rw [size]
    exact code_at hc h
  by_cases a : c.val = 99
  · have k := next_ (by rw [a]; decide)
    rw [show c = 99#u32 from UScalar.eq_of_val_eq a]
    exact control_spec fits pos atom k t
  by_cases b : c.val = 117
  · rw [show c = 117#u32 from UScalar.eq_of_val_eq b]
    exact hex_escape_spec fits pos (Nat.le_of_lt inside) t
  by_cases d : c.val = 120
  · rw [show c = 120#u32 from UScalar.eq_of_val_eq d]
    exact hex_escape_spec fits pos (Nat.le_of_lt inside) t
  simp only [a, b, d, or_self, ↓reduceIte]
  split
  · exact absurd (by decide) a
  · exact absurd (by decide) b
  · exact absurd (by decide) d
  cases oct : octalCode c.val with
  | true =>
    have range_ := octal_below oct
    rw [ite_eq_left (show 48#u32 ≤ c by scalar_tac), ite_eq_left (show c ≤ 55#u32 by scalar_tac)]
    simp only [↓reduceIte]
    exact octal_spec fits pos atom (by change _ ≤ ctx.spec.input.code _; rw [← hc]; exact range_.1)
      (by change ctx.spec.input.code _ ≤ _; rw [← hc]; exact range_.2) t
  | false =>
    have range_ := octal_above oct
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · scalar_tac
    · exact plain_spec fits pos inside c t
    · exact plain_spec fits pos inside c t

end seedbed_typescript.check.regex.escape
