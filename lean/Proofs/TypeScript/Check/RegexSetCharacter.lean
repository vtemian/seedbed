import Proofs.TypeScript.Check.RegexRanges
import Spec.TypeScript.Regex.SetCharacter
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.regex.set_character

open Spec.TypeScript
open view log context hex property escape ranges

def within (runs : List (Nat × Nat)) (c : Nat) : Bool :=
  runs.any fun r => decide (r.1 ≤ c) && decide (c ≤ r.2)

theorem table_within {table : List Nat} {runs : List (Nat × Nat)}
    (low : (List.range 256).all (fun c => table.contains c == within runs c) = true)
    (small : table.all (fun c => decide (c < 256)) = true)
    (short : runs.all (fun r => decide (r.2 < 256)) = true) (c : Nat) :
    table.contains c = within runs c := by
  by_cases h : c < 256
  · exact beq_iff_eq.mp (List.all_eq_true.mp low c (List.mem_range.mpr h))
  · have a : table.contains c = false := by
      rw [Bool.eq_false_iff]
      intro hit
      exact h (of_decide_eq_true (List.all_eq_true.mp small c (List.contains_iff_mem.mp hit)))
    have b : within runs c = false := by
      rw [Bool.eq_false_iff]
      intro hit
      obtain ⟨r, hr, g⟩ := List.any_eq_true.mp hit
      rw [Bool.and_eq_true] at g
      have top_ := of_decide_eq_true (List.all_eq_true.mp short r hr)
      exact h (Nat.lt_of_le_of_lt (of_decide_eq_true g.2) top_)
    rw [a, b]

theorem escaped_punctuation_spec (c : U32) :
    escaped_punctuation c ⦃ r => r = Regex.escapedPunctuation.contains c.val ⦄ := by
  rw [table_within (runs := [(33, 33), (35, 35), (37, 38), (44, 45), (58, 62), (64, 64), (96, 96),
    (126, 126)]) (by decide +kernel) (by decide) (by decide)]
  unfold escaped_punctuation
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
    have b1 : c.val ≠ 33 := fun e => a1 (UScalar.eq_of_val_eq e)
    have b2 : c.val ≠ 35 := fun e => a2 (UScalar.eq_of_val_eq e)
    have b3 : c.val ≠ 37 := fun e => a3 (UScalar.eq_of_val_eq e)
    have b4 : c.val ≠ 38 := fun e => a4 (UScalar.eq_of_val_eq e)
    have b5 : c.val ≠ 44 := fun e => a5 (UScalar.eq_of_val_eq e)
    have b6 : c.val ≠ 45 := fun e => a6 (UScalar.eq_of_val_eq e)
    have b7 : c.val ≠ 64 := fun e => a7 (UScalar.eq_of_val_eq e)
    have b8 : c.val ≠ 96 := fun e => a8 (UScalar.eq_of_val_eq e)
    have b9 : c.val ≠ 126 := fun e => a9 (UScalar.eq_of_val_eq e)
    clear a1 a2 a3 a4 a5 a6 a7 a8 a9
    split_ifs <;> rw [WP.spec_ok] <;> symm <;>
      simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        decide_eq_false_iff_not] <;> scalar_tac

theorem reserved_double_spec (c : U32) :
    reserved_double c ⦃ r => r = Regex.reservedDouble.contains c.val ⦄ := by
  rw [table_within (runs := [(33, 33), (35, 35), (37, 38), (42, 44), (46, 46), (58, 64), (96, 96),
    (126, 126)]) (by decide +kernel) (by decide) (by decide)]
  unfold reserved_double
  split
  · exact (WP.spec_ok _).mpr (by decide)
  · exact (WP.spec_ok _).mpr (by decide)
  · exact (WP.spec_ok _).mpr (by decide)
  · exact (WP.spec_ok _).mpr (by decide)
  · exact (WP.spec_ok _).mpr (by decide)
  · exact (WP.spec_ok _).mpr (by decide)
  · exact (WP.spec_ok _).mpr (by decide)
  next a1 a2 a3 a4 a5 a6 a7 =>
    have b1 : c.val ≠ 33 := fun e => a1 (UScalar.eq_of_val_eq e)
    have b2 : c.val ≠ 35 := fun e => a2 (UScalar.eq_of_val_eq e)
    have b3 : c.val ≠ 37 := fun e => a3 (UScalar.eq_of_val_eq e)
    have b4 : c.val ≠ 38 := fun e => a4 (UScalar.eq_of_val_eq e)
    have b5 : c.val ≠ 46 := fun e => a5 (UScalar.eq_of_val_eq e)
    have b6 : c.val ≠ 96 := fun e => a6 (UScalar.eq_of_val_eq e)
    have b7 : c.val ≠ 126 := fun e => a7 (UScalar.eq_of_val_eq e)
    clear a1 a2 a3 a4 a5 a6 a7
    split_ifs <;> rw [WP.spec_ok] <;> symm <;>
      simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        decide_eq_false_iff_not] <;> scalar_tac

theorem syntax_character_spec (c : U32) :
    syntax_character c ⦃ r => r = [47, 40, 41, 91, 93, 123, 125, 45, 124].contains c.val ⦄ := by
  rw [table_within (runs := [(40, 41), (45, 45), (47, 47), (91, 91), (93, 93), (123, 125)])
    (by decide +kernel) (by decide) (by decide)]
  unfold syntax_character
  split
  · exact (WP.spec_ok _).mpr (by decide)
  · exact (WP.spec_ok _).mpr (by decide)
  · exact (WP.spec_ok _).mpr (by decide)
  · exact (WP.spec_ok _).mpr (by decide)
  · exact (WP.spec_ok _).mpr (by decide)
  · exact (WP.spec_ok _).mpr (by decide)
  next a1 a2 a3 a4 a5 a6 =>
    have b1 : c.val ≠ 40 := fun e => a1 (UScalar.eq_of_val_eq e)
    have b2 : c.val ≠ 41 := fun e => a2 (UScalar.eq_of_val_eq e)
    have b3 : c.val ≠ 45 := fun e => a3 (UScalar.eq_of_val_eq e)
    have b4 : c.val ≠ 47 := fun e => a4 (UScalar.eq_of_val_eq e)
    have b5 : c.val ≠ 91 := fun e => a5 (UScalar.eq_of_val_eq e)
    have b6 : c.val ≠ 93 := fun e => a6 (UScalar.eq_of_val_eq e)
    clear a1 a2 a3 a4 a5 a6
    split_ifs <;> rw [WP.spec_ok] <;> symm <;>
      simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        decide_eq_false_iff_not] <;> scalar_tac

structure Reads (v : View) (s : Seen) (p : Regex.Read Nat) (found : Point) (after : Log) :
    Prop where
  value : found.value.val = p.value
  done : Done v s p.next p.issues found.next after

theorem source_issues (ctx : Regex.Context) (pos : Nat) : (ctx.sourcePoint pos).issues = [] := by
  unfold Regex.Context.sourcePoint
  split <;> rfl

theorem source_reads {ctx : Context} (fits : ctx.input.Fits) (pos : Usize)
    (inside : pos.val < ctx.input.spec.size) {log : Log} {s : Seen} (t : Tracks log s) :
    (do
      let p ← source_point ctx pos
      ok (p, log)) ⦃ r after =>
        Reads ctx.input s (ctx.spec.sourcePoint pos.val) r after ⦄ := by
  step with source_point_spec fits pos (Nat.le_of_lt inside) as ⟨p, h1, h2⟩
  exact ⟨h1, h2, by rw [source_issues]; exact t⟩

@[step]
theorem set_character_spec {ctx : Context} (fits : ctx.input.Fits) (pos : Usize)
    (inside : pos.val < ctx.input.spec.size) {log : Log} {s : Seen} (t : Tracks log s) :
    set_character ctx pos log ⦃ r after =>
      Reads ctx.input s (Regex.setCharacter ctx.spec pos.val) r after ⦄ := by
  have room := fits.size
  have size := ctx.input.spec_size
  have top_ := beyond_val
  unfold set_character Regex.setCharacter
  rw [show ctx.spec.input = ctx.input.spec from rfl]
  dsimp only
  step as ⟨c, hc⟩
  rw [← hc, ← top_, show (c.val == BEYOND.val) = decide (c = BEYOND) from beq_of c BEYOND]
  by_cases out : c = BEYOND
  · rw [ite_eq_left out, ite_eq_left (decide_eq_true out)]
    exact (WP.spec_ok _).mpr ⟨rfl, rfl, t⟩
  rw [ite_eq_right out, ite_eq_right (show ¬ decide (c = BEYOND) = true by simpa using out)]
  step as ⟨later, hl⟩
  rw [← hl, show (c.val == 92) = decide (c = 92#u32) from beq_of c 92#u32]
  by_cases slash : c = 92#u32
  · rw [ite_eq_left slash, ite_eq_left (decide_eq_true slash)]
    step with escaped_punctuation_spec as ⟨b, hb⟩
    rw [← hb]
    cases b with
    | true =>
      simp only [↓reduceIte]
      step as ⟨i, hi⟩
      exact ⟨rfl, hi, t⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      step with character_escape_spec fits pos false inside t as ⟨p, after, g1, g2⟩
      exact ⟨g1, g2⟩
  rw [ite_eq_right slash, ite_eq_right (show ¬ decide (c = 92#u32) = true by simpa using slash)]
  have rest : (do
      let b ← syntax_character c
      if b then do
        let i ← pos + 1#usize
        let log1 ← note log ctx.input Fault.Unexpected pos i
        ok (({ value := c, next := i } : Point), log1)
      else do
        let p ← source_point ctx pos
        ok (p, log)) ⦃ r after => Reads ctx.input s
          (if [47, 40, 41, 91, 93, 123, 125, 45, 124].contains c.val = true then
            ⟨c.val, pos.val + 1, [⟨.unexpected, pos.val, pos.val + 1⟩]⟩
          else ctx.spec.sourcePoint pos.val) r after ⦄ := by
    step with syntax_character_spec as ⟨b, hb⟩
    rw [← hb]
    cases b with
    | true =>
      simp only [↓reduceIte]
      step as ⟨i, hi⟩
      step with note_spec t as ⟨after, h⟩
      rw [hi] at h
      exact ⟨rfl, hi, h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact source_reads fits pos inside t
  rw [show (c.val == later.val) = decide (c = later) from beq_of c later]
  by_cases twice : c = later
  · rw [ite_eq_left twice, decide_eq_true twice, Bool.true_and]
    step with reserved_double_spec as ⟨b, hb⟩
    rw [← hb]
    cases b with
    | true =>
      simp only [↓reduceIte]
      step as ⟨i, hi⟩
      step with note_spec t as ⟨after, h⟩
      rw [hi] at h
      exact ⟨rfl, hi, h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact rest
  · rw [ite_eq_right twice, decide_eq_false twice, Bool.false_and,
      ite_eq_right (Bool.false_ne_true)]
    exact rest

theorem count_test (strings : Bool) (count : Usize) :
    (if strings = true then ok true else ok (count != 1#usize) : Result Bool) =
      ok (strings || count.val != 1) := by
  rw [show (count.val != 1) = (count != 1#usize) by
    rw [Bool.eq_iff_iff]
    simp [UScalar.eq_equiv]]
  cases strings <;> simp

theorem string_contents_loop_spec {ctx : Context} (fits : ctx.input.Fits) (fuel : Nat) :
    ∀ (pos count : Usize) (strings : Bool) (log : Log) (s : Seen),
      ctx.input.spec.size - pos.val ≤ fuel → count.val ≤ pos.val → Tracks log s →
      string_contents_loop ctx.input ctx.mode ctx.named log ctx.input pos count strings ⦃ r =>
        r.1 = (Regex.stringContents ctx.spec pos.val count.val strings).value ∧
        Done ctx.input s (Regex.stringContents ctx.spec pos.val count.val strings).next
          (Regex.stringContents ctx.spec pos.val count.val strings).issues r.2.1 r.2.2 ⦄ := by
  have room := fits.size
  have size := ctx.input.spec_size
  induction fuel with
  | zero =>
    intro pos count strings log s left few t
    rw [string_contents_loop.eq_def, Regex.stringContents.eq_def,
      show ctx.spec.input = ctx.input.spec from rfl, dite_eq_right (by scalar_tac)]
    step as ⟨n, hn⟩
    rw [ite_eq_right (by scalar_tac)]
    step with missing_spec t as ⟨after, h⟩
    exact ⟨rfl, h⟩
  | succ fuel ih =>
    intro pos count strings log s left few t
    rw [string_contents_loop.eq_def, Regex.stringContents.eq_def,
      show ctx.spec.input = ctx.input.spec from rfl]
    step as ⟨n, hn⟩
    by_cases more : pos.val < ctx.input.spec.size
    case neg =>
      rw [ite_eq_right (by scalar_tac), dite_eq_right more]
      step with missing_spec t as ⟨after, h⟩
      exact ⟨rfl, h⟩
    rw [ite_eq_left (by scalar_tac), dite_eq_left more]
    step as ⟨c, hc⟩
    rw [← hc, show (c.val == 125) = decide (c = 125#u32) from beq_of c 125#u32,
      show (c.val == 124) = decide (c = 124#u32) from beq_of c 124#u32]
    simp only [count_test, Std.bind_ok]
    by_cases close_ : c = 125#u32
    · rw [ite_eq_left close_, ite_eq_left (decide_eq_true close_)]
      step as ⟨i, hi⟩
      exact ⟨hi, t⟩
    rw [ite_eq_right close_, ite_eq_right (show ¬ decide (c = 125#u32) = true by simpa using close_)]
    by_cases bar : c = 124#u32
    · rw [ite_eq_left bar, ite_eq_left (decide_eq_true bar)]
      step as ⟨i, hi⟩
      rw [← hi]
      exact ih i 0#usize _ log s (by scalar_tac) (Nat.zero_le _) t
    rw [ite_eq_right bar, ite_eq_right (show ¬ decide (c = 124#u32) = true by simpa using bar)]
    have item := set_character_spec fits pos more t
    step with item as ⟨p, log1, h⟩
    step as ⟨count1, hcount⟩
    have done : ∀ (i : Usize), i.val = max (pos.val + 1) p.next.val →
        string_contents_loop ctx.input ctx.mode ctx.named log1 ctx.input i count1 strings ⦃ r =>
          let tail := Regex.stringContents ctx.spec
            (max (pos.val + 1) (Regex.setCharacter ctx.spec pos.val).next) (count.val + 1) strings
          r.1 = tail.value ∧ Done ctx.input s tail.next
            ((Regex.setCharacter ctx.spec pos.val).issues ++ tail.issues) r.2.1 r.2.2 ⦄ := by
      intro i hi
      dsimp only
      rw [← h.done.next, ← hi, ← hcount]
      apply WP.spec_mono (ih i count1 strings log1 _ (by scalar_tac) (by scalar_tac) h.done.log)
      rintro ⟨a, b, d⟩ ⟨g1, g⟩
      exact ⟨g1, g.next, by rw [Seen.note_append]; exact g.log⟩
    by_cases forward : p.next > pos
    · rw [ite_eq_left forward]
      exact done p.next (by scalar_tac)
    · rw [ite_eq_right forward]
      step as ⟨i, hi⟩
      exact done i (by scalar_tac)

@[step]
theorem string_disjunction_spec {ctx : Context} (fits : ctx.input.Fits) (pos : Usize)
    (inside : pos.val < ctx.input.spec.size) {log : Log} {s : Seen} (t : Tracks log s) :
    string_disjunction ctx pos log ⦃ r after =>
      Gives ctx.input s (Regex.stringDisjunction ctx.spec pos.val) r after ⦄ := by
  have room := fits.size
  have size := ctx.input.spec_size
  unfold string_disjunction Regex.stringDisjunction
  step as ⟨c, hc⟩
  change c.val = ctx.spec.input.code _ at hc
  rw [← hc, show (c.val == 123) = decide (c = 123#u32) from beq_of c 123#u32]
  by_cases brace : c = 123#u32
  · subst brace
    have more := code_at hc (by decide)
    rw [ite_eq_left rfl, ite_eq_left (decide_eq_true rfl)]
    step as ⟨i, hi⟩
    rw [← hi]
    unfold string_contents
    step with string_contents_loop_spec fits _ i 0#usize false log s (Nat.le_refl _)
      (Nat.zero_le _) t as ⟨a, b, d, h1, h2⟩
    exact ⟨h1, h2⟩
  · rw [ite_eq_right brace, ite_eq_right (by simpa using brace)]
    step as ⟨i, hi⟩
    step with note_spec t as ⟨after, h⟩
    rw [hi] at h
    exact ⟨rfl, hi, h⟩

end seedbed_typescript.check.regex.set_character
