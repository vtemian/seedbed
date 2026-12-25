import Proofs.TypeScript.Check.RegexEscape
import Proofs.TypeScript.Check.RegexProperty
import Spec.TypeScript.Regex.Ranges
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.regex.ranges

open Spec.TypeScript
open view log context hex property escape

structure Holds (v : View) (s : Seen) (p : Regex.Read (Option Nat)) (a : Atom) (after : Log) :
    Prop where
  value : a.character.map (·.val) = p.value
  done : Done v s p.next p.issues a.next after

theorem eq_of {c : U32} {u : U32} (h : c.val = u.val) : c = u := UScalar.eq_of_val_eq h

theorem beq_of (c u : U32) : (c.val == u.val) = decide (c = u) := by
  rw [Bool.eq_iff_iff]
  simp [UScalar.eq_equiv]

theorem bne_of (c u : U32) : (c.val != u.val) = (c != u) := by
  rw [Bool.eq_iff_iff]
  simp [UScalar.eq_equiv]

theorem class_atom_spec {ctx : Context} (fits : ctx.input.Fits) (pos : Usize)
    (inside : pos.val < ctx.input.spec.size) {log : Log} {s : Seen} (t : Tracks log s) :
    class_atom ctx pos log ⦃ r after =>
      Holds ctx.input s (Regex.classAtom ctx.spec pos.val) r after ⦄ := by
  have room := fits.size
  have size := ctx.input.spec_size
  unfold class_atom Regex.classAtom known
  rw [show ctx.spec.input = ctx.input.spec from rfl]
  dsimp only
  step as ⟨c, hc⟩
  rw [← hc]
  have test : (c.val != 92) = (c != 92#u32) := bne_of c 92#u32
  rw [test]
  cases c != 92#u32 with
  | true =>
    simp only [↓reduceIte]
    step with source_point_spec fits pos (Nat.le_of_lt inside) as ⟨p, h1, h2⟩
    exact ⟨congrArg some h1, h2, t⟩
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  step as ⟨i1, h1⟩
  step as ⟨n, hn⟩
  by_cases last : pos.val + 1 ≥ ctx.input.spec.size
  · rw [ite_eq_left (show i1 ≥ n by scalar_tac), ite_eq_left last]
    step with note_spec t as ⟨after, h⟩
    rw [h1] at h
    exact ⟨rfl, h1, h⟩
  rw [ite_eq_right (show ¬ i1 ≥ n by scalar_tac), ite_eq_right last]
  step as ⟨d, hd⟩
  rw [← hd]
  have test : (d.val == 45) = decide (d = 45#u32) := beq_of d 45#u32
  rw [test]
  by_cases dash : d = 45#u32
  · rw [ite_eq_left dash, ite_eq_left (decide_eq_true dash)]
    step as ⟨i, hi⟩
    exact ⟨rfl, hi, t⟩
  rw [ite_eq_right dash, ite_eq_right (by simpa using dash)]
  step with class_escape_spec fits pos inside t as ⟨o, log1, h⟩
  cases found : Regex.classEscape ctx.spec pos.val with
  | some p =>
    rw [found] at h
    cases o with
    | none => exact h.elim
    | some f => exact (WP.spec_ok _).mpr ⟨rfl, h.done⟩
  | none =>
    rw [found] at h
    cases o with
    | some f => exact h.elim
    | none =>
      rw [show log1 = log from h]
      step with character_escape_spec fits pos false inside t as ⟨p, after, g1, g2⟩
      exact ⟨congrArg some g1, g2⟩

theorem class_exit_spec (v : View) (pos : Usize) :
    class_exit v pos ⦃ r => r = Regex.classExit v.spec pos.val ⦄ := by
  unfold class_exit Regex.classExit
  step as ⟨n, hn⟩
  by_cases far : pos.val ≥ v.spec.size
  · rw [ite_eq_left (by scalar_tac), decide_eq_true far]
    exact (WP.spec_ok _).mpr rfl
  · rw [ite_eq_right (by scalar_tac), decide_eq_false far]
    step as ⟨c, hc⟩
    rw [← hc]
    exact (beq_of c 93#u32).symm

def reversedAt (a b : Option Nat) : Bool :=
  match a, b with
  | some a, some b => decide (a < Regex.beyond) && decide (b < a)
  | _, _ => false

theorem reversed_spec (a b : Option U32) :
    reversed a b ⦃ r => r = reversedAt (a.map (·.val)) (b.map (·.val)) ⦄ := by
  unfold reversed
  cases a with
  | none => exact (WP.spec_ok _).mpr rfl
  | some a =>
    cases b with
    | none => exact (WP.spec_ok _).mpr rfl
    | some b =>
      have top_ := beyond_val
      unfold reversedAt
      dsimp only [Option.map_some]
      by_cases low : a.val < Regex.beyond
      · rw [ite_eq_left (by scalar_tac), decide_eq_true low]
        exact (WP.spec_ok _).mpr rfl
      · rw [ite_eq_right (by scalar_tac), decide_eq_false low]
        exact (WP.spec_ok _).mpr rfl

theorem endpoint_spec {ctx : Context} {pos : Usize} {a : Atom} {p : Regex.Read (Option Nat)}
    {log : Log} {s : Seen} (h : Holds ctx.input s p a log) :
    endpoint ctx pos a log ⦃ after => Tracks after (s.note ctx.input.spec
      (Regex.endpointIssues ctx.spec pos.val p)) ⦄ := by
  unfold endpoint Regex.endpointIssues
  step as ⟨w, hw⟩
  rw [show ctx.spec.mode.wide = w from hw.symm, ← h.value]
  cases w with
  | false => exact (WP.spec_ok _).mpr h.done.log
  | true =>
    cases character : a.character with
    | some c =>
      simp only [↓reduceIte, Option.map_some,
        Option.isNone_some, Bool.and_false, Bool.false_eq_true]
      exact (WP.spec_ok _).mpr h.done.log
    | none =>
      simp only [↓reduceIte, Option.map_none,
        Option.isNone_none, Bool.and_true]
      step with note_spec h.done.log as ⟨after, g⟩
      rw [← Seen.note_append, h.done.next] at g
      exact g

theorem item_generates (ctx : Regex.Context) (pos : Nat) :
    Regex.rangeItem ctx pos =
      let lo := Regex.classAtom ctx pos
      if (ctx.input.code lo.next != 45) = true then ⟨(), lo.next, lo.issues⟩
      else if Regex.classExit ctx.input (lo.next + 1) = true then ⟨(), lo.next + 1, lo.issues⟩
      else
        let hi := Regex.classAtom ctx (lo.next + 1)
        ⟨(), hi.next, Regex.endpointIssues ctx pos lo ++ Regex.endpointIssues ctx (lo.next + 1) hi ++
          if reversedAt lo.value hi.value = true then [⟨.reversedRange, pos, hi.next⟩] else []⟩ := by
  unfold Regex.rangeItem reversedAt
  dsimp only
  cases (Regex.classAtom ctx pos).value <;>
    cases (Regex.classAtom ctx ((Regex.classAtom ctx pos).next + 1)).value <;> rfl

theorem range_item_spec {ctx : Context} (fits : ctx.input.Fits) (pos : Usize)
    (inside : pos.val < ctx.input.spec.size) {log : Log} {s : Seen} (t : Tracks log s) :
    range_item ctx pos log ⦃ next after =>
      Done ctx.input s (Regex.rangeItem ctx.spec pos.val).next
        (Regex.rangeItem ctx.spec pos.val).issues next after ⦄ := by
  have room := fits.size
  have size := ctx.input.spec_size
  unfold range_item
  rw [item_generates]
  dsimp only
  step with class_atom_spec fits pos inside t as ⟨low, log1, h1⟩
  rw [← h1.done.next, show ctx.spec.input = ctx.input.spec from rfl]
  step as ⟨c, hc⟩
  rw [← hc, show (c.val != 45) = (c != 45#u32) from bne_of c 45#u32]
  by_cases dash : c = 45#u32
  case neg =>
    rw [ite_eq_left (bne_iff_ne.mpr dash), ite_eq_left (bne_iff_ne.mpr dash)]
    exact (WP.spec_ok _).mpr ⟨rfl, h1.done.log⟩
  subst dash
  have more := code_at hc (by decide)
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step as ⟨second, h2⟩
  step with class_exit_spec as ⟨b, hb⟩
  rw [← h2, ← hb]
  cases b with
  | true => exact (WP.spec_ok _).mpr ⟨rfl, h1.done.log⟩
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  have next_ : second.val < ctx.input.spec.size := by
    by_contra far
    rw [Regex.classExit, decide_eq_true (Nat.le_of_not_lt far)] at hb
    simp at hb
  step with endpoint_spec h1 as ⟨log2, t2⟩
  step with class_atom_spec fits second next_ t2 as ⟨high, log3, h3⟩
  step with endpoint_spec h3 as ⟨log4, t4⟩
  rw [← Seen.note_append] at t4
  rw [← h1.value, ← h3.value, ← h3.done.next]
  step with reversed_spec as ⟨b1, hb1⟩
  rw [← hb1]
  cases b1 with
  | true =>
    simp only [↓reduceIte]
    step with note_spec t4 as ⟨after, g⟩
    rw [← Seen.note_append] at g
    exact ⟨rfl, g⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
    exact (WP.spec_ok _).mpr ⟨rfl, t4⟩

theorem class_ranges_loop_spec {ctx : Context} (fits : ctx.input.Fits) (fuel : Nat) :
    ∀ (pos : Usize) (log : Log) (s : Seen), ctx.input.spec.size - pos.val ≤ fuel → Tracks log s →
      class_ranges_loop ctx.input ctx.mode ctx.named log ctx.input pos ⦃ next after =>
        Done ctx.input s (Regex.ranges ctx.spec pos.val).next
          (Regex.ranges ctx.spec pos.val).issues next after ⦄ := by
  have room := fits.size
  have size := ctx.input.spec_size
  induction fuel with
  | zero =>
    intro pos log s left t
    rw [class_ranges_loop.eq_def, Regex.ranges.eq_def, show ctx.spec.input = ctx.input.spec from rfl,
      dite_eq_right (by scalar_tac)]
    step as ⟨n, hn⟩
    rw [ite_eq_right (by scalar_tac)]
    step with missing_spec t as ⟨after, h⟩
    exact ⟨rfl, h⟩
  | succ fuel ih =>
    intro pos log s left t
    rw [class_ranges_loop.eq_def, Regex.ranges.eq_def, show ctx.spec.input = ctx.input.spec from rfl]
    step as ⟨n, hn⟩
    by_cases more : pos.val < ctx.input.spec.size
    case neg =>
      rw [ite_eq_right (by scalar_tac), dite_eq_right more]
      step with missing_spec t as ⟨after, h⟩
      exact ⟨rfl, h⟩
    rw [ite_eq_left (by scalar_tac), dite_eq_left more]
    step as ⟨c, hc⟩
    rw [← hc]
    by_cases close_ : c = 93#u32
    · subst close_
      rw [ite_eq_left rfl, ite_eq_left (show ((93#u32 : U32).val == 93) = true from rfl)]
      step as ⟨i, hi⟩
      exact ⟨hi, t⟩
    rw [ite_eq_right close_, ite_eq_right (show ¬ (c.val == 93) = true from
      fun e => close_ (UScalar.eq_of_val_eq (beq_iff_eq.mp e)))]
    dsimp only
    have item := range_item_spec fits pos more t
    step with item as ⟨next, log1, h⟩
    have done : ∀ (i : Usize), i.val = max (pos.val + 1) next.val →
        class_ranges_loop ctx.input ctx.mode ctx.named log1 ctx.input i ⦃ next after =>
          Done ctx.input s
            (Regex.ranges ctx.spec (max (pos.val + 1) (Regex.rangeItem ctx.spec pos.val).next)).next
            ((Regex.rangeItem ctx.spec pos.val).issues ++ (Regex.ranges ctx.spec
              (max (pos.val + 1) (Regex.rangeItem ctx.spec pos.val).next)).issues) next after ⦄ := by
      intro i hi
      rw [← h.next, ← hi]
      apply WP.spec_mono (ih i log1 _ (by scalar_tac) h.log)
      rintro ⟨a, b⟩ g
      exact ⟨g.next, by rw [Seen.note_append]; exact g.log⟩
    by_cases forward : next > pos
    · rw [ite_eq_left forward]
      exact done next (by scalar_tac)
    · rw [ite_eq_right forward]
      step as ⟨i, hi⟩
      exact done i (by scalar_tac)

@[step]
theorem class_ranges_spec {ctx : Context} (fits : ctx.input.Fits) (start : Usize)
    (inside : start.val < ctx.input.spec.size) {log : Log} {s : Seen} (t : Tracks log s) :
    class_ranges ctx start log ⦃ next after =>
      Done ctx.input s (Regex.classRanges ctx.spec start.val).next
        (Regex.classRanges ctx.spec start.val).issues next after ⦄ := by
  have room := fits.size
  have size := ctx.input.spec_size
  unfold class_ranges Regex.classRanges
  dsimp only
  step as ⟨c, hc⟩
  change c.val = ctx.spec.input.code _ at hc
  rw [← hc, show (c.val == 94) = decide (c = 94#u32) from beq_of c 94#u32]
  by_cases invert : c = 94#u32
  · rw [ite_eq_left invert, ite_eq_left (decide_eq_true invert)]
    step as ⟨pos, hp⟩
    rw [← hp]
    exact class_ranges_loop_spec fits _ pos log s (Nat.le_refl _) t
  · rw [ite_eq_right invert, ite_eq_right (by simpa using invert)]
    step as ⟨pos, hp⟩
    rw [← hp]
    exact class_ranges_loop_spec fits _ pos log s (Nat.le_refl _) t

end seedbed_typescript.check.regex.ranges
