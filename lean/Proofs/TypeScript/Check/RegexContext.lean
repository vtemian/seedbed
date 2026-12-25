import Proofs.TypeScript.Check.RegexLog
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.regex.context

open Spec.TypeScript
open view log

def Mode.spec : Mode → Regex.Mode
  | .Legacy => .legacy
  | .Unicode => .unicode
  | .Sets => .sets

def Context.spec (ctx : Context) : Regex.Context :=
  ⟨ctx.input.spec, ctx.mode.spec, ctx.named⟩

@[step]
theorem wide_spec (m : Mode) : wide m ⦃ r => r = m.spec.wide ⦄ := by
  cases m <;> exact (WP.spec_ok _).mpr rfl

@[step]
theorem sets_spec (m : Mode) : sets m ⦃ r => r = (m.spec == .sets) ⦄ := by
  cases m <;> exact (WP.spec_ok _).mpr rfl

@[step]
theorem digit_spec (c : U32) : digit c ⦃ r => r = Initial.digit c.val ⦄ := by
  unfold digit Initial.digit
  split_ifs <;> simp <;> scalar_tac

theorem code_at {v : View} {pos : Nat} {c : U32} (h : c.val = v.spec.code pos)
    (low : c.val < Regex.beyond) : pos < v.units.val.length :=
  View.inside h.symm (Nat.ne_of_lt low)

@[step]
theorem expect_spec {v : View} (fits : v.Fits) (wanted : U32) (low : wanted.val < Regex.beyond)
    (pos : Usize) {log : Log} {s : Seen} (t : Tracks log s) :
    expect v wanted pos log ⦃ next after =>
      next.val = (v.spec.expectCode wanted.val pos.val).next ∧
      Tracks after (s.note v.spec (v.spec.expectCode wanted.val pos.val).issues) ⦄ := by
  unfold expect Regex.View.expectCode
  step as ⟨c, hc⟩
  rw [← hc]
  by_cases same : c = wanted
  · subst same
    have inside := code_at hc low
    have room := fits.size
    simp only [↓reduceIte, beq_self_eq_true]
    step as ⟨next, hn⟩
    exact ⟨hn, t⟩
  · have other : (c.val == wanted.val) = false := by
      rw [beq_eq_false_iff_ne]
      exact fun h => same (UScalar.eq_of_val_eq h)
    simp only [same, other, Bool.false_eq_true, ↓reduceIte]
    step as ⟨after, ht⟩
    exact ht

theorem expect_next (v : Regex.View) {c pos : Nat} (low : c < Regex.beyond) :
    (v.expectCode c pos).next ≤ max pos v.size := by
  unfold Regex.View.expectCode
  split
  next h =>
    by_contra far
    have out : v.units.size ≤ pos := by
      have : v.size = v.units.size := rfl
      scalar_tac
    have : v.code pos = Regex.beyond := by simp [Regex.View.code, out]
    rw [this] at h
    exact Nat.ne_of_gt low (beq_iff_eq.mp h)
  next h => exact Nat.le_max_left _ _

@[step]
theorem source_point_spec {ctx : Context} (fits : ctx.input.Fits) (pos : Usize)
    (low : pos.val ≤ ctx.input.spec.size) :
    source_point ctx pos ⦃ r => r.value.val = (ctx.spec.sourcePoint pos.val).value ∧
      r.next.val = (ctx.spec.sourcePoint pos.val).next ⦄ := by
  unfold source_point Regex.Context.sourcePoint
  step as ⟨w, hw⟩
  have mode : ctx.spec.mode.wide = w := hw.symm
  rw [mode]
  cases w with
  | true => exact point_spec fits pos low
  | false =>
    have room := fits.size
    rw [View.spec_size] at low
    simp only [Bool.false_eq_true, ↓reduceIte]
    step as ⟨c, hc⟩
    step as ⟨next, hn⟩
    exact ⟨hc, hn⟩

end seedbed_typescript.check.regex.context
