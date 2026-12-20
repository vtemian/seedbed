import Proofs.TypeScript.Lexical.StringReplay
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.string

open Spec.TypeScript

inductive Replays (src : Slice U8) (quote : StringQuote) (stop : Usize) :
    Usize → List Nat → Prop
  | done : Replays src quote stop stop []
  | more {pos unit rest} :
      replay_string_unit src pos stop quote = ok (some unit) →
      pos.val < unit.next.val → unit.next.val ≤ stop.val →
      Replays src quote stop unit.next rest →
      Replays src quote stop pos (specUnits unit.units ++ rest)

private theorem replay_some {src : Slice U8} {pos stop : Usize} {quote : StringQuote}
    {u : StringUnit}
    (h : replayStringUnit (specSource src) pos.val stop.val (specQuote quote) = some u) :
    ∃ unit, replay_string_unit src pos stop quote = ok (some unit) ∧
      specUnits unit.units = u.units ∧ unit.next.val = u.next := by
  have hr := replay_string_unit_spec src pos stop quote
  rw [h] at hr
  cases he : replay_string_unit src pos stop quote with
  | ret r =>
    rw [he] at hr
    obtain ⟨unit, rfl, hu⟩ := Option.map_eq_some_iff.mp ((WP.spec_ok r).mp hr)
    exact ⟨unit, rfl, Prod.mk.inj hu⟩
  | vis i k => simp [he] at hr
  | div => simp [he] at hr

private theorem steps_replay {src : Slice U8} {quote : StringQuote} {p q : Nat}
    {us : List StringUnit} (h : StringSteps (specSource src) (specQuote quote) p q us)
    {start stop : Usize} (hp : start.val = p) (hq : stop.val = q) :
    Replays src quote stop start (us.flatMap StringUnit.units) := by
  induction h generalizing start with
  | nil =>
    rw [UScalar.eq_of_val_eq (hp.trans hq.symm)]
    exact .done
  | cons hu rest ih =>
    have hb := Nat.le_trans (Nat.le_add_right _ _) rest.bounds
    have hr := replayStringUnit_some.mpr ⟨hu, hb⟩
    rw [← hp, ← hq] at hr
    obtain ⟨unit, he, hv, hn⟩ := replay_some hr
    rw [List.flatMap_cons, ← hv]
    refine .more he ?_ ?_ (ih hn hq)
    · rw [hp, hn]
      exact (stringCharacter_valid hu).1
    · rw [hn, hq]
      exact hb

theorem literal_replays {src : Slice U8} {pos : Nat} {s : Spec.TypeScript.StringLiteral}
    {quote : StringQuote} (h : stringLiteral (specSource src) pos = .ok (some s))
    (hq : specQuote quote = s.quote) :
    ∃ start last : Usize, start.val = s.span.start + 1 ∧ last.val + 1 = s.span.stop ∧
      Replays src quote last start s.value := by
  obtain ⟨p, q, hs, hv, he, hspan⟩ := stringLiteral_some.mp h
  have hw : p = pos + 1 := (matchBytes_bounds hs).1
  have hp := (matchBytes_bounds hs).2 (by simp)
  have hh := (matchBytes_bounds he).2 (by simp)
  simp only [specSource, List.length_map] at hp hh
  have hmax := (Slice.len src).hmax
  rw [Slice.len_val] at hmax
  let start := Usize.ofNatCore p (Nat.lt_of_le_of_lt hp hmax)
  let last := Usize.ofNatCore q (Nat.lt_of_le_of_lt (Nat.le_of_succ_le hh) hmax)
  have hs' : start.val = p := Usize.ofNatCore_val_eq _
  have he' : last.val = q := Usize.ofNatCore_val_eq _
  rw [← hq] at hv
  exact ⟨start, last, by rw [hs', hw, hspan], by rw [he', hspan], steps_replay hv hs' he'⟩

end seedbed_typescript.scanner.string
