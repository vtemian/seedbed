import Proofs.TypeScript.Lexical.TemplateReplay
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.template

open Spec.TypeScript

inductive Replays (src : Slice U8) (stop : Usize) : Usize → List Nat → Prop
  | done : Replays src stop stop []
  | more {pos v rest} :
      replay_template_unit src pos stop = ok (some v) →
      pos.val < (valueNext v).val → (valueNext v).val ≤ stop.val →
      Replays src stop (valueNext v) rest →
      Replays src stop pos (valueUnits (specSource src) v ++ rest)

private theorem replay_some {src : Slice U8} {pos stop : Usize} {u : Spec.TypeScript.TemplateUnit}
    (h : replayTemplateUnit (specSource src) pos.val stop.val = some u) :
    ∃ v, replay_template_unit src pos stop = ok (some v) ∧
      valueUnits (specSource src) v = u.units (specSource src) ∧ (valueNext v).val = u.next := by
  have hr := replay_template_unit_spec src pos stop
  rw [h] at hr
  cases he : replay_template_unit src pos stop with
  | ret r =>
    rw [he] at hr
    obtain ⟨v, rfl, hv⟩ := Option.map_eq_some_iff.mp ((WP.spec_ok r).mp hr)
    obtain ⟨hu, hn⟩ := Prod.mk.inj hv
    exact ⟨v, rfl, hu, (Prod.mk.inj hn).1⟩
  | vis i k => simp [he] at hr
  | div => simp [he] at hr

private theorem steps_replay {src : Slice U8} {permissive : Bool} {p q : Nat}
    {us : List Spec.TypeScript.TemplateUnit} (h : TemplateSteps (specSource src) permissive p q us)
    {start stop : Usize} (hp : start.val = p) (hq : stop.val = q) :
    Replays src stop start (us.flatMap (Spec.TypeScript.TemplateUnit.units (specSource src))) := by
  induction h generalizing start with
  | nil =>
    rw [UScalar.eq_of_val_eq (hp.trans hq.symm)]
    exact .done
  | cons hu rest ih =>
    have hb := Nat.le_trans (Nat.le_add_right _ _) rest.bounds.1
    have hr := replayTemplateUnit_some.mpr ⟨templateStep_permissive hu, hb⟩
    rw [← hp, ← hq] at hr
    obtain ⟨v, he, hv, hn⟩ := replay_some hr
    rw [List.flatMap_cons, ← hv]
    refine .more he ?_ ?_ (ih hn hq)
    · rw [hp, hn]
      exact (templateStep_valid hu).1
    · rw [hn, hq]
      exact hb

theorem literal_replays {src : Slice U8} {pos : Nat} {t : Spec.TypeScript.TemplateLiteral}
    {continuation tagged : Bool}
    (h : templateLiteral (specSource src) pos continuation tagged = .ok (some t)) :
    ∃ start last : Usize, start.val = t.body.start ∧ last.val = t.body.stop ∧
      Replays src last start (t.value (specSource src)) := by
  obtain ⟨_, steps, _⟩ := templateLiteral_boundary h
  have hp := Nat.le_trans (Nat.le_add_right _ _) steps.bounds.1
  have hh := Nat.le_trans (show t.body.stop ≤ t.span.stop from Nat.sub_le _ _)
    (templateLiteral_valid h).2.2.1
  have hmax := (Slice.len src).hmax
  rw [Slice.len_val] at hmax
  simp only [specSource, List.length_map] at hh
  have hq := Nat.lt_of_le_of_lt hh hmax
  let start := Usize.ofNatCore t.body.start (Nat.lt_of_le_of_lt hp hq)
  let last := Usize.ofNatCore t.body.stop hq
  have hs : start.val = t.body.start := Usize.ofNatCore_val_eq _
  have he : last.val = t.body.stop := Usize.ofNatCore_val_eq _
  exact ⟨start, last, hs, he, steps_replay steps hs he⟩

end seedbed_typescript.scanner.template
