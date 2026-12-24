import Proofs.TypeScript.Parser.DriverArrowHead
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.arrow

open Spec.TypeScript

variable {src : Source} {s : full.Parser} {ctx : Initial.Context} {lead : arrow_read.Lead}

theorem record_at {x : token.Token} {v : Full.Node} {k : full.Kind}
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (decode : full.decodeNode src (full.decode src s.nodes.val)
      ⟨x.span, full.project ctx, k⟩ = some v)
    (span : v.span = specSpan x.span) :
    primary.record s (full.project ctx) x k ⦃ r t => full.Extends s t ∧
      ((r = .Err .TooLarge ∧ (U32.max < t.nodes.val.length ∨ Usize.max ≤ t.log.slots.val.length)) ∨
        ∃ p, r = .Ok p ∧ full.NodeRel src t p v x.span.stop.val ∧
          trace.view t.log.entries = trace.view s.log.entries ++ Full.HintReport.bare [specToken x]) ⦄ := by
  apply WP.spec_mono (primary.record_spec (x := x) (marks := []) h h32 decode span)
  rintro ⟨r, t⟩ ⟨ext, result⟩
  refine ⟨ext, ?_⟩
  cases r with
  | Err e =>
    cases e
    case TooLarge => exact Or.inl ⟨rfl, result⟩
    all_goals simp [full.FailurePost] at result
  | Ok p =>
    obtain ⟨_, _, _, hit, rel, tokens⟩ := result
    cases hit
    exact Or.inr ⟨p, rfl, rel, tokens⟩

theorem commit_modifier_spec {src : Full.Read.Input} (q : full.Request) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (valid : lead.Scanned src ctx q.pos) :
    commit_modifier s q lead.modifier lead.parameter.span.start ⦃ r t => full.Extends s t ∧
      ((r = .Err .TooLarge ∧ (U32.max < t.nodes.val.length ∨ Usize.max ≤ t.log.slots.val.length)) ∨
        ∃ id, r = .Ok (lead.start, id, lead.parameterStart q.pos) ∧
          ModifierRel src t ctx lead id ∧
          trace.view t.log.entries = trace.view s.log.entries ++ Full.HintReport.bare (lead.modifier.toList.map specToken)) ⦄ := by
  cases hm : lead.modifier with
  | none =>
    rw [commit_modifier, WP.spec_ok]
    refine ⟨.refl h, Or.inr ⟨none, ?_, ?_, by simp⟩⟩
    · simp only [arrow_read.Lead.start, arrow_read.Lead.parameterStart, hm]
      rfl
    · intro u _
      rw [hm]
      rfl
  | some kw =>
    have decode : full.decodeNode src (full.decode src s.nodes.val)
        ⟨kw.span, full.project ctx, .AsyncKeyword⟩ = some (arrow_read.modifierNode ctx kw) := by
      rw [full.decodeNode, ite_eq_left (reader.scanned_bounds (x := kw) (valid.1 kw hm))]
      rfl
    simp only [commit_modifier, hc]
    step with record_at (x := kw) h h32 decode rfl as ⟨r, t, ext, result⟩
    rcases result with ⟨rfl, size⟩ | ⟨p, rfl, rel, tokens⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨ext, size⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
    refine ⟨ext, Or.inr ⟨some p.id, ?_, ?_, tokens⟩⟩
    · have lo : kw.span.start = p.span.start :=
        UScalar.eq_of_val_eq (congrArg Span.start rel.2.1)
      have hi : kw.span.stop = p.span.stop := UScalar.eq_of_val_eq rel.1
      simp only [arrow_read.Lead.start, arrow_read.Lead.parameterStart, hm, ← lo, ← hi]
      rfl
    · intro u more
      have child := rel.2.2.grow more
      unfold full.Means at child
      rw [hm, full.resolveOptional, child]
      rfl

theorem parameter_decode {identifier : full.Parsed}
    (rel : full.NodeRel src s identifier (lead.identifier ctx) lead.parameter.span.stop.val) :
    full.decodeNode src (full.decode src s.nodes.val)
      ⟨identifier.span, full.project ctx, .SingleParameter identifier.id⟩ =
        some (lead.parameterNode ctx) := by
  obtain ⟨stop, span, child⟩ := rel
  have bounds := child.bounds
  rw [span] at bounds
  change identifier.span.start.val ≤ identifier.span.stop.val ∧
    identifier.span.stop.val ≤ src.length at bounds
  unfold full.Means at child
  rw [full.decodeNode, ite_eq_left bounds]
  simp [child, arrow_read.Lead.parameterNode, Full.Node.parameter, span, stop,
    Full.Node.inContext, full.fullFlags_project, specSpan]

end seedbed_typescript.parser.driver.arrow
