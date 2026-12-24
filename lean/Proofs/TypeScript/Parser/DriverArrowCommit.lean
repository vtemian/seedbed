import Proofs.TypeScript.Parser.DriverArrowRecord
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.arrow

open Spec.TypeScript

theorem commit_spec (src : Full.Read.Input) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (lead : arrow_read.Lead) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (valid : lead.Scanned src ctx q.pos) :
    commit s q lead ⦃ r t => full.Extends s t ∧
      ((r = .Err .TooLarge ∧ (U32.max < t.nodes.val.length ∨ Usize.max ≤ t.log.slots.val.length)) ∨
        ∃ head, r = .Ok head ∧ HeadRel src s t ctx head (lead.head ctx q.pos)
          lead.marker.span.stop.val (Full.HintReport.bare lead.tokens)) ⦄ := by
  simp only [commit, trace.Trace.checkpoint, Std.bind_ok]
  step with commit_modifier_spec q hc h h32 valid as ⟨r, t, ext, result⟩
  rcases result with ⟨rfl, size⟩ | ⟨modifier, rfl, mods, mt⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨ext, size⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, hc]
  have ident : full.decodeNode src (full.decode src t.nodes.val)
      ⟨lead.parameter.span, full.project ctx, .Identifier⟩ = some (lead.identifier ctx) := by
    rw [full.decodeNode, ite_eq_left (reader.scanned_bounds (x := lead.parameter) valid.2.1)]
    rfl
  step with record_at (x := lead.parameter) ext.2.1 h32 ident rfl as ⟨r, u, read, result⟩
  rcases result with ⟨rfl, size⟩ | ⟨identifier, rfl, identRel, nt⟩
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨ext.trans read, size⟩
  simp only [Std.bind_ok]
  have grow := ext.trans read
  step with driver.push_spec grow.2.1 h32 (parameter_decode identRel) identRel.2.1
    as ⟨r, v, added, same, result⟩
  rcases result with ⟨rfl, size⟩ | ⟨parameter, rfl, param⟩
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨grow.trans added, Or.inl size⟩
  simp only [Std.bind_ok]
  have marker : full.decodeNode src (full.decode src v.nodes.val)
      ⟨lead.marker.span, full.project ctx, .EqualsGreaterThanToken⟩ = some (markerNode ctx lead) := by
    rw [full.decodeNode, ite_eq_left (reader.scanned_bounds (x := lead.marker) valid.2.2)]
    rfl
  step with record_at (x := lead.marker) added.2.1 h32 marker rfl as ⟨r, out, last, result⟩
  rcases result with ⟨rfl, size⟩ | ⟨arrow, rfl, rel, tokens⟩
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨(grow.trans added).trans last, size⟩
  simp only [Std.bind_ok, WP.spec_ok]
  refine ⟨(grow.trans added).trans last, Or.inr ⟨_, rfl, ?_⟩⟩
  exact head_rel (s := s) valid (mods.grow ((read.trans added).trans last))
    (param.grow last).2.2 rel (by simp [tokens, same, nt, mt, arrow_read.Lead.tokens])

end seedbed_typescript.parser.driver.arrow
