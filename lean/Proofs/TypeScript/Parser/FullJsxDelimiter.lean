import Proofs.TypeScript.Parser.FullRecord
import Proofs.TypeScript.Parser.ParserLogical
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.Full.ReadJsxDelimiter
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.jsx_delimiter

open Spec.TypeScript

theorem entry_goal_eq (e : Initial.JsxEntry) :
    ∃ g, entry_goal (full.projectEntry e) = ok g ∧ specGoal g = e.goal := by
  cases e <;> exact ⟨_, rfl, rfl⟩

private theorem delimiter_goal (ctx : Initial.Context) (closing : Bool) :
    ∃ g, (if closing then ok (full.project ctx, token.Goal.JsxChild) else do
      let g ← entry_goal (full.project ctx).jsx_entry
      ok (full.project ctx, g)) =
      ok (full.project ctx, g) ∧ specGoal g = (if closing then .jsxChild else ctx.flags.jsxEntry.goal) := by
  cases closing
  · obtain ⟨g, hg, he⟩ := entry_goal_eq ctx.flags.jsxEntry
    refine ⟨g, ?_, he⟩
    simp [full.project, hg]
  · exact ⟨_, rfl, rfl⟩

private theorem delimiter_expected (closing : Bool) :
    ∃ k, (if closing then ok token.TokenKind.LessSlash else ok token.TokenKind.Less) = ok k ∧
      specTokenKind k = (if closing then .lessSlash else .less) := by
  cases closing <;> exact ⟨_, rfl, rfl⟩

theorem delimiter_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (closing : Bool) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    delimiter src s q closing ⦃ r out => full.NodePost (specSource src.src) s r out
      (if closing then Full.Read.run Full.grammar src.spec q.depth.val .jsx_closing_fragment ctx q.pos.val
       else Full.Read.run Full.grammar src.spec q.depth.val .jsx_opening_fragment ctx q.pos.val) ⦄ := by
  unfold delimiter
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    cases closing <;> exact ⟨.refl h, rfl⟩
  next =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    have answer : (if closing then Full.Read.jsxDelimiterReply src.spec ctx q.pos.val true
        else Full.Read.jsxDelimiterReply src.spec ctx q.pos.val false) =
        Full.Read.jsxDelimiterReply src.spec ctx q.pos.val closing := by cases closing <;> rfl
    rw [hd, Full.Read.run_jsx_closing_fragment, Full.Read.run_jsx_opening_fragment, answer,
      Full.Read.jsxDelimiterReply, hm, hc]
    obtain ⟨m, log, nodes⟩ := s
    cases m
    · simp [specMode]
      exact ⟨.refl h, rfl, rfl⟩
    let s : full.Parser := ⟨.Tsx, log, nodes⟩
    obtain ⟨goal, hg, hg'⟩ := delimiter_goal ctx closing
    simp [specMode, hg]
    step as ⟨first, hl⟩
    rw [hg'] at hl
    simp only [specMode, Full.Read.scan] at hl
    rw [← hl]
    cases first with
    | Err e =>
      rw [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok left =>
      have lo := (reader.scanned_bounds (src := specSource src.src) (x := left) hl.symm).1
      obtain ⟨expected, hk, hk'⟩ := delimiter_expected closing
      simp only [hk, kind_ne, Std.bind_ok, specScan, hk',
        show (specToken left).kind = specTokenKind left.kind by rfl]
      by_cases hl' : specTokenKind left.kind = (if closing then .lessSlash else .less)
      case neg =>
        simp only [ite_eq_right hl', ↓reduceIte, WP.spec_ok]
        exact ⟨.refl h, rfl, rfl⟩
      simp only [ite_eq_left hl', Bool.false_eq_true, ↓reduceIte]
      step as ⟨second, hr⟩
      simp only [specGoal, specMode, Full.Read.scan] at hr
      rw [show (specToken left).span.stop = left.span.stop.val by rfl, ← hr]
      cases second with
      | Err e =>
        rw [WP.spec_ok]
        exact ⟨.refl h, rfl⟩
      | Ok right =>
        have bounds := (Full.Read.scan_valid (src := src.spec) (t := specToken right) hr.symm).1.1.bounds
        have cover : left.span.start.val ≤ right.span.stop.val ∧
            right.span.stop.val ≤ (specSource src.src).length := ⟨Nat.le_trans lo bounds.1, bounds.2⟩
        simp only [specScan, show specTokenKind .Greater = .greater by rfl,
          show (specToken right).kind = specTokenKind right.kind by rfl]
        by_cases hr' : specTokenKind right.kind = .greater
        case neg =>
          cases closing
          · simp [hr']
            exact ⟨.refl h, rfl, rfl⟩
          · simp [hr']
            exact ⟨.refl h, rfl⟩
        simp only [ite_eq_left hr', Bool.false_eq_true, ↓reduceIte]
        step with trace.Trace.push_entries s.log left h as ⟨r, l, ht⟩
        rcases ht with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, firstLog⟩
        · simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
        have ext := full.Extends.append_log (s := s) hv firstLog
        step with trace.Trace.push_entries l right hv as ⟨r, l', ht'⟩
        rcases ht' with ⟨rfl, heq, hmax⟩ | ⟨rfl, hv', _, secondLog⟩
        · subst l'
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          exact ⟨ext, Or.inr (hmax ▸ (show l.live.val ≤ l.slots.val.length from hv))⟩
        have grow := ext.trans (full.Extends.append_log (s := { s with log := l }) hv' secondLog)
        cases closing <;> simp [Full.jsxDelimiterHit]
        all_goals
          refine full.push_node_spec grow h32 ?_ rfl ?_
          · rw [full.decodeNode, ite_eq_left cover]; rfl
          · simp [secondLog, firstLog]

theorem read_jsx_opening_fragment_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_jsx_opening_fragment src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .jsx_opening_fragment ctx q.pos.val) ⦄ :=
  delimiter_spec src s q false ctx hm hc h h32

theorem read_jsx_closing_fragment_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_jsx_closing_fragment src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .jsx_closing_fragment ctx q.pos.val) ⦄ :=
  delimiter_spec src s q true ctx hm hc h h32

theorem parse_jsx_opening_fragment_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_jsx_opening_fragment src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .jsx_opening_fragment ctx q.pos.val) ⦄ := by
  rw [parse_jsx_opening_fragment]
  simpa only [reader.Input.run_plain] using
    read_jsx_opening_fragment_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

theorem parse_jsx_closing_fragment_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_jsx_closing_fragment src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .jsx_closing_fragment ctx q.pos.val) ⦄ := by
  rw [parse_jsx_closing_fragment]
  simpa only [reader.Input.run_plain] using
    read_jsx_closing_fragment_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

end seedbed_typescript.parser.jsx_delimiter
