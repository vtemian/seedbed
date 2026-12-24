import Proofs.TypeScript.Parser.DriverMemberReplay
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.member.Path

open Spec.TypeScript

variable {p : Path} {t u : full.Parser}

private theorem Ready.instantiation_projects (h : p.Ready t) (grow : full.Extends t u) {stop : Usize}
    (progress : p.cursor < stop.val ∧ stop.val ≤ p.source.length)
    {items : full.Items} {args : Initial.Items Full.Node}
    (rm : full.resolveItems p.source (full.decode p.source u.nodes.val) items = some args) :
    p.Projects u stop (.instantiation args) (.ExpressionWithTypeArguments p.left.id items) := by
  have lm := (h.rel.grow grow).2.2
  unfold full.Means at lm
  rw [Projects, full.decodeNode, ite_eq_left (h.parent_bounds progress)]
  simp only [parent, p.context, lm, rm, build, Full.Suffix.apply, Full.Suffix.build, h.rel.2.1]
  rfl

private theorem Ready.angles_spec (h : p.Ready t) (recur : p.Recur) :
    p.sends (Full.accessAngles p.source p.ctx p.site p.read p.cursor)
      (.Call (.Delimited .TypeArgumentsInExpression) p.child (.Members (.Angle p.input))) t := by
  rw [Full.accessAngles]
  apply Delivers.call (Nat.lt_succ_self _) (h.runChild (.Delimited .TypeArgumentsInExpression) p.context)
  intro r out post
  change dispatch.StagePost (dispatch.DelimitedValue p.source) t r out
    (p.read .type_arguments_in_expression p.ctx p.cursor) at post
  obtain ⟨more, reply⟩ := post
  have grow := h.ext.trans more
  rw [resume, resume_member]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_angle, p.saved]
      exact pending_spec p.valid grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        rw [reply.2]
        simp only [after_angle]
        apply WP.spec_bind ((h.move more reply.1).preview_spec recur)
        intro k done
        rw [WP.spec_ok]
        exact done
      all_goals
        simp only [after_angle, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨value, stop, tr, hit, ⟨span, items, rfl, rel⟩, tokens⟩ := reply
    have progress := Full.Read.incremental_progress (r := .type_arguments_in_expression) rfl h.bounds.2 hit
    rw [rel.cursor] at progress
    rw [hit, rel.cursor]
    simp only [after_angle, Full.accessInstantiation]
    apply WP.spec_bind (p.following_spec out.mode span.stop (p.mode.trans (congrArg specMode grow.1.symm)))
    intro check eq
    rw [← eq]
    cases check with
    | Exhausted =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨grow, rfl⟩
    | Property =>
      simp only [Following.check, failed, Std.bind_ok, WP.spec_ok, rel.outer]
      exact Delivers.done ⟨grow, rfl⟩
    | Absent =>
      exact h.append_spec recur _ (.instantiation value.items) _ "instantiation" tr more progress tokens
        (by rw [← rel.cursor]; exact Full.Read.run_logical (src := p.source) h.bounds.2 hit)
        (h.instantiation_projects more progress rel.inner.2)

theorem Ready.non_null_spec (h : p.Ready t) (recur : p.Recur) :
    non_null p.src t p.input ⦃ next u =>
      p.sends (Full.accessBang p.source p.ctx p.site p.read p.cursor) next u ⦄ := by
  rw [Full.accessBang]
  unfold non_null
  apply WP.spec_bind (reader.scan_doc_spec p.src p.left.span.stop .Normal t.mode)
  intro item hs
  simp only [specGoal, ← h.mode] at hs
  change specScan item = Initial.Doc.Reader.scan ⟨p.ctx.mode, p.source.entry⟩ p.source.bytes p.cursor .normal at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨h.ext, rfl⟩
  | Ok x =>
    have scan : Initial.Doc.Reader.scan ⟨p.ctx.mode, p.source.entry⟩ p.source.bytes p.cursor .normal = .ok (specToken x) := hs.symm
    simp only [specScan, kind_ne, yield_expression.preceding_line_break_eq, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .Bang = .bang by rfl]
    by_cases bang : specTokenKind x.kind = .bang
    case neg =>
      have no : ¬ (specTokenKind x.kind = .bang ∧ (specToken x).precedingLineBreak = false) :=
        fun yes => bang yes.1
      simp only [ite_eq_right bang, ite_eq_right no, ↓reduceIte, request, Std.bind_ok, WP.spec_ok]
      exact h.angles_spec recur
    cases (specToken x).precedingLineBreak
    case true =>
      have no : ¬ (specTokenKind x.kind = .bang ∧ true = false) := by
        rintro ⟨_, eq⟩
        contradiction
      simp only [ite_eq_left bang, ite_eq_right no, Bool.false_eq_true, ↓reduceIte,
        request, Std.bind_ok, WP.spec_ok]
      exact h.angles_spec recur
    simp only [bang,
      Bool.false_eq_true, ↓reduceIte]
    have ne : (specToken x).kind ≠ .eof := by
      change specTokenKind x.kind ≠ .eof
      rw [bang]
      decide
    have progress := reader.scan_progress scan ne
    step with trace.Trace.push_entries t.log x h.ext.2.1 as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨h.ext, Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from h.ext.2.1))⟩
    have grow := full.Extends.append_log (s := t) hv ht
    exact h.append_spec recur x.span.stop .nonNull (.NonNullExpression p.left.id) "non_null"
      {tokens := [specToken x]} grow progress (by simp [ht])
      (Initial.Doc.Logical.one scan) (h.bang_projects grow progress)

end seedbed_typescript.parser.driver.member.Path
