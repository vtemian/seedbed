import Proofs.TypeScript.Parser.DriverMemberAppend
import Proofs.TypeScript.Parser.DriverYieldLex
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.member.Path

open Spec.TypeScript

variable {p : Path} {t : full.Parser}

private theorem Ready.chain_spec (h : p.Ready t) :
    p.sends (Full.accessOptional p.ctx .left p.read p.cursor)
      (.Call (.Chain .OptionalChain) p.child (.MemberChain p.input)) t := by
  rw [Full.accessOptional]
  apply Delivers.call (Nat.lt_succ_self _) (h.runChild (.Chain .OptionalChain))
  intro r u post
  change dispatch.StagePost (EntryRel p.source .optional_chain) t r u
    (p.read .optional_chain p.ctx p.cursor) at post
  obtain ⟨more, result⟩ := post
  cases r with
  | Ok =>
    obtain ⟨_, _, _, hit, _⟩ := result
    obtain ⟨_, miss⟩ : ∃ why, p.read .optional_chain p.ctx p.cursor = .fail why :=
      Full.incremental_optional_chain_fail p.depth (extra := Full.driverRules) rfl rfl
    rw [miss] at hit
    contradiction
  | Err err =>
    cases err with
    | Pending target =>
      simp only [resume, after_chain, input, p.saved]
      exact pending_spec p.valid (h.ext.trans more) (by rw [result.2]; rfl)
    | Parse e =>
      cases e <;> simp only [resume, after_chain, WP.spec_ok]
      case Miss =>
        rw [result.2]
        exact (h.move more result.1).close
      all_goals
        apply Delivers.done
        refine ⟨h.ext.trans more, ?_⟩
      case TooLarge => exact result
      all_goals rw [result]; rfl

private theorem Ready.angle_miss (h : p.Ready t) :
    after_angle t p.input (.Err (.Parse .Miss)) ⦃ next u =>
      p.sends (Full.accessOptional p.ctx p.site p.read p.cursor) next u ⦄ := by
  cases owner : p.head.owner <;>
    simp only [after_angle, input, site, owner, Owner.site, request, Std.bind_ok, WP.spec_ok]
  · exact h.close
  · exact h.chain_spec

private theorem Ready.angles_spec (h : p.Ready t) :
    p.sends (Full.accessAngles p.ctx p.site p.read p.cursor)
      (.Call (.Delimited .TypeArgumentsInExpression) p.child (.MemberAngle p.input)) t := by
  rw [Full.accessAngles]
  apply Delivers.call (Nat.lt_succ_self _) (h.runChild (.Delimited .TypeArgumentsInExpression))
  intro r u post
  change dispatch.StagePost (EntryRel p.source .type_arguments_in_expression) t r u
    (p.read .type_arguments_in_expression p.ctx p.cursor) at post
  obtain ⟨more, result⟩ := post
  cases r with
  | Ok =>
    obtain ⟨_, _, _, hit, _⟩ := result
    obtain ⟨_, miss⟩ : ∃ why, p.read .type_arguments_in_expression p.ctx p.cursor = .fail why :=
      Full.incremental_type_arguments_in_expression_fail p.depth (extra := Full.driverRules) rfl rfl
    rw [miss] at hit
    contradiction
  | Err err =>
    cases err with
    | Pending target =>
      simp only [resume, after_angle, input, p.saved]
      exact pending_spec p.valid (h.ext.trans more) (by rw [result.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        rw [resume, result.2]
        exact (h.move more result.1).angle_miss
      all_goals
        simp only [resume, after_angle, WP.spec_ok]
        apply Delivers.done
        refine ⟨h.ext.trans more, ?_⟩
      case TooLarge => exact result
      all_goals rw [result]; rfl

theorem Ready.non_null_spec (h : p.Ready t) (recur : p.Recur) :
    non_null p.src t p.input ⦃ next u =>
      p.sends (Full.accessBang p.source p.ctx p.site p.read p.cursor) next u ⦄ := by
  rw [Full.accessBang]
  unfold non_null
  apply WP.spec_bind (scanner.scan_correct p.src p.left.span.stop .Normal t.mode)
  intro item hs
  simp only [specGoal, ← h.mode] at hs
  change specScan item = Initial.scan p.source p.cursor .normal p.ctx.mode at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨h.ext, rfl⟩
  | Ok x =>
    have scan : Initial.scan p.source p.cursor .normal p.ctx.mode = .ok (specToken x) := hs.symm
    simp only [specScan, kind_ne, yield_expression.preceding_line_break_eq, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .Bang = .bang by rfl]
    by_cases bang : specTokenKind x.kind = .bang
    case neg =>
      have no : ¬ (specTokenKind x.kind = .bang ∧ (specToken x).precedingLineBreak = false) :=
        fun yes => bang yes.1
      simp only [ite_eq_right bang, ite_eq_right no, ↓reduceIte, request, Std.bind_ok, WP.spec_ok]
      exact h.angles_spec
    cases (specToken x).precedingLineBreak
    case true =>
      have no : ¬ (specTokenKind x.kind = .bang ∧ true = false) := by
        rintro ⟨_, eq⟩
        contradiction
      simp only [ite_eq_left bang, ite_eq_right no, Bool.false_eq_true, ↓reduceIte,
        request, Std.bind_ok, WP.spec_ok]
      exact h.angles_spec
    simp only [ite_eq_left bang, ite_eq_left (And.intro bang (Eq.refl false)),
      Bool.false_eq_true, ↓reduceIte]
    have ne : (specToken x).kind ≠ .eof := by
      change specTokenKind x.kind ≠ .eof
      rw [bang]
      decide
    have progress := Initial.scan_progress scan ne
    step with trace.Trace.trace_push_spec t.log x h.ext.2.1 as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨h.ext, Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from h.ext.2.1))⟩
    have grow := full.Extends.append_log (s := t) hv ht
    let tr : Initial.Derivation :=
      ⟨[specToken x], [⟨p.site.rule, "non_null", p.cursor, x.span.stop.val⟩]⟩
    exact h.append_spec recur x.span.stop .nonNull (.NonNullExpression p.left.id) tr grow
      progress (by simp [ht, tr]) (h.bang_projects grow progress)

end seedbed_typescript.parser.driver.member.Path
