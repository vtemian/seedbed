import Proofs.TypeScript.Parser.DriverMemberChain
import Proofs.TypeScript.Parser.DriverMemberFollowing
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.member.Path

open Spec.TypeScript

variable {p : Path} {t : full.Parser}

private theorem Ready.chain_spec (h : p.Ready t) (recur : p.Recur) (owner : p.head.owner = .Left) :
    p.sends (Full.accessOptional p.ctx .left p.read p.cursor)
      (.Call (.Chain .OptionalChain) p.child (.Members (.Chain p.input))) t := by
  rw [Full.accessOptional]
  apply Delivers.call (Nat.lt_succ_self _) (h.runChild (.Chain .OptionalChain) p.context)
  intro r u post
  change dispatch.StagePost (dispatch.ChainValue p.source) t r u
    (p.read .optional_chain p.ctx p.cursor) at post
  obtain ⟨more, result⟩ := post
  cases r with
  | Ok =>
    obtain ⟨c, stop, tr, hit, ⟨parts, rfl, rel⟩, tokens⟩ := result
    rw [hit, resume, resume_member]
    exact h.after_chain_spec recur owner more hit rel tokens
  | Err err =>
    cases err with
    | Pending target =>
      simp only [resume, resume_member, after_chain, p.saved]
      exact pending_spec p.valid (h.ext.trans more) (by rw [result.2]; rfl)
    | Parse e =>
      cases e <;> simp only [resume, resume_member, after_chain, WP.spec_ok]
      case Miss =>
        rw [result.2]
        exact (h.move more result.1).close
      all_goals
        apply Delivers.done
        refine ⟨h.ext.trans more, ?_⟩
      case TooLarge => exact result
      all_goals rw [result]; rfl

theorem Ready.suffix_spec (h : p.Ready t) (recur : p.Recur) :
    suffix p.input ⦃ next => p.sends (Full.accessOptional p.ctx p.site p.read p.cursor) next t ⦄ := by
  cases owner : p.head.owner <;>
    simp only [suffix, input, site, owner, Owner.site, request, Std.bind_ok, WP.spec_ok]
  · exact h.close
  · exact h.chain_spec recur owner

private theorem Ready.restore {u : full.Parser} (h : p.Ready t) (recur : p.Recur) (grow : full.Extends t u) :
    (do let log ← u.log.rewind t.log.live
        let k ← suffix p.input
        ok (k, { u with log })) ⦃ next out =>
      p.sends (Full.accessOptional p.ctx p.site p.read p.cursor) next out ⦄ := by
  apply WP.spec_bind (trace.Trace.rollback_entries h.ext.2.1 grow.2.1 grow.2.2.2)
  rintro log ⟨ok, _, same⟩
  have more : full.Extends t { u with log } := ⟨grow.1, ok, grow.2.2.1, by simp [same]⟩
  apply WP.spec_bind ((h.move more same).suffix_spec recur)
  intro k done
  rw [WP.spec_ok]
  exact done

theorem Ready.strict_spec (h : p.Ready t) (recur : p.Recur) (saved : Usize) (eq : saved = t.log.live) :
    p.sends (Full.accessStrict p.ctx p.site p.read p.cursor)
      (.Call (.Delimited .TypeArguments) p.child (.Types (.MemberStrict p.input saved))) t := by
  rw [Full.accessStrict, eq]
  apply Delivers.call (Nat.lt_succ_self _) (h.runChild (.Delimited .TypeArguments) p.context)
  intro r u post
  change dispatch.StagePost (dispatch.DelimitedValue p.source) t r u
    (p.read .type_arguments p.ctx p.cursor) at post
  obtain ⟨more, result⟩ := post
  rw [resume, resume_type]
  cases r with
  | Ok x =>
    obtain ⟨_, _, _, hit, ⟨_, _, rfl, _⟩, _⟩ := result
    rw [hit]
    exact h.restore recur more
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_strict, p.saved]
      exact pending_spec p.valid (h.ext.trans more) (by rw [result.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        rw [result.2]
        exact h.restore recur more
      all_goals
        simp only [after_strict, WP.spec_ok]
        apply Delivers.done
        refine ⟨h.ext.trans more, ?_⟩
      case TooLarge => exact result
      all_goals rw [result]; rfl

private abbrev probeChild (p : Path) : full.Request :=
  { p.child with context := { p.head.inner.context with type_probe := true } }

theorem Ready.preview_spec (h : p.Ready t) (recur : p.Recur) :
    preview t p.input ⦃ k => p.sends (Full.accessPreview p.ctx p.site p.read p.cursor) k t ⦄ := by
  have probe : p.head.inner.context.type_probe = p.ctx.flags.typeProbe := by rw [p.context]; rfl
  simp only [preview, Full.accessPreview, input, probe]
  cases p.ctx.flags.typeProbe with
  | true => exact h.suffix_spec recur
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, request, trace.Trace.checkpoint, Std.bind_ok,
      WP.spec_ok]
    have projected : p.probeChild.context = full.project (p.ctx.enter .typeProbe) := by
      simp only [p.context]
      rfl
    apply Delivers.call (Nat.lt_succ_self _) (p.children t p.probeChild
      (.Delimited .TypeArgumentsInExpression) (p.ctx.enter .typeProbe) rfl h.mode projected h.ext.2.1)
    intro r u post
    change dispatch.StagePost (dispatch.DelimitedValue p.source) t r u
      (p.read .type_arguments_in_expression (p.ctx.enter .typeProbe) p.cursor) at post
    obtain ⟨more, result⟩ := post
    rw [resume, resume_type]
    cases r with
    | Ok x =>
      obtain ⟨_, _, _, hit, ⟨_, _, rfl, _⟩, _⟩ := result
      rw [hit]
      simp only [after_preview]
      apply WP.spec_bind (trace.Trace.rollback_entries h.ext.2.1 more.2.1 more.2.2.2)
      rintro log ⟨ok, live, same⟩
      have grow : full.Extends t { u with log } := ⟨more.1, ok, more.2.2.1, by simp [same]⟩
      simp only [request, Std.bind_ok, WP.spec_ok]
      exact (h.move grow same).strict_spec recur _ live.symm
    | Err err =>
      cases err with
      | Pending target =>
        simp only [after_preview, p.saved]
        exact pending_spec p.valid (h.ext.trans more) (by rw [result.2]; rfl)
      | Parse e =>
        cases e
        case Miss =>
          rw [result.2]
          exact h.restore recur more
        case Lexical | SyntaxError =>
          rw [result]
          exact h.restore recur more
        all_goals
          simp only [after_preview, WP.spec_ok]
          apply Delivers.done
          refine ⟨h.ext.trans more, ?_⟩
        case TooLarge => exact result
        rw [result]; rfl

end seedbed_typescript.parser.driver.member.Path
