import Proofs.TypeScript.Parser.DriverVariableTail
import Proofs.TypeScript.Parser.DriverAssignmentKind
import Proofs.TypeScript.Parser.Parse
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.variable

open Spec.TypeScript

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start s q ⦃ next => Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .variable_declaration ctx q.pos.val)) next s ⦄ := by
  rw [Full.run_incremental_variable_declaration _ rfl]
  simp only [start, trace.Trace.checkpoint, Std.bind_ok, WP.spec_ok]
  apply Delivers.tagged
  apply Delivers.call (Nat.lt_succ_self _)
    (ih s q (.Node .BindingName) ctx rfl hm hc h)
  intro r t post
  change dispatch.StagePost (NodeValue (specSource src)) s r t
    (Initial.run (Full.incremental Full.driverRules) (specSource src)
      q.depth.val .binding_name ctx q.pos.val) at post
  obtain ⟨ext, reply⟩ := post
  cases r with
  | Err err =>
    simp only [resume, resume_statement, after_name, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases err with
    | Pending => exact ⟨reply.1, by rw [reply.2]; rfl⟩
    | Parse e =>
      cases e
      case Miss => exact ⟨reply.1, by rw [reply.2]; rfl⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, ⟨p, rfl, rfl, span, means⟩, tokens⟩ := reply
    have rel : full.NodeRel (specSource src) t p v p.span.stop.val := ⟨rfl, span, means⟩
    let head : Head := ⟨s.log.live, { q with pos := p.span.stop }, p, none, none⟩
    have limits := means.bounds
    rw [span] at limits
    have ready : Ready src s t head ctx v none none tr :=
      ⟨hm.trans (congrArg specMode ext.1.symm), hc, h, h32, ih, rfl, ext, rel, rfl,
        rfl, limits.1, limits.2, tokens⟩
    obtain ⟨_, eq, rfl⟩ := file.result_of_spec (assignment.left_hand_side_spec means)
    rw [Full.binding_name_lhs hit] at eq
    have allow : q.context.allow_in = ctx.flags.allowIn := by rw [hc]; rfl
    rw [hit, Full.import_bind_hit, Full.variableAfterName]
    cases ha : ctx.flags.allowIn <;> cases hn : (v.kind == .identifier) <;>
      simp only [resume, resume_statement, after_name, allow, ha, eq, hn, Std.bind_ok, Bool.true_and,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, field_eq, WP.spec_ok]
    all_goals first | exact ready.type_spec | exact ready.bang_spec

end seedbed_typescript.parser.driver.variable
