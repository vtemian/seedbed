import Proofs.TypeScript.Parser.DriverPostfixTail
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_postfix

open Spec.TypeScript

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start s q ⦃ next => Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .postfix_type ctx q.pos.val)) next s ⦄ := by
  rw [Full.run_incremental_postfix_type _ rfl]
  simp only [start, trace.Trace.checkpoint, Std.bind_ok, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (ih s q (.Node .PrimaryType) ctx rfl hm hc h)
  intro r t post
  let call := Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
  change dispatch.StagePost (NodeValue (specSource src)) s r t (call .primary_type ctx q.pos.val)
    at post
  obtain ⟨ext, reply⟩ := post
  rw [resume, resume_type]
  cases r with
  | Err err =>
    simp only [after_head, WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases err with
    | Pending => exact ⟨reply.1, by rw [Full.postfixReply, reply.2]; rfl⟩
    | Parse e =>
      cases e
      case Miss => exact ⟨reply.1, by rw [Full.postfixReply, reply.2]; rfl⟩
      case TooLarge => exact reply
      all_goals rw [Full.postfixReply, reply]; rfl
  | Ok value =>
    obtain ⟨base, _, tr, hit, ⟨item, rfl, node⟩, seen⟩ := reply
    rw [Full.postfixReply_hit hit, node.1]
    let marked : Initial.Derivation :=
      { tr with marks := ⟨.postfix_type, "primary", q.pos.val, item.span.stop.val⟩ :: tr.marks }
    exact tail_spec src s t ⟨q, s.log.live⟩ ctx item base marked h h32 ih hm hc rfl ext
      ⟨rfl, node.2⟩ seen _ (Nat.lt_succ_self _)

end seedbed_typescript.parser.driver.type_postfix
