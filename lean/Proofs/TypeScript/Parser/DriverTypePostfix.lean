import Proofs.TypeScript.Parser.DriverPostfixTail
import Spec.TypeScript.Full.ParenthesizedTypeRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_postfix

open Spec.TypeScript

private theorem primary_bound {src : Full.Read.Input} {pos d stop : Nat} {ctx : Initial.Context}
    {v : Full.Node} {tr : Initial.Derivation}
    (hit : Full.Read.run (Full.incremental Full.driverRules) src d .primary_type ctx pos =
      .hit v stop tr) : pos ≤ src.length := by
  cases d with
  | zero => cases hit
  | succ d =>
    rw [Full.run_incremental_primary_type _ rfl, Full.primaryTypeReply] at hit
    cases d with
    | zero => cases hit
    | succ d =>
      rw [Full.run_incremental_parenthesized_type _ rfl, Full.typeGroupReply] at hit
      cases hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | error => rw [hs] at hit; cases hit
      | ok x =>
        have limits := (reader.scan_valid hs).1.1.bounds
        exact limits.1.trans limits.2

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start s q ⦃ next => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .postfix_type ctx q.pos.val)) next s ⦄ := by
  rw [Full.run_incremental_postfix_type _ rfl]
  simp only [start, trace.Trace.checkpoint, Std.bind_ok, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (ih s q (.Node .PrimaryType) ctx rfl hm hc h)
  intro r t post
  change dispatch.StagePost (dispatch.CursorValue src.spec q.pos.val) s r t
    (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
      .primary_type ctx q.pos.val) at post
  obtain ⟨ext, reply⟩ := post
  rw [resume, resume_type]
  cases r with
  | Err err =>
    simp only [after_head, WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases err with
    | Pending => exact ⟨reply.1, by erw [Full.postfixReply, reply.2]; rfl⟩
    | Parse e =>
      cases e
      case Miss => exact ⟨reply.1, by erw [Full.postfixReply, reply.2]; rfl⟩
      case TooLarge => exact reply
      all_goals erw [Full.postfixReply, reply]; rfl
  | Ok value =>
    obtain ⟨base, _, tr, hit, ok, seen⟩ := reply
    have bounds := Full.Read.incremental_progress (r := .primary_type) rfl (primary_bound hit) hit
    obtain ⟨item, unpacked, valid⟩ := cursor.unpack_spec ok bounds.1.le
    rw [Full.postfixReply_hit hit, valid.end_eq]
    simp only [after_head, unpacked, Std.bind_ok]
    let marked : Initial.Derivation :=
      { tr with marks := ⟨.postfix_type, "primary", q.pos.val, item.stop.val⟩ :: tr.marks }
    exact tail_spec src s t ⟨q, s.log.live⟩ ctx item base marked h h32 ih hm hc rfl ext
      ⟨rfl, valid.node_rel, valid.lo, valid.gap, valid.bound⟩ seen _ (Nat.lt_succ_self _)

end seedbed_typescript.parser.driver.type_postfix
