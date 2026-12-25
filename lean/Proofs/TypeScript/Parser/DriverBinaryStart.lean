import Proofs.TypeScript.Parser.DriverBinaryTail
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.binary

open Spec.TypeScript

private theorem bind_first {a : Full.Node} {q : Nat} {tr : Initial.Derivation}
    {k : Full.Node → Nat → Initial.Reply Full.Node} :
    Initial.bindReply (.hit a q tr) k = Initial.prependReply tr (k a q) := by
  rw [Initial.bindReply]
  cases k a q <;> rfl

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (l : Level)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (on : Full.driverRules (rule.decode (.Node l.rule)) = true) :
    (do let next ← start s q l; ok (next, s)) ⦃ next t =>
      Delivers src (q.depth.val + 1) (fun v out =>
        dispatch.StagePost (EntryRel src.spec q.pos.val (rule.decode (.Node l.rule))) s v out
          (Full.Read.run (Full.incremental Full.driverRules) src.spec (q.depth.val + 1)
            (rule.decode (.Node l.rule)) ctx q.pos.val)) next t ⦄ := by
  let child : full.Request := { q with context := full.project (l.scope ctx) }
  let head : Head := ⟨l, s.log.live, q.depth, full.project (l.scope ctx)⟩
  have mode := (scope_mode l ctx).trans hm
  simp only [start, hc, scope_eq, trace.Trace.checkpoint, operand_eq, Std.bind_ok, WP.spec_ok]
  refine Delivers.mono (Q := cursorPost src q.pos.val s
    (nodeRun src.spec (q.depth.val + 1) l.rule ctx q.pos.val)) ?_
    (fun _ _ result => (post_level l).mpr result)
  rw [run_level l q.depth.val on, Full.operatorReply]
  apply Delivers.call (Nat.lt_succ_self _)
    (ih s child (.Node l.operand) (l.scope ctx) rfl mode (by cases l <;> rfl) h)
  intro r t answer
  have post := (post_operand (src := src.spec) (d := q.depth.val) (pos := q.pos.val)
    (ctx := l.scope ctx) l) answer
  obtain ⟨ext, reply⟩ := post
  cases r with
  | Err err =>
    simp only [resume, resume_binary, binary.first, WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases err with
    | Pending d => exact ⟨reply.1, by rw [reply.2]; rfl⟩
    | Parse e =>
      cases e
      case Miss => exact ⟨reply.1, by rw [reply.2]; rfl⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨a, stop, tr, hit, rel, tokens⟩ := reply
    obtain ⟨left, unpacked, valid⟩ := cursor.unpack_spec rel (nodeRun_le hit)
    let marked := { tr with marks :=
      ⟨rule.decode (.Node l.rule), l.label.val, q.pos.val, left.stop.val⟩ :: tr.marks }
    rw [hit, valid.end_eq, Initial.markReply, bind_first]
    simp only [resume, resume_binary, binary.first, unpacked, Std.bind_ok]
    exact tail_spec src s t head (l.scope ctx) left a marked q.pos.val q.depth.val
      (src.spec.bytes.length - left.stop.val + 1)
      h h32 ih mode rfl rfl rfl ext valid.normalized
        (by rw [tokens]; unfold marked; cases l <;> rfl) (Nat.lt_succ_self _)

end seedbed_typescript.parser.driver.binary
