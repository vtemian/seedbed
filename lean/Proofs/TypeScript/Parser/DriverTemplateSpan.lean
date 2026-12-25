import Proofs.TypeScript.Parser.DriverTemplateEnd
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.template

open Spec.TypeScript

theorem after_child_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (f : Flavor) (ctx : Initial.Context)
    (pos depth : Nat) (r : Reply) (answer : Initial.Reply Full.Node)
    (hm : ctx.mode = specMode s.mode) (h32 : U32.max < Usize.max)
    (advance : ∀ {v stop tr}, answer = .hit v stop tr → pos ≤ stop)
    (post : dispatch.StagePost (dispatch.CursorValue src.spec pos) s r t answer) :
    after_child src t f (full.project ctx) r ⦃ next u => Delivers src depth (nodePost src s
      (Full.templateSpanReply src.spec ctx pos (rule.decode (.Node f.spanRule)) f.target
        (specGoal f.continuationGoal) answer)) next u ⦄ := by
  obtain ⟨ext, result⟩ := post
  cases r with
  | Err err =>
    simp only [after_child, WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases err with
    | Pending d => exact ⟨result.1, by rw [result.2]; rfl⟩
    | Parse e =>
      cases e
      case Miss => exact ⟨result.1, by rw [result.2]; rfl⟩
      case TooLarge => exact result
      all_goals rw [result]; rfl
  | Ok x =>
    obtain ⟨value, stop, tr, hit, rel, tokens⟩ := result
    obtain ⟨p, unpacked, valid⟩ := cursor.unpack_spec rel (advance hit)
    rw [hit, valid.end_eq]
    simp only [after_child, unpacked, Std.bind_ok]
    let first := { tr with marks :=
      ⟨rule.decode (.Node f.spanRule), f.target.childLabel, pos, p.stop.val⟩ :: tr.marks }
    have quiet : first.observed = tr.observed := by cases f <;> rfl
    exact continuation_spec src s t f ctx p value first depth
      (hm.trans (congrArg specMode ext.1.symm)) h32 ext valid.node_rel valid.gap (by rw [quiet, tokens])

theorem span_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (f : Flavor)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (on : Full.driverRules (rule.decode (.Node f.spanRule)) = true) :
    (do let next ← span q f; ok (next, s)) ⦃ next t =>
      Delivers src (q.depth.val + 1) (fun v out =>
        dispatch.StagePost (EntryRel src.spec q.pos.val (rule.decode (.Node f.spanRule))) s v out
          (Full.Read.run (Full.incremental Full.driverRules) src.spec (q.depth.val + 1)
            (rule.decode (.Node f.spanRule)) ctx q.pos.val)) next t ⦄ := by
  let child := { q with context := full.project (f.childContext ctx) }
  have mode := (child_mode f ctx).trans hm
  rw [span_eq f q ctx hc, Std.bind_ok, WP.spec_ok]
  refine Delivers.mono (Q := nodePost src s
    (nodeRun src.spec (q.depth.val + 1) f.spanRule ctx q.pos.val)) ?_
    (fun _ _ result => (post_span f).mpr result)
  rw [run_span f q.depth.val on]
  apply Delivers.call (Nat.lt_succ_self _)
    (ih.cursorNode (q := child) (ctx := f.childContext ctx) f.childRule (by cases f <;> rfl) mode rfl h)
  intro r t post
  rw [resume, hc]
  refine after_child_spec src s t f ctx q.pos.val (q.depth.val + 1) r _ hm h32 ?_ post
  intro v stop tr hit
  exact nodeRun_le hit

end seedbed_typescript.parser.driver.template
