import Proofs.TypeScript.Parser.DriverArrayElementsTail
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.array

open Spec.TypeScript

private theorem past_end (src : Slice U8) (ctx : Initial.Context) (depth pos : Nat)
    (past : (specSource src).length < pos) :
    ∃ why, readElement src ctx depth pos = .fail why ∧ why ≠ .miss ∧
      ∀ r, why ≠ .pending r := by
  cases depth with
  | zero => exact ⟨.exhausted, rfl, by simp, by simp⟩
  | succ depth =>
    refine ⟨.lexical ⟨.invalidPosition, pos⟩, ?_, by simp, by simp⟩
    unfold readElement
    rw [Full.run_incremental_array_element (extra := Full.driverRules) depth rfl, Full.arrayElementReply,
      Initial.scan, ite_eq_left past]

private theorem initial_failure {src : Slice U8} {ctx : Initial.Context} {depth pos : Nat}
    {why : Initial.Failure} (failed : readElement src ctx depth pos = .fail why)
    (committed : why ≠ .miss) :
    Full.arrayItemsRest (specSource src) ctx.mode (Full.emptyArrayItems pos)
      (readElement src ctx depth) ((specSource src).length - pos + 1) = .fail why := by
  rw [Full.arrayItemsRest, Initial.gather]
  simp only [Full.emptyArrayItems, Full.arrayEntryReply, failed]

private theorem beyond_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (head : list.Head) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) (past : (specSource src).length < q.pos.val) :
    Delivers src (q.depth.val + 1) (relatedPost (dispatch.ItemsValue (specSource src)) s
      (Full.arrayItemsRest (specSource src) ctx.mode (Full.emptyArrayItems q.pos.val)
        (readElement src ctx q.depth.val) ((specSource src).length - q.pos.val + 1)))
      (.Call (.Node .ArrayElement) q (.ArrayElements head)) s := by
  obtain ⟨why, failed, committed, settled⟩ := past_end src ctx q.depth.val q.pos.val past
  rw [initial_failure failed committed]
  apply Delivers.call (Nat.lt_succ_self _) (ih s q (.Node .ArrayElement) ctx rfl hm hc h)
  intro r t stage
  change dispatch.StagePost (dispatch.ElementValue (specSource src) q.pos.val) s r t
    (readElement src ctx q.depth.val q.pos.val) at stage
  rw [failed] at stage
  obtain ⟨ext, reply⟩ := stage
  cases r with
  | Ok x =>
    obtain ⟨_, _, _, hit, _⟩ := reply
    contradiction
  | Err err =>
    cases err with
    | Pending d => exact False.elim (settled _ (Initial.Reply.fail.inj reply.2))
    | Parse e =>
      cases e
      case Miss => exact False.elim (committed (Initial.Reply.fail.inj reply.2))
      all_goals
        simp only [resume, array_binding.after_element, WP.spec_ok]
        apply Delivers.done
        refine ⟨ext, ?_⟩
      case TooLarge => exact reply
      all_goals rw [Initial.Reply.fail.inj reply]; rfl

private theorem empty_prefix {α : Type} (reply : Initial.Reply α) :
    Initial.prependReply {} reply = reply := by
  cases reply <;> rfl

theorem elements_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    (do let next ← elements s q; ok (next, s)) ⦃ next t => Delivers src (q.depth.val + 1)
      (relatedPost (dispatch.ItemsValue (specSource src)) s
        (Initial.run (Full.incremental Full.driverRules) (specSource src)
          (q.depth.val + 1) .array_elements ctx q.pos.val)) next t ⦄ := by
  let head : list.Head := ⟨s.log.live, q.pos, q.depth, q.context,
    ⟨⟨q.pos, q.pos⟩, alloc.vec.Vec.new full.NodeId, false⟩⟩
  simp only [elements, trace.Trace.checkpoint, list.begin_eq, array_binding.next_eq,
    Std.bind_ok, WP.spec_ok]
  rw [Full.run_incremental_array_elements (extra := Full.driverRules) q.depth.val rfl]
  refine Delivers.mono (Q := relatedPost (dispatch.ItemsValue (specSource src)) s
    (Full.arrayItemsRest (specSource src) ctx.mode (Full.emptyArrayItems q.pos.val)
      (readElement src ctx q.depth.val) ((specSource src).length - q.pos.val + 1))) ?_
    (fun _ _ result => dispatch.StagePost.tagged result .array_elements "list" q.pos.val)
  by_cases valid : q.pos.val ≤ (specSource src).length
  · have ready := list.Head.Valid.initial (specSource src) s s.log.live q.pos q.depth
      q.context q.pos (Nat.le_refl _) valid
    have tail := elements_tail src s s head ctx (Full.emptyArrayItems q.pos.val) {} q.depth.val
      ((specSource src).length - q.pos.val + 1) h ih hm hc rfl rfl (.refl h) ready
      (by simp) (Nat.lt_succ_self _)
    rw [empty_prefix] at tail
    exact tail
  · exact beyond_spec src s q head ctx hm hc h ih (Nat.lt_of_not_ge valid)

end seedbed_typescript.parser.driver.array
