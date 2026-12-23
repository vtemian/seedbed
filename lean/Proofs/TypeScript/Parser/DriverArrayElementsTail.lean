import Proofs.TypeScript.Parser.DriverArrayProcess
import Proofs.TypeScript.Parser.DriverChoice
import Spec.TypeScript.Full.ArrayLiteralRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.array

open Spec.TypeScript
open array_binding (Owner Processed after_element process_hit)
open list (Head)

abbrev readElement (src : Slice U8) (ctx : Initial.Context) (depth : Nat) :=
  Initial.run (Full.incremental Full.driverRules) (specSource src) depth .array_element ctx

theorem elements_tail (src : Slice U8) (s t : full.Parser) (head : Head)
    (ctx : Initial.Context) (items : Initial.Items Full.Node) (first : Initial.Derivation)
    (depth fuel : Nat) (h : s.log.Valid) (ih : Children src depth)
    (hm : ctx.mode = specMode s.mode) (hc : head.context = full.project ctx)
    (hd : head.depth.val = depth) (saved : head.saved = s.log.live)
    (ext : full.Extends s t) (valid : head.Valid (specSource src) t items)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (bound : (specSource src).length - items.span.stop < fuel) :
    Delivers src (depth + 1) (relatedPost (dispatch.ItemsValue (specSource src)) s
      (Initial.prependReply first (Full.arrayItemsRest (specSource src) ctx.mode items
        (readElement src ctx depth) fuel))) (Owner.Elements.request head) t := by
  induction fuel generalizing t head items first with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel recur =>
    have mode := hm.trans (congrArg specMode ext.1.symm)
    have cursor : items.span.stop = head.items.span.stop.val := congrArg Span.stop valid.rel.span
    have hi : items.span.stop ≤ (specSource src).length := by rw [cursor]; exact valid.rel.bounds.2
    have progress : Full.ArrayProgress (specSource src) (readElement src ctx depth) :=
      Full.arrayElementsProgress
    rw [Full.arrayItemsRest_succ progress hi fuel]
    let q : full.Request := ⟨head.items.span.stop, head.depth, head.context⟩
    apply Delivers.call (Nat.lt_succ_of_le hd.le)
      (ih t q (.Node .ArrayElement) ctx hd mode hc ext.2.1)
    intro r u post
    change dispatch.StagePost (dispatch.ElementValue (specSource src) head.items.span.stop.val) t r u
      (readElement src ctx head.depth.val head.items.span.stop.val) at post
    rw [hd, ← cursor] at post
    obtain ⟨more, reply⟩ := post
    have grow := ext.trans more
    cases r with
    | Err err =>
      cases err with
      | Pending d =>
        simp only [resume, after_element, saved]
        apply WP.spec_bind (trace.Trace.rollback h grow.2.1 grow.2.2.2)
        rintro log ⟨ok, _, tokens⟩
        rw [WP.spec_ok]
        apply Delivers.done
        exact ⟨⟨grow.1, ok, grow.2.2.1, by simp [tokens]⟩, tokens, by rw [reply.2]; rfl⟩
      | Parse e =>
        cases e
        case Miss =>
          simp only [resume, after_element, WP.spec_ok]
          apply Delivers.done
          rw [reply.2]
          refine ⟨grow, items, items.span.stop, first.append {}, rfl,
            ⟨head.items, rfl, cursor, (valid.grow more).rel.2⟩, ?_⟩
          simp [reply.1, ht, Initial.Derivation.append]
        all_goals
          simp only [resume, after_element, WP.spec_ok]
          apply Delivers.done
          refine ⟨grow, ?_⟩
        case TooLarge => exact reply
        all_goals rw [reply]; rfl
    | Ok x =>
      obtain ⟨value, stop, tr, hit, rel, tokens⟩ := reply
      have step := progress hi hit
      have mode' := mode.trans (congrArg specMode more.1.symm)
      have processed : after_element src u head (.Ok x) .Elements ⦃ next out =>
          Processed .Elements (specSource src) t head items
            (Full.arrayEntryReply (specSource src) ctx.mode
              (readElement src ctx depth items.span.stop)) next out ⦄ := by
        rw [hit]
        exact process_hit .Elements more valid mode' rel (cursor ▸ step.1) step.2 tokens
      apply WP.spec_mono processed
      rintro ⟨next, out⟩ ⟨advance, fail | success⟩
      · obtain ⟨e, rfl, committed, outcome⟩ := fail
        apply Delivers.done
        refine ⟨ext.trans advance, ?_⟩
        cases e
        case Miss => contradiction
        case TooLarge => exact outcome
        all_goals rw [outcome]; rfl
      · obtain ⟨after, v, flag, last, marks, entry, rfl,
          saved', _, depth', context', ok, log⟩ := success
        have remaining := Full.arrayEntry_remaining progress hi bound entry
        rw [entry]
        simp only [Full.prependReply_append]
        exact recur out after (Full.pushArray items v last (flag.getD true))
          (first.append marks) (context'.trans hc) ((congrArg UScalar.val depth').trans hd)
          (saved'.trans saved) (ext.trans advance) ok
          (by simp [log, ht, Initial.Derivation.append]) remaining

end seedbed_typescript.parser.driver.array
