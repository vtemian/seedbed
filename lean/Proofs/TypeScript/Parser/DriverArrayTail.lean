import Proofs.TypeScript.Parser.DriverArrayProcess
import Proofs.TypeScript.Parser.DriverArrayClose
import Proofs.TypeScript.Parser.DriverPrefix
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.array_binding

open Spec.TypeScript
open list (Head child)

private theorem finish_settled {src : Source} {ctx : Initial.Context} {start : Nat}
    {items : Initial.Items Full.Node} (r : Rule) :
    Full.arrayBindingFinish src ctx start items ≠ .fail (.pending r) := by
  unfold Full.arrayBindingFinish
  split
  · simp
  split <;> simp

abbrev elements (src : Slice U8) (ctx : Initial.Context) (depth : Nat) :=
  Initial.run (Full.incremental Full.driverRules) (specSource src) depth
    .binding_element (ctx.enter .allowIn)

theorem tail_spec (src : Slice U8) (s t : full.Parser) (head : Head)
    (ctx : Initial.Context) (items : Initial.Items Full.Node) (first : Initial.Derivation)
    (depth fuel : Nat) (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src depth)
    (hm : ctx.mode = specMode s.mode) (hc : head.context = full.project ctx)
    (hd : head.depth.val = depth) (saved : head.saved = s.log.live)
    (ext : full.Extends s t) (valid : head.Valid (specSource src) t items)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (bound : (specSource src).length - items.span.stop < fuel) :
    Delivers src (depth + 1) (nodePost src s (Initial.prependReply first
      (Full.arrayBindingTail (specSource src) ctx head.start.val items (elements src ctx depth) fuel)))
      (.Call (.Node .BindingElement) (child head) (.Bindings (.ArrayBinding head))) t := by
  induction fuel generalizing t head items first with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel recur =>
    have mode := hm.trans (congrArg specMode ext.1.symm)
    have cursor : items.span.stop = head.items.span.stop.val := congrArg Span.stop valid.rel.span
    have hi : items.span.stop ≤ (specSource src).length := by rw [cursor]; exact valid.rel.bounds.2
    have allowed : (child head).context = full.project (ctx.enter .allowIn) := by
      simp only [child, hc]
      rfl
    have progress : Full.ArrayProgress (specSource src) (elements src ctx depth) :=
      Full.bindingElementsProgress
    rw [Full.arrayBindingTail_succ progress hi]
    have room : (child head).depth.val < depth + 1 := Nat.lt_succ_of_le hd.le
    apply Delivers.call room (ih t (child head) (.Node .BindingElement)
      (ctx.enter .allowIn) hd ((Initial.Context.enter_mode _ _).trans mode) allowed ext.2.1)
    intro r u post
    change dispatch.StagePost (dispatch.ElementValue (specSource src) head.items.span.stop.val) t r u
      (elements src ctx head.depth.val head.items.span.stop.val) at post
    rw [hd, ← cursor] at post
    obtain ⟨more, reply⟩ := post
    have grow := ext.trans more
    have mode' := mode.trans (congrArg specMode more.1.symm)
    cases r with
    | Err err =>
      cases err with
      | Pending d =>
        simp only [resume, resume_binding, after_element, saved]
        apply WP.spec_bind (trace.Trace.rollback h grow.2.1 grow.2.2.2)
        rintro log ⟨ok, _, tokens⟩
        rw [WP.spec_ok]
        apply Delivers.done
        exact ⟨⟨grow.1, ok, grow.2.2.1, by simp [tokens]⟩, tokens, by rw [reply.2]; rfl⟩
      | Parse e =>
        cases e
        case Miss =>
          rw [reply.2]
          apply WP.spec_mono (close_spec src u head ctx mode' hc grow.2.1 h32
            (valid.lo.trans valid.rel.bounds.1) (valid.rel.grow more.2.2.1))
          rintro ⟨next, out⟩ ⟨r, rfl, result⟩
          apply Delivers.done
          exact dispatch.StagePost.prepend (first := first) grow (by rw [reply.1]; exact ht)
            Full.arrayBindingFinish_committed finish_settled result
        all_goals
          simp only [resume, resume_binding, after_element, WP.spec_ok]
          apply Delivers.done
          refine ⟨grow, ?_⟩
        case TooLarge => exact reply
        all_goals rw [reply]; rfl
    | Ok x =>
      obtain ⟨value, stop, tr, hit, rel, tokens⟩ := reply
      have step := progress hi hit
      have processed : after_element src u head (.Ok x) .Binding ⦃ next out =>
          Processed .Binding (specSource src) t head items
            (Full.arrayEntryReply (specSource src) ctx.mode
              (elements src ctx depth items.span.stop)) next out ⦄ := by
        rw [hit]
        exact process_hit .Binding more valid mode' rel (cursor ▸ step.1) step.2 tokens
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
          saved', start', depth', context', ok, log⟩ := success
        have remaining := Full.arrayEntry_remaining progress hi bound entry
        rw [entry]
        simp only [Full.prependReply_append]
        rw [← start']
        exact recur out after (Full.pushArray items v last (flag.getD true))
          (first.append marks) (context'.trans hc) ((congrArg UScalar.val depth').trans hd)
          (saved'.trans saved) (ext.trans advance) ok
          (by simp [log, ht, Initial.Derivation.append]) remaining

end seedbed_typescript.parser.driver.array_binding
