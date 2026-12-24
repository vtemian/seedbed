import Proofs.TypeScript.Parser.DriverListComma
import Proofs.TypeScript.Parser.DriverObjectClose
import Proofs.TypeScript.Parser.DriverPrefix
import Proofs.TypeScript.Parser.DriverCursorRead
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.object_binding

open Spec.TypeScript
open list (Head child)

abbrev properties (src : Slice U8) (ctx : Initial.Context) (depth : Nat) :=
  Initial.run (Full.incremental Full.driverRules) (specSource src) depth
    .binding_property (ctx.enter .allowIn)

theorem tail_spec (src : Slice U8) (s t : full.Parser) (head : Head)
    (ctx : Initial.Context) (items : Initial.Items Full.Node) (first : Initial.Derivation)
    (depth fuel : Nat) (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src depth)
    (hm : ctx.mode = specMode s.mode) (hc : head.context = full.project ctx)
    (hd : head.depth.val = depth) (saved : head.saved = s.log.live)
    (ext : full.Extends s t) (valid : head.Valid (specSource src) t items)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (bound : (specSource src).length - items.span.stop < fuel) :
    Delivers src (depth + 1) (nodePost src s (Initial.prependReply first
      (Full.objectBindingTail (specSource src) ctx head.start.val items (properties src ctx depth))))
      (.Call (.Node .BindingProperty) (child head) (.Bindings (.ObjectBinding head))) t := by
  induction fuel generalizing t head items first with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel recur =>
    have mode := hm.trans (congrArg specMode ext.1.symm)
    have itemEnd : items.span.stop = head.items.span.stop.val := congrArg Span.stop valid.rel.span
    have hi : items.span.stop ≤ (specSource src).length := by rw [itemEnd]; exact valid.rel.bounds.2
    have allowed : (child head).context = full.project (ctx.enter .allowIn) := by
      simp only [child, hc]
      rfl
    have progress : Full.ArrayProgress (specSource src) (properties src ctx depth) :=
      Full.bindingPropertiesProgress
    rw [Full.objectBindingTail_succ progress]
    have room : (child head).depth.val < depth + 1 := Nat.lt_succ_of_le hd.le
    have ih' : Children src (child head).depth.val := hd.symm ▸ ih
    apply Delivers.call room (ih'.cursorNode (q := child head) (ctx := ctx.enter .allowIn) .BindingProperty rfl
        ((Initial.Context.enter_mode _ _).trans mode) allowed ext.2.1)
    intro r u post
    change dispatch.StagePost (dispatch.CursorValue (specSource src) head.items.span.stop.val) t r u
      (properties src ctx head.depth.val head.items.span.stop.val) at post
    rw [hd, ← itemEnd] at post
    obtain ⟨more, reply⟩ := post
    have grow := ext.trans more
    have mode' := mode.trans (congrArg specMode more.1.symm)
    cases r with
    | Err err =>
      cases err with
      | Pending d =>
        simp only [resume, resume_binding, after_property, saved]
        apply WP.spec_bind (trace.Trace.rollback h grow.2.1 grow.2.2.2)
        rintro log ⟨ok, _, tokens⟩
        rw [WP.spec_ok]
        apply Delivers.done
        exact ⟨⟨grow.1, ok, grow.2.2.1, by simp [tokens]⟩, tokens, by rw [reply.2]; rfl⟩
      | Parse e =>
        cases e
        case Miss =>
          rw [reply.2]
          exact close_delivers (first := first) mode' hc h32 grow (valid.grow more)
            (by rw [reply.1]; exact ht)
        all_goals
          simp only [resume, resume_binding, after_property, WP.spec_ok]
          apply Delivers.done
          refine ⟨grow, ?_⟩
        case TooLarge => exact reply
        all_goals rw [reply]; rfl
    | Ok x =>
      obtain ⟨value, stop, tr, hit, hv, tokens⟩ := reply
      have step := progress hi hit
      obtain ⟨item, unpack, validItem⟩ := cursor.unpack_spec hv step.1.le
      rw [validItem.end_eq] at step hit
      rw [hit]
      simp only [resume, resume_binding, after_property, unpack, Std.bind_ok, separator]
      step with list.comma_at_spec src u head item.node item.stop ctx mode' grow.2.1
        (valid.grow more) validItem.node_rel (itemEnd ▸ step.1) step.2 as ⟨result, out, answer⟩
      obtain ⟨advanced, post⟩ := answer
      have ext' := grow.trans advanced
      cases result with
      | Err e =>
        simp only [failed, Std.bind_ok, WP.spec_ok]
        apply Delivers.done
        refine ⟨ext', ?_⟩
        cases e
        case Miss => exact False.elim (Full.commaAfterReply_committed post.2)
        case TooLarge => exact post
        all_goals rw [post]; rfl
      | Ok after =>
        obtain ⟨next, last, marks, entry,
          ⟨saved', start', depth', context', trailing, stop', ok⟩, log⟩ := post
        have remaining := Full.commaEntry_remaining progress hi bound hit entry
        have history : out.log.tokens.map specToken =
            s.log.tokens.map specToken ++ (first.append (tr.append marks)).tokens := by
          simp [log, tokens, ht, Initial.Derivation.append]
        rw [entry]
        simp only [Full.prependReply_append, trailing]
        rw [← start']
        cases next.trailingComma with
        | true =>
          simp only [↓reduceIte, property_eq, Std.bind_ok, WP.spec_ok]
          exact recur out after next (first.append (tr.append marks)) (context'.trans hc)
            ((congrArg UScalar.val depth').trans hd) (saved'.trans saved) ext' ok history
            (by rw [stop']; exact remaining)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact close_delivers (mode'.trans (congrArg specMode advanced.1.symm))
            (context'.trans hc) h32 ext' ok history

end seedbed_typescript.parser.driver.object_binding
