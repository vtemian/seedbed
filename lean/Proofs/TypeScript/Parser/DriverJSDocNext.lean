import Proofs.TypeScript.Parser.DriverJSDocListClose
import Proofs.TypeScript.Parser.DriverJSDocPrefetch
import Spec.TypeScript.Full.ImportTokenRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsdoc_parameters

open Spec.TypeScript

abbrev child (head : list.Head) : full.Request :=
  ⟨head.items.span.stop, head.depth,
    { head.context with yield_context := false, await_context := false }⟩

abbrev launch (head : list.Head) : Step :=
  .Call (.Node .JsdocParameter) (child head) (.Types (.DocList head))

theorem request_eq (head : list.Head) : request head = ok (launch head) := rfl

abbrev readItem (src : reader.Input) (ctx : Initial.Context) (depth : Nat) :=
  Full.Read.run (Full.incremental Full.driverRules) src.spec depth .jsdoc_parameter (ctx.enter .type)

def Loop (src : reader.Input) (s : full.Parser) (ctx : Initial.Context) (depth fuel : Nat) : Prop :=
  ∀ (t : full.Parser) (head : list.Head) (items : Initial.Items Full.Node)
    (first : Initial.Derivation), head.context = full.project ctx → head.depth.val = depth →
    head.saved = s.log.live → full.Extends s t → head.Valid src.spec t items →
    t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens →
    (items.values = [] ∨ items.trailingComma = true) →
    src.spec.bytes.length - items.span.stop < fuel →
    Delivers src (depth + 1) (listPost src s first
      (Full.jsdocCollect src.spec ctx head.start.val (readItem src ctx depth) items))
      (launch head) t

theorem consumed (src : reader.Input) (s t : full.Parser) (head : list.Head)
    (ctx : Initial.Context) (items : Initial.Items Full.Node) (first : Initial.Derivation)
    (depth fuel : Nat) (hm : ctx.mode = specMode t.mode) (hc : head.context = full.project ctx)
    (hd : head.depth.val = depth) (saved : head.saved = s.log.live) (ext : full.Extends s t)
    (valid : head.Valid src.spec t items)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (bound : src.spec.bytes.length - items.span.stop < fuel + 1)
    (recur : Loop src s ctx depth fuel) {x : dispatch.Value} {value : Full.Node} {stop : Nat}
    (arg : dispatch.DocParameterValue src.spec head.items.span.stop.val t x value stop)
    (step : head.items.span.stop.val < stop) :
    after_item src t head (.Ok x) ⦃ next u => Delivers src (depth + 1)
      (listPost src s first
        (Initial.bindReply (Full.jsdocPrefetch src.spec (ctx.enter .type) value stop) fun v after =>
          Initial.bindReply (Full.commaAfterReply src.spec ctx items v after) fun ys _ =>
            if ys.trailingComma then
              Full.jsdocCollect src.spec ctx head.start.val (readItem src ctx depth) ys
            else Full.jsdocListClose src.spec ctx head.start.val ys)) next u ⦄ := by
  obtain ⟨item, unpack, data⟩ := cursor.unpack_spec arg.1 step.le
  rw [data.end_eq] at arg step ⊢
  simp only [after_item, unpack, Std.bind_ok, listPost]
  step with prefetch_spec src t head.context item ctx hm hc ext.2.1 arg step.le unpack
    as ⟨result, u, answer⟩
  obtain ⟨more, post⟩ := answer
  have grow := ext.trans more
  cases result with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    refine ⟨grow, ?_⟩
    cases e
    case Miss =>
      obtain ⟨_, bad⟩ := Full.jsdocPrefetch_failure post.2
      contradiction
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok pos =>
    obtain ⟨v, q, tr, got, ⟨rfl, rfl⟩, tokens⟩ := post
    obtain ⟨_, le, hi⟩ := Full.jsdocPrefetch_bounds data.bound got
    have advance := Nat.lt_of_lt_of_le step le
    have mode := hm.trans (congrArg specMode more.1.symm)
    rw [got, Full.import_bind_hit, Full.prependReply_append]
    step with list.comma_at_spec src u head item.node pos ctx mode grow.2.1
      (valid.grow more) (data.node_rel.grow more) advance hi as ⟨out, w, answer⟩
    obtain ⟨advanced, reply⟩ := answer
    have ext' := grow.trans advanced
    cases out with
    | Err e =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      refine ⟨ext', ?_⟩
      cases e
      case Miss => exact False.elim (Full.commaAfterReply_committed reply.2)
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
    | Ok after =>
      obtain ⟨ys, last, marks, hit, comma, seen⟩ := reply
      have related := comma
      obtain ⟨saved', start', depth', context', trailing, cursor, ok⟩ := comma
      have history : w.log.tokens.map specToken =
          s.log.tokens.map specToken ++ ((first.append tr).append marks).tokens := by
        simp [seen, tokens, ht, Initial.Derivation.append]
      rw [hit, Full.import_bind_hit, Full.prependReply_append]
      simp only [trailing]
      rw [← start']
      cases flag : ys.trailingComma with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ready := Closing.last (src := src.spec) valid data le hi hit related flag
        exact close_spec src s w after item.node.span.stop ctx ys _ depth
          (mode.trans (congrArg specMode advanced.1.symm)) (context'.trans hc) ext' ok ready history
      | true =>
        simp only [↓reduceIte, request_eq, Std.bind_ok, WP.spec_ok]
        apply recur w after ys ((first.append tr).append marks) (context'.trans hc)
          ((congrArg UScalar.val depth').trans hd) (saved'.trans saved) ext' ok history (.inr flag)
        have bounds := (Full.commaAfterReply_bounds hi hit).2
        have lo : items.span.stop = head.items.span.stop.val := congrArg Span.stop valid.rel.span
        have lt : items.span.stop < last := by
          rw [lo]
          exact Nat.lt_of_lt_of_le advance bounds.1
        rw [cursor]
        exact Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left (lt.trans_le bounds.2) lt)
          (Nat.le_of_lt_succ bound)

end seedbed_typescript.parser.driver.jsdoc_parameters
