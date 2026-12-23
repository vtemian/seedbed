import Proofs.TypeScript.Parser.DriverCut
import Proofs.TypeScript.Parser.DriverList
import Spec.TypeScript.Full.ArrayItemsRun
import Spec.TypeScript.Full.DecoratorListRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.decorators

open Spec.TypeScript
open list (Head)

abbrev readDecorator (src : Slice U8) (ctx : Initial.Context) (depth : Nat) :=
  Initial.run (Full.incremental Full.driverRules) (specSource src) depth .decorator ctx

def ask (head : Head) : Step :=
  .Call (.Node .Decorator) ⟨head.items.span.stop, head.depth, head.context⟩ (.Decorators head)

theorem request_eq (head : Head) : request head = ok (ask head) := rfl

theorem pending_list {src : Slice U8} {s t : full.Parser} {target : rule.Rule} {depth : Nat}
    {answer : Initial.Reply (Initial.Items Full.Node)} (h : s.log.Valid) (ext : full.Extends s t)
    (eq : answer = .fail (.pending (rule.decode target))) :
    pending t s.log.live target ⦃ next u => Delivers src depth
      (relatedPost (dispatch.ItemsValue (specSource src)) s answer) next u ⦄ := by
  unfold pending
  apply WP.spec_bind (trace.Trace.rollback h ext.2.1 ext.2.2.2)
  rintro log ⟨valid, _, tokens⟩
  rw [WP.spec_ok]
  apply Delivers.done
  exact ⟨⟨ext.1, valid, ext.2.2.1, by simp [tokens]⟩, tokens, eq⟩

private theorem nonempty {src : Source} {t : full.Parser} {head : Head}
    {items : Initial.Items Full.Node} (valid : head.Valid src t items)
    (someItem : items.values ≠ []) : alloc.vec.Vec.is_empty head.items.values = ok false := by
  have ne : head.items.values.val ≠ [] := by
    intro empty
    have ids := valid.ids
    rw [empty] at ids
    have eq : some ([] : List Full.Node) = some items.values := ids
    exact someItem (Option.some.inj eq.symm)
  simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, ne]

theorem rest_spec (src : Slice U8) (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (start pos : Nat) (values : List Full.Node) (first : Initial.Derivation) (depth fuel : Nat)
    (h : s.log.Valid) (ih : Children src depth) (hm : ctx.mode = specMode s.mode)
    (hc : head.context = full.project ctx) (hd : head.depth.val = depth)
    (saved : head.saved = s.log.live) (ext : full.Extends s t)
    (valid : head.Valid (specSource src) t ⟨⟨start, pos⟩, values, false⟩) (ne : values ≠ [])
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (bound : (specSource src).length - pos < fuel) :
    Delivers src (depth + 1) (relatedPost (dispatch.ItemsValue (specSource src)) s
      (Initial.prependReply first (Full.decoratorRest (readDecorator src ctx depth)
        start pos values fuel))) (ask head) t := by
  induction fuel generalizing t head pos values first with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel recur =>
    have mode := hm.trans (congrArg specMode ext.1.symm)
    have cursor : pos = head.items.span.stop.val := congrArg Span.stop valid.rel.span
    rw [Full.decoratorRest_succ (readDecorator src ctx depth) start pos values fuel
      (fun hit => (Full.incremental_decorator_progress hit).1)]
    let q : full.Request := ⟨head.items.span.stop, head.depth, head.context⟩
    apply Delivers.call (Nat.lt_succ_of_le hd.le)
      (ih t q (.Node .Decorator) ctx hd mode hc ext.2.1)
    intro r u post
    change dispatch.StagePost (NodeValue (specSource src)) t r u
      (readDecorator src ctx head.depth.val head.items.span.stop.val) at post
    rw [hd, ← cursor] at post
    obtain ⟨more, reply⟩ := post
    have grow := ext.trans more
    cases r with
    | Err err =>
      cases err with
      | Pending d =>
        simp only [resume, after_item, saved]
        exact pending_list h grow (by rw [reply.2]; rfl)
      | Parse e =>
        cases e
        case Miss =>
          simp only [resume, after_item, nonempty valid ne, Std.bind_ok, Bool.false_eq_true,
            ↓reduceIte, WP.spec_ok]
          rw [reply.2]
          apply Delivers.done
          refine ⟨grow, ⟨⟨start, pos⟩, values, false⟩, pos, first.append {}, rfl,
            ⟨head.items, rfl, cursor, (valid.grow more).rel.2⟩, ?_⟩
          simp [reply.1, ht, Initial.Derivation.append]
        all_goals
          simp only [resume, after_item, WP.spec_ok]
          apply Delivers.done
          refine ⟨grow, ?_⟩
        case TooLarge => exact reply
        all_goals rw [reply]; rfl
    | Ok x =>
      obtain ⟨node, _, tr, hit, ⟨item, rfl, rfl, _, means⟩, tokens⟩ := reply
      have advance := Full.incremental_decorator_progress hit
      have remaining := Nat.lt_of_lt_of_le
        (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le advance.1 advance.2) advance.1)
        (Nat.le_of_lt_succ bound)
      rw [hit]
      simp only [resume, after_item, Full.prependReply_append]
      step with list.append_spec src u head item item.span.stop false (valid.grow more) means
        (cursor ▸ advance.1) advance.2 as ⟨after, saved', _, depth', context', _, ok⟩
      simp only [request_eq, Std.bind_ok, WP.spec_ok]
      exact recur u after item.span.stop.val (values ++ [node]) (first.append tr)
        (context'.trans hc) ((congrArg UScalar.val depth').trans hd) (saved'.trans saved)
        grow ok (by simp) (by simp [tokens, ht, Initial.Derivation.append]) remaining

end seedbed_typescript.parser.driver.decorators
