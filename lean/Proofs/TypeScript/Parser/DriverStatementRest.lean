import Proofs.TypeScript.Parser.DriverDecoratorRest
import Spec.TypeScript.Full.StatementListRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.statements

open Spec.TypeScript
open list (Head)

abbrev readStatement (src : Slice U8) (ctx : Initial.Context) (depth : Nat) :=
  Initial.run (Full.incremental Full.driverRules) (specSource src) depth .statement_list_item ctx

def ask (head : Head) : Step :=
  .Call (.Node .StatementListItem) ⟨head.items.span.stop, head.depth, head.context⟩ (.Statements (.List head))

theorem request_eq (head : Head) : request head = ok (ask head) := rfl

theorem rest_spec (src : Slice U8) (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (start pos : Nat) (values : List Full.Node) (first : Initial.Derivation) (depth fuel : Nat)
    (h : s.log.Valid) (ih : Children src depth) (hm : ctx.mode = specMode s.mode)
    (hc : head.context = full.project ctx) (hd : head.depth.val = depth)
    (saved : head.saved = s.log.live) (ext : full.Extends s t)
    (valid : head.Valid (specSource src) t ⟨⟨start, pos⟩, values, false⟩)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (bound : (specSource src).length - pos < fuel) :
    Delivers src (depth + 1) (relatedPost (dispatch.ItemsValue (specSource src)) s
      (Initial.prependReply first (Full.decoratorRest (readStatement src ctx depth)
        start pos values fuel))) (ask head) t := by
  induction fuel generalizing t head pos values first with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel recur =>
    have mode := hm.trans (congrArg specMode ext.1.symm)
    have cursor : pos = head.items.span.stop.val := congrArg Span.stop valid.rel.span
    rw [Full.decoratorRest_succ (readStatement src ctx depth) start pos values fuel
      (fun hit => (Full.statementItem_progress hit).1)]
    let q : full.Request := ⟨head.items.span.stop, head.depth, head.context⟩
    apply Delivers.call (Nat.lt_succ_of_le hd.le)
      (ih t q (.Node .StatementListItem) ctx hd mode hc ext.2.1)
    intro r u post
    change dispatch.StagePost (NodeValue (specSource src)) t r u
      (readStatement src ctx head.depth.val head.items.span.stop.val) at post
    rw [hd, ← cursor] at post
    obtain ⟨more, reply⟩ := post
    have grow := ext.trans more
    cases r with
    | Err err =>
      cases err with
      | Pending d =>
        simp only [resume, resume_statement, after_item, saved]
        exact decorators.pending_list h grow (by rw [reply.2]; rfl)
      | Parse e =>
        cases e
        case Miss =>
          simp only [resume, resume_statement, after_item, WP.spec_ok]
          rw [reply.2]
          apply Delivers.done
          refine ⟨grow, ⟨⟨start, pos⟩, values, false⟩, pos, first.append {}, rfl,
            ⟨head.items, rfl, cursor, (valid.grow more).rel.2⟩, ?_⟩
          simp [reply.1, ht, Initial.Derivation.append]
        all_goals
          simp only [resume, resume_statement, after_item, WP.spec_ok]
          apply Delivers.done
          refine ⟨grow, ?_⟩
        case TooLarge => exact reply
        all_goals rw [reply]; rfl
    | Ok x =>
      obtain ⟨node, _, tr, hit, ⟨item, rfl, rfl, _, means⟩, tokens⟩ := reply
      have advance := Full.statementItem_progress hit
      have remaining := Nat.lt_of_lt_of_le
        (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le advance.1 advance.2) advance.1)
        (Nat.le_of_lt_succ bound)
      rw [hit]
      simp only [resume, resume_statement, after_item, Full.prependReply_append]
      step with list.append_spec src u head item item.span.stop false (valid.grow more) means
        (cursor ▸ advance.1) advance.2 as ⟨after, saved', _, depth', context', _, ok⟩
      simp only [request_eq, Std.bind_ok, WP.spec_ok]
      exact recur u after item.span.stop.val (values ++ [node]) (first.append tr)
        (context'.trans hc) ((congrArg UScalar.val depth').trans hd) (saved'.trans saved)
        grow ok (by simp [tokens, ht, Initial.Derivation.append]) remaining

end seedbed_typescript.parser.driver.statements
