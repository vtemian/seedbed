import Proofs.TypeScript.Parser.DriverJsxCommon
import Proofs.TypeScript.Parser.DriverDecoratorRest
import Spec.TypeScript.Full.JsxListProgress
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsx_list

open Spec.TypeScript

open list (Head)

def ask (head : Head) (part : Part) (first : Option Usize) : Step :=
  let k := match part with
    | .Child => rule.NodeRule.JsxChild
    | .Spread => .JsxSpreadAttribute
    | .Name => .JsxAttribute
  .Call (.Node k) ⟨head.items.span.stop, head.depth, head.context⟩
    (.Jsx (.List head part first))

theorem request_eq (head : Head) (part : Part) (first : Option Usize) :
    request head part first = ok (ask head part first) := by
  cases part <;> exact Std.bind_ok _ _

def initial (attr : Bool) : Part := if attr then .Spread else .Child
def last (attr : Bool) : Part := if attr then .Name else .Child

def Context (src : Source) (s : full.Parser) (attr : Bool) (hc : full.Context) (ctx : Initial.Context) :
    Prop := if attr then hc = full.project ctx else Linked src s hc ctx

theorem Context.grow {src : Source} {s t : full.Parser} {attr : Bool}
    {hc : full.Context} {ctx : Initial.Context} (h : Context src s attr hc ctx)
    (ext : full.Extends s t) : Context src t attr hc ctx := by
  cases attr
  · exact Linked.grow h ext
  · exact h

theorem ask_spec (src : reader.Input) (s : full.Parser) (head : Head) (ctx : Initial.Context)
    (attr : Bool) (first : Option Usize) (post : Post)
    (h : s.log.Valid) (ih : Children src head.depth.val) (hm : ctx.mode = specMode s.mode)
    (hc : Context src.spec s attr head.context ctx)
    (next : ∀ t r, nodePost src s (Full.jsxReadItem attr (jsx.Run src head.depth.val) ctx
      head.items.span.stop.val) r t →
      after_item t head (last attr) first r ⦃ k u => Delivers src (head.depth.val + 1) post k u ⦄) :
    Delivers src (head.depth.val + 1) post (ask head (initial attr) first) s := by
  let q : full.Request := ⟨head.items.span.stop, head.depth, head.context⟩
  cases attr
  · apply Delivers.call (Nat.lt_succ_self _) (ih s q (.Node .JsxChild) ctx rfl hm hc h)
    intro r t answer
    exact next t r answer
  apply Delivers.call (Nat.lt_succ_self _) (ih s q (.Node .JsxSpreadAttribute) ctx rfl hm hc h)
  intro r t answer
  by_cases miss : r = .Err (.Parse .Miss)
  · subst r
    obtain ⟨ext, tokens, failed⟩ := answer
    simp only [initial, resume, resume_jsx, after_item, finish, request_eq, Std.bind_ok]
    erw [WP.spec_ok]
    apply Delivers.call (Nat.lt_succ_self _) (ih t q (.Node .JsxAttribute) ctx rfl
      (hm.trans (congrArg specMode ext.1.symm)) hc ext.2.1)
    intro r u post
    apply next u r
    rw [Full.jsxReadItem, ite_eq_left rfl, Full.jsxAttributeItem]
    change jsx.Run src head.depth.val .jsx_spread_attribute ctx head.items.span.stop.val =
      .fail .miss at failed
    rw [failed, Initial.choiceReply]
    exact dispatch.StagePost.retry ext tokens post
  · have eq : resume src t (.Jsx (.List head .Spread first)) r =
        after_item t head .Name first r := by
      cases r with
      | Ok v => cases v <;> rfl
      | Err e =>
        cases e with
        | Pending => rfl
        | Parse p => cases p <;> first | rfl | exact False.elim (miss rfl)
    simp only [initial, ↓reduceIte, eq]
    exact next t r (dispatch.StagePost.keep answer miss _)

end seedbed_typescript.parser.driver.jsx_list
