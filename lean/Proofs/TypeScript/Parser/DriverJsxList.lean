import Proofs.TypeScript.Parser.DriverJsxListAsk
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsx_list

open Spec.TypeScript

open list (Head)

def Output (src : Slice U8) (s : full.Parser) (ctx : Initial.Context) (attr : Bool)
    (a : Initial.Reply (Initial.Items Full.Node)) : Post :=
  if attr then nodePost src s (Full.jsxMapAttributes ctx a)
  else relatedPost (dispatch.ItemsValue (specSource src)) s a

private theorem next_eq (s : full.Parser) (head : Head) (attr : Bool) (first : Option Usize)
    (v : full.Parsed) :
    after_item s head (last attr) first (.Ok (.Node v)) = (do
      let fresh ← list.append head v v.span.stop false
      let k ← request fresh (initial attr) (some (first.getD v.span.start))
      ok (k, s)) := by
  cases attr <;> cases first <;> simp [last, initial, after_item]

private theorem finish_eq (s : full.Parser) (head : Head) (first : Option Usize) :
    after_item s head .Name first (.Err (.Parse .Miss)) =
      publish s ⟨⟨first.getD head.start, head.items.span.stop⟩, head.context,
        .JsxAttributes head.items⟩ := by cases first <;> rfl

private theorem loop (src : Slice U8) (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (attr : Bool) (start pos : Nat) (values : List Full.Node) (first : Option Usize)
    (tr : Initial.Derivation) (depth fuel : Nat)
    (h : s.log.Valid) (wide : U32.max < Usize.max) (ih : Children src depth)
    (hm : ctx.mode = specMode s.mode) (tsx : ctx.mode = .tsx)
    (hc : Context (specSource src) t attr head.context ctx)
    (hd : head.depth.val = depth) (saved : head.saved = s.log.live)
    (origin : head.start.val = start) (cursor : pos = head.items.span.stop.val)
    (held : first.map UScalar.val = values.head?.map (·.span.start))
    (order : (first.getD head.start).val ≤ pos)
    (ext : full.Extends s t)
    (valid : pos ≤ (specSource src).length →
      head.Valid (specSource src) t ⟨⟨start, pos⟩, values, false⟩)
    (tokens : jsx.Trace s t tr) (bound : (specSource src).length - pos < fuel) :
    Delivers src (depth + 1) (Output src s ctx attr (Initial.prependReply tr
      (Full.jsxItems (Full.jsxReadItem attr (jsx.Run src depth) ctx) start pos values fuel)))
      (ask head (initial attr) first) t := by
  induction fuel generalizing t head pos values first tr with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel recur =>
    rw [Full.jsxItems_succ values fuel
      (fun hit => (Full.jsxReadItem_progress attr tsx rfl rfl rfl hit).1)]
    have mode := hm.trans (congrArg specMode ext.1.symm)
    rw [← hd]
    apply ask_spec src t head ctx attr first _ ext.2.1 (hd.symm ▸ ih) mode hc
    intro u r answer
    rw [hd, ← cursor] at answer
    rw [hd]
    obtain ⟨more, reply⟩ := answer
    have grow := ext.trans more
    cases r with
    | Err err =>
      cases err with
      | Pending target =>
        cases attr <;> simp only [after_item, Output, ↓reduceIte, saved]
        · exact decorators.pending_list h grow (by rw [reply.2]; rfl)
        exact jsx.pending_node h grow (by rw [reply.2]; rfl)
      | Parse e =>
        cases e
        case Miss =>
          have hi := Full.jsxReadItem_bound (src := specSource src) (extra := Full.driverRules)
            (d := depth) (pos := pos) attr tsx rfl rfl rfl (by rw [reply.2]; trivial)
          have rel := ((valid hi).grow more).rel
          have seen : jsx.Trace s u (tr.append {}) := by
            simp [jsx.Trace, reply.1, tokens, Initial.Derivation.append]
          rw [reply.2]
          cases attr
          · simp only [after_item, last, finish, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
            exact Delivers.done ⟨grow, ⟨⟨start, pos⟩, values, false⟩, pos, tr.append {}, rfl,
              ⟨head.items, rfl, cursor, rel.2⟩, seen⟩
          · rw [last, ite_eq_left rfl, finish_eq]
            have startEq : (values.head?.map (·.span.start)).getD start =
                (first.getD head.start).val := by
              rw [← held, ← origin]; cases first <;> rfl
            have ctxEq : head.context = full.project ctx := hc
            apply jsx.publish_node (v := Full.jsxProperties ctx ⟨⟨start, pos⟩, values, false⟩)
              wide grow seen
            · have bounds : (first.getD head.start).val ≤ head.items.span.stop.val ∧
                  head.items.span.stop.val ≤ (specSource src).length := by rw [← cursor]; exact ⟨order, hi⟩
              rw [full.decodeNode, ite_eq_left bounds]
              simp [rel.2, ctxEq, full.fullFlags_project, Full.jsxProperties, Full.Node.inContext,
                startEq, cursor, specSpan]
            · rw [← cursor]; rfl
        all_goals
          cases attr <;> simp only [after_item, WP.spec_ok, Output, ↓reduceIte] <;>
            apply Delivers.done <;> refine ⟨grow, ?_⟩
        all_goals first | exact reply | rw [reply]; rfl
    | Ok x =>
      obtain ⟨v, _, trace, hit, ⟨item, rfl, rfl, span, means⟩, seen⟩ := reply
      have advance := Full.jsxReadItem_progress attr tsx rfl rfl rfl hit
      have ok := (valid (Nat.le_trans advance.1.le advance.2)).grow more
      have remaining := Nat.lt_of_lt_of_le
        (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le advance.1 advance.2) advance.1)
        (Nat.le_of_lt_succ bound)
      rw [hit, next_eq]
      simp only [Full.prependReply_append]
      step with list.append_spec src u head item item.span.stop false ok means
        (cursor ▸ advance.1) advance.2 as ⟨after, saved', start', depth', context', _, fresh⟩
      simp only [request_eq, Std.bind_ok, WP.spec_ok]
      refine recur u after item.span.stop.val (values ++ [v]) (some (first.getD item.span.start))
        (tr.append trace) ?_ ((congrArg UScalar.val depth').trans hd) (saved'.trans saved)
        ((congrArg UScalar.val start').trans origin) (congrArg Span.stop fresh.rel.span)
        ?_ ?_ grow (fun _ => fresh) (jsx.concat tokens seen) remaining
      · rw [context']; exact hc.grow more
      · cases first <;> cases values <;> simp_all [specSpan]
      · cases first
        · have hb := means.bounds
          rw [span] at hb
          exact hb.1
        exact Nat.le_trans order advance.1.le

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (attr : Bool) (hm : ctx.mode = specMode s.mode) (tsx : ctx.mode = .tsx)
    (hc : Context (specSource src) s attr q.context ctx)
    (h : s.log.Valid) (wide : U32.max < Usize.max) (ih : Children src q.depth.val) :
    (do let next ← start s q (initial attr); ok (next, s))
      ⦃ next u => Delivers src (q.depth.val + 1) (Output src s ctx attr
        (Full.jsxItems (Full.jsxReadItem attr (jsx.Run src q.depth.val) ctx)
          q.pos.val q.pos.val [] ((specSource src).length - q.pos.val + 1))) next u ⦄ := by
  let head : Head := ⟨s.log.live, q.pos, q.depth, q.context,
    ⟨⟨q.pos, q.pos⟩, alloc.vec.Vec.new full.NodeId, false⟩⟩
  simp only [start, trace.Trace.checkpoint, list.begin_eq, request_eq, Std.bind_ok, WP.spec_ok]
  have result := loop src s s head ctx attr q.pos.val q.pos.val [] none {} q.depth.val
    ((specSource src).length - q.pos.val + 1) h wide ih hm tsx hc rfl rfl rfl rfl rfl
    (Nat.le_refl _) (.refl h) (fun hi => list.Head.Valid.initial _ _ _ _ _ _ _ (Nat.le_refl _) hi)
    (by simp [jsx.Trace]) (Nat.lt_succ_self _)
  have empty (a : Initial.Reply (Initial.Items Full.Node)) : Initial.prependReply {} a = a := by
    cases a with
    | fail => rfl
    | hit x p tr => cases tr; rfl
  rw [empty] at result
  exact result

end seedbed_typescript.parser.driver.jsx_list
