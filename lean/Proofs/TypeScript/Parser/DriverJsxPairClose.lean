import Proofs.TypeScript.Parser.DriverJsxMismatch
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsx_pair

open Spec.TypeScript

open seedbed_typescript.parser.driver.jsx

def closing (src : Slice U8) (head : Open) (ctx : Initial.Context) (v : Full.Node) : rule.NodeRule × Initial.Context :=
  match head.name with
  | none => (.JsxClosingFragment, ctx)
  | some _ => (.JsxClosingElement, ctx.enter (.jsx (.child (v.jsxName.jsxKey (specSource src)))))

def finish (src : Slice U8) (head : Open) (ctx : Initial.Context)
    (v : Full.Node) (xs : Initial.Items Full.Node) (pos : Nat)
    (child : Initial.Reply Full.Node) : Initial.Reply Full.Node :=
  Initial.bindReply (Initial.optReply pos child) fun last q =>
    match head.name with
    | none => match last with
      | none => .fail (.syntaxError head.lead.q.pos.val)
      | some n => .hit (Full.jsxFragmentNode ctx v xs n) q {}
    | some _ => Full.jsxJoined (specSource src) ctx v (some (xs, last)) q

private theorem publish_pair (src : Slice U8) (s u : full.Parser) (head : Open)
    (ctx : Initial.Context) (v last : Full.Node) (ids : full.Items) (xs : Initial.Items Full.Node)
    (p : full.Parsed) (tr : Initial.Derivation) (depth : Nat) (wide : U32.max < Usize.max)
    (ext : full.Extends s u) (seen : Trace s u tr)
    (valid : head.Valid (specSource src) u ctx v)
    (items : full.ItemsRel (specSource src) u ids xs ids.span.stop.val)
    (close : full.NodeRel (specSource src) u p last p.span.stop.val)
    (le : head.tag.span.stop.val ≤ p.span.stop.val) :
    let node : full.Node := ⟨⟨head.tag.span.start, p.span.stop⟩, full.project ctx,
      if head.name.isSome then .JsxElement head.tag.id ids p.id else .JsxFragment head.tag.id ids p.id⟩
    let built := if head.name.isSome then Full.Node.jsxPair ctx v (some (xs, some last))
      else Full.jsxFragmentNode ctx v xs last
    publish u node ⦃ next out => jsx.Goal src s depth (.hit built p.span.stop.val tr) next out ⦄ := by
  intro node built
  have limits := valid.node.2.2.bounds
  have endLimit := close.2.2.bounds
  rw [valid.node.2.1] at limits
  rw [close.2.1] at endLimit
  have bounds : node.span.start.val ≤ node.span.stop.val ∧
      node.span.stop.val ≤ (specSource src).length :=
    ⟨Nat.le_trans limits.1 le, endLimit.2⟩
  have a := valid.node.2.2
  have b := close.2.2
  unfold full.Means at a b
  apply publish_node (n := node) (v := built) wide ext seen _ rfl
  rw [full.decodeNode, ite_eq_left bounds]
  cases e : head.name <;>
    simp [node, built, e, full.fullFlags_project, a, b, items.2, valid.node.2.1, close.2.1,
      Full.Node.inContext, Full.Node.jsxPair, Full.jsxFragmentNode, specSpan]

theorem close_spec (src : Slice U8) (s t : full.Parser) (head : Open) (ctx : Initial.Context)
    (v : Full.Node) (ids : full.Items) (xs : Initial.Items Full.Node)
    (tr : Initial.Derivation) (h : s.log.Valid) (wide : U32.max < Usize.max)
    (ih : Children src head.lead.q.depth.val) (hm : ctx.mode = specMode t.mode)
    (saved : head.lead.saved = s.log.live)
    (ext : full.Extends s t) (seen : Trace s t tr)
    (valid : head.Valid (specSource src) t ctx v)
    (items : full.ItemsRel (specSource src) t ids xs ids.span.stop.val)
    (le : head.tag.span.stop.val ≤ ids.span.stop.val) :
    let c := closing src head ctx v
    let q := { head.lead.q with pos := ids.span.stop, context := full.project c.2 }
    jsx.Goal src s q.depth.val (Initial.prependReply tr (finish src head ctx v xs ids.span.stop.val
      (nodeRun (specSource src) q.depth.val c.1 c.2 ids.span.stop.val)))
      (.Call (.Node c.1) q (.Jsx (.Close head ids))) t := by
  intro c q
  have plain : plainNode c.1 = true := by cases e : head.name <;> simp [c, closing, e, plainNode, nodeLike]
  have mode : c.2.mode = specMode t.mode := by
    cases e : head.name <;> simp [c, closing, e, Initial.Context.enter_mode, hm]
  apply Delivers.call (Nat.lt_succ_self _) (ih.node (q := q) c.1 plain mode rfl ext.2.1)
  intro r u answer
  obtain ⟨more, reply⟩ := answer
  have grow := ext.trans more
  have fresh := valid.grow more
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [resume, resume_jsx, after_close, saved]
      apply pending_node h grow
      rw [finish, reply.2]; rfl
    | Parse e =>
      cases e
      case Miss =>
        obtain ⟨offset, eq, pos⟩ := absent_spec fresh
        simp only [resume, resume_jsx, after_close, eq, Std.bind_ok, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
        rw [finish, reply.2]
        change _ = Initial.Reply.fail (.syntaxError offset.val)
        rw [pos]
        cases head.name <;> rfl
      all_goals simp only [resume, resume_jsx, after_close, WP.spec_ok]; apply Delivers.done
      all_goals refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [finish, reply]; rfl
  | Ok x =>
    obtain ⟨last, _, tail, hit, ⟨p, rfl, rfl, span, «name»⟩, tokens⟩ := reply
    have order := le.trans (nodeRun_le hit)
    have close : full.NodeRel (specSource src) u p last p.span.stop.val := ⟨rfl, span, «name»⟩
    have good := publish_pair src s u head ctx v last ids xs p (tr.append tail) q.depth.val
      wide grow (concat seen tokens) fresh (items.grow more.2.2.1) close order
    rw [finish, hit]
    cases e : head.name with
    | none =>
      simpa [resume, resume_jsx, after_close, e, fresh.strip_eq, Initial.optReply, Initial.bindReply,
        Initial.prependReply, Initial.Derivation.append] using good
    | some i =>
      have shape := Full.jsxClose_shape (src := specSource src) (extra := Full.driverRules)
        (d := q.depth.val) (ctx := ctx.enter (.jsx (.child (v.jsxName.jsxKey (specSource src))))) (pos := ids.span.stop.val)
        (stop := p.span.stop.val) (v := last) (tr := tail) (by
          simp only [c, closing, e, q] at hit
          exact hit)
      obtain ⟨offset, eq, mismatchEq⟩ := file.result_of_spec (mismatch_spec fresh e close shape xs)
      simp only [resume, resume_jsx, after_close, e, eq, Std.bind_ok]
      cases offset with
      | none =>
        simpa [e, fresh.strip_eq, Full.jsxJoined, ← mismatchEq, Initial.optReply, Initial.bindReply,
          Initial.prependReply, Initial.Derivation.append] using good
      | some k =>
        simp only [failed, Std.bind_ok, WP.spec_ok]
        apply Delivers.done
        exact ⟨grow, by simp [Initial.optReply, Initial.bindReply, Full.jsxJoined, ← mismatchEq,
          Initial.prependReply, full.FailurePost]⟩

end seedbed_typescript.parser.driver.jsx_pair
