import Proofs.TypeScript.Parser.DriverPending
import Proofs.TypeScript.Parser.DriverParenPublish
import Proofs.TypeScript.Parser.DriverYieldLex
import Spec.TypeScript.Full.IncrementalGrowth
import Spec.TypeScript.Full.ImportBodyRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.import_tail

open Spec.TypeScript

structure Ready (src : Slice U8) (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (arg : Full.Node) (attrs : Option Full.Node) (first : Initial.Derivation) : Prop where
  mode : ctx.mode = specMode t.mode
  context : head.q.context = full.project ctx
  valid : s.log.Valid
  wide : U32.max < Usize.max
  children : Children src head.q.depth.val
  saved : head.saved = s.log.live
  ext : full.Extends s t
  bounds : head.start.val ≤ head.q.pos.val ∧ head.q.pos.val ≤ (specSource src).length
  argument : full.Means (specSource src) t head.arg arg
  attributes : full.resolveOptional (full.decode (specSource src) t.nodes.val) head.attrs = some attrs
  tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens

abbrev child (src : Slice U8) (head : Head) (ctx : Initial.Context) :=
  Initial.run (Full.incremental Full.driverRules) (specSource src) head.q.depth.val
    .type_arguments ctx head.q.pos.val

abbrev result (head : Head) (ctx : Initial.Context) (arg : Full.Node)
    (attrs qualifierNode : Option Full.Node) (first : Initial.Derivation)
    (a : Initial.Reply Full.Delimited) :=
  Initial.prependReply first (Full.importArguments ctx head.start.val arg attrs qualifierNode
    head.q.pos.val a)

variable {src : Slice U8} {s t : full.Parser} {head : Head} {ctx : Initial.Context}
  {arg : Full.Node} {attrs qualifierNode : Option Full.Node} {first : Initial.Derivation}
  {id : Option full.NodeId}

theorem Ready.finish_spec (h : Ready src s t head ctx arg attrs first)
    (qual : full.resolveOptional (full.decode (specSource src) t.nodes.val) id = some qualifierNode)
    (u : full.Parser) (stop : Usize) (args : Option full.Items) (xs : Option Full.Delimited)
    (last : Initial.Derivation) (ext : full.Extends t u)
    (bounds : head.start.val ≤ stop.val ∧ stop.val ≤ (specSource src).length)
    (resolved : full.resolveOptionalItems (specSource src)
      (full.decode (specSource src) u.nodes.val) args = some (xs.map Full.Delimited.items))
    (seen : u.log.tokens.map specToken = t.log.tokens.map specToken ++ last.tokens) :
    finish u head id stop args ⦃ next out => Delivers src (head.q.depth.val + 1)
      (nodePost src s (.hit (Full.Node.imported ctx ⟨head.start.val, stop.val⟩ arg attrs qualifierNode xs)
        stop.val (first.append (last.append {})))) next out ⦄ := by
  let node : full.Node :=
    ⟨⟨head.start, stop⟩, head.q.context, .ImportType head.arg head.attrs id args⟩
  have means := h.argument.grow (b := u) ext.2.2.1
  unfold full.Means at means
  have hd : full.decodeNode (specSource src) (full.decode (specSource src) u.nodes.val) node =
      some (Full.Node.imported ctx ⟨head.start.val, stop.val⟩ arg attrs qualifierNode xs) := by
    rw [full.decodeNode, ite_eq_left bounds]
    simp only [node, h.context, means, arrow.optional_grow (t := u) h.attributes ext.2.2.1,
      arrow.optional_grow (t := u) qual ext.2.2.1, resolved]
    rfl
  unfold finish
  apply WP.spec_mono (publish_spec (s := u) ext.2.1 h.wide hd rfl)
  rintro ⟨next, out⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨p, rfl, rel⟩)⟩
  · exact Delivers.done ⟨(h.ext.trans ext).trans grow, Or.inl size⟩
  apply Delivers.done
  refine ⟨(h.ext.trans ext).trans grow, _, _, _, rfl, ⟨p, rfl, rel⟩, ?_⟩
  simp [same, seen, h.tokens, Initial.Derivation.append]

theorem Ready.call_spec (h : Ready src s t head ctx arg attrs first)
    (qual : full.resolveOptional (full.decode (specSource src) t.nodes.val) id = some qualifierNode) :
    Delivers src (head.q.depth.val + 1)
      (nodePost src s (result head ctx arg attrs qualifierNode first (child src head ctx)))
      (.Call (.Delimited .TypeArguments) head.q (.Types (.ImportArguments head id))) t := by
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t head.q (.Delimited .TypeArguments) ctx rfl h.mode h.context h.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.DelimitedValue (specSource src)) t r u
    (child src head ctx) at post
  obtain ⟨more, reply⟩ := post
  have grow := h.ext.trans more
  simp only [resume, resume_type]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_arguments, h.saved]
      exact pending_spec h.valid grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        rw [reply.2]
        exact h.finish_spec qual u head.q.pos none none {} more h.bounds rfl (by simp [reply.1])
      all_goals
        simp only [after_arguments, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok value =>
    obtain ⟨v, _, tr, hit, ⟨span, items, rfl, rel⟩, tokens⟩ := reply
    have progress := Full.incremental_progress (r := .type_arguments) rfl h.bounds.2 hit
    rw [rel.cursor] at progress
    rw [hit, rel.cursor]
    let last := { tr with marks :=
      ⟨.import_type_body, "arguments", head.q.pos.val, span.stop.val⟩ :: tr.marks }
    refine h.finish_spec qual u span.stop (some items) (some v) last more
      ⟨h.bounds.1.trans progress.1.le, rel.bound⟩ ?_ tokens
    rw [full.resolveOptionalItems, rel.inner.2]
    rfl

theorem Ready.arguments_spec (h : Ready src s t head ctx arg attrs first)
    (qual : full.resolveOptional (full.decode (specSource src) t.nodes.val) id = some qualifierNode) :
    arguments src t head id ⦃ next out => Delivers src (head.q.depth.val + 1)
      (nodePost src s (result head ctx arg attrs qualifierNode first (Full.namedTypeArguments
        (specSource src) ctx false head.q.pos.val (child src head ctx)))) next out ⦄ := by
  unfold arguments Full.namedTypeArguments
  step as ⟨item, hs⟩
  simp only [specGoal, ← h.mode] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    exact Delivers.done ⟨h.ext, rfl⟩
  | Ok x =>
    simp only [specScan, yield_expression.preceding_line_break_eq, Std.bind_ok, Full.namedTypeAttach,
      Bool.not_false, Bool.true_or, Bool.and_true]
    cases (specToken x).precedingLineBreak with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact h.finish_spec qual t head.q.pos none none {} (.refl h.ext.2.1) h.bounds rfl (by simp)
    | false =>
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact h.call_spec qual

end seedbed_typescript.parser.driver.import_tail
