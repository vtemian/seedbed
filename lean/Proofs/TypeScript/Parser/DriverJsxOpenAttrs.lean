import Proofs.TypeScript.Parser.DriverJsxOpenEnd
import Proofs.TypeScript.Parser.DriverDecoratorRest
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsx_open

open Spec.TypeScript

open seedbed_typescript.parser.driver.jsx

structure Ready (src : Slice U8) (s t : full.Parser) (lead : Lead) (ctx : Initial.Context)
    (left : Token) (first : Initial.Derivation) (pos : Usize) : Prop where
  context : lead.q.context = full.project ctx
  mode : ctx.mode = specMode t.mode
  valid : s.log.Valid
  wide : U32.max < Usize.max
  children : Children src lead.q.depth.val
  saved : lead.saved = s.log.live
  ext : full.Extends s t
  start : left.span.start = lead.start.val
  lo : lead.start.val ≤ pos.val
  seen : Trace s t first

def deliver (src : Slice U8) (lead : Lead) (ctx : Initial.Context) (first : Initial.Derivation)
    (rest : Initial.Reply Full.JsxFront) : Initial.Reply Full.Node :=
  Initial.bindReply (Initial.markReply .jsx_opening_element "head" lead.q.pos.val
    (Initial.prependReply first rest)) (Full.jsxFinishHead (specSource src) ctx)

def properties (src : Slice U8) (lead : Lead) (ctx : Initial.Context) (left : Token)
    («name» : Full.Node) (args : Option Full.Delimited) (pos : Nat) : Initial.Reply Full.JsxFront :=
  Initial.bindReply (Run src lead.q.depth.val .jsx_attributes ctx pos) fun attrs stop =>
    .hit (left, «name», args, attrs) stop {}

variable {src : Slice U8} {s t : full.Parser} {lead : Lead} {ctx : Initial.Context}
  {left : Token} {first : Initial.Derivation} {pos : Usize}

theorem Ready.advance (h : Ready src s t lead ctx left first pos)
    (u : full.Parser) (stop : Usize) (last : Initial.Derivation) (grow : full.Extends t u)
    (le : pos.val ≤ stop.val) (trace : Trace t u last) :
    Ready src s u lead ctx left (first.append last) stop :=
  ⟨h.context, h.mode.trans (congrArg specMode grow.1.symm), h.valid, h.wide, h.children, h.saved,
    h.ext.trans grow, h.start, h.lo.trans le, concat h.seen trace⟩

private theorem Ready.end_spec (h : Ready src s t lead ctx left first pos)
    («name» attrs : full.NodeId) (types : Option full.Items) (key value : Full.Node)
    (args : Option Full.Delimited)
    (keyId : full.Means (specSource src) t «name» key)
    (valueId : full.Means (specSource src) t attrs value)
    (resolved : full.resolveOptionalItems (specSource src) (full.decode (specSource src) t.nodes.val)
      types = some (args.map Full.Delimited.items)) :
    (do let (r, u) ← «end» src t pos
        match r with
        | .Ok pair =>
          let (closed, stop) := pair
          if closed then
            publish u ⟨⟨lead.start, stop⟩, lead.q.context, .JsxSelfClosingElement «name» types attrs⟩
          else publish u ⟨⟨lead.start, stop⟩, lead.q.context, .JsxOpeningElement «name» types attrs⟩
        | .Err e => do let k ← failed e; ok (k, u))
      ⦃ next u => jsx.Goal src s lead.q.depth.val (Initial.prependReply first
        (Full.jsxFinishHead (specSource src) ctx (left, key, args, value) pos.val)) next u ⦄ := by
  apply WP.spec_bind (jsx_open.end_spec src t pos ctx h.mode h.ext.2.1)
  rintro ⟨r, u⟩ ⟨grow, result⟩
  have ext := h.ext.trans grow
  rw [Full.jsxFinishHead]
  cases r with
  | Err e =>
    simp [failed]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases e
    case Miss => exact False.elim (Full.jsxOpenEnd_committed result.2)
    case TooLarge => exact result
    all_goals rw [result]; rfl
  | Ok pair =>
    obtain ⟨closed, stop⟩ := pair
    obtain ⟨⟨flag, right⟩, _, last, hit, ⟨rfl, e, rfl, lo, hi⟩, trace⟩ := result
    have bounds : lead.start.val ≤ stop.val ∧ stop.val ≤ (specSource src).length :=
      ⟨h.lo.trans lo, hi⟩
    have keyMeans := keyId.grow (b := u) grow.2.2.1
    have attrsMeans := valueId.grow (b := u) grow.2.2.1
    have argsMeans := full.resolveOptionalItems_grow (t := u) resolved grow.2.2.1
    unfold full.Means at keyMeans attrsMeans
    have render :
        (if flag then
          publish u ⟨⟨lead.start, stop⟩, lead.q.context, .JsxSelfClosingElement «name» types attrs⟩
        else publish u ⟨⟨lead.start, stop⟩, lead.q.context, .JsxOpeningElement «name» types attrs⟩) =
        publish u ⟨⟨lead.start, stop⟩, lead.q.context,
          if flag then .JsxSelfClosingElement «name» types attrs else .JsxOpeningElement «name» types attrs⟩ := by
      cases flag <;> rfl
    dsimp only at e hit
    change (if flag then
      publish u ⟨⟨lead.start, stop⟩, lead.q.context, .JsxSelfClosingElement «name» types attrs⟩
    else publish u ⟨⟨lead.start, stop⟩, lead.q.context, .JsxOpeningElement «name» types attrs⟩) ⦃_⦄
    rw [render]
    apply publish_node (v := Full.jsxOpenNode ctx lead.start.val stop.val key args value flag)
      h.wide ext (concat h.seen (last := last) trace)
    · rw [full.decodeNode, ite_eq_left bounds]
      cases flag <;> simp [h.context, keyMeans, argsMeans, attrsMeans, Full.jsxOpenNode,
        full.fullFlags_project, Full.Node.inContext, specSpan]
    · simp [hit, Initial.bindReply, Initial.prependReply, Initial.Derivation.append, h.start, e]

theorem Ready.attrs_spec (h : Ready src s t lead ctx left first pos)
    («name» : full.NodeId) (types : Option full.Items) (key : Full.Node) (args : Option Full.Delimited)
    (keyId : full.Means (specSource src) t «name» key)
    (resolved : full.resolveOptionalItems (specSource src) (full.decode (specSource src) t.nodes.val)
      types = some (args.map Full.Delimited.items)) :
    attrs lead «name» types pos ⦃ next => jsx.Goal src s lead.q.depth.val
      (deliver src lead ctx first (properties src lead ctx left key args pos.val)) next t ⦄ := by
  simp only [attrs, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t { lead.q with pos := pos } (.Node .JsxAttributes) ctx rfl h.mode h.context h.ext.2.1)
  intro r u post
  change nodePost src t (Run src lead.q.depth.val .jsx_attributes ctx pos.val) r u at post
  obtain ⟨more, reply⟩ := post
  have grow := h.ext.trans more
  simp only [resume, resume_jsx, after_attributes, deliver, properties]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      rw [h.saved]
      exact pending_node h.valid grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        rw [h.saved, decline]
        exact reject h.valid grow (by rw [reply.2]; rfl)
      all_goals rw [WP.spec_ok]; apply Delivers.done; refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨value, _, tr, hit, ⟨p, rfl, rfl, _, means⟩, trace⟩ := reply
    have next := h.advance u p.span.stop tr more (Initial.run_hit_le hit) trace
    let both := first.append (tr.append {})
    let marked := { both with marks := ⟨.jsx_opening_element, "head", lead.q.pos.val,
      p.span.stop.val⟩ :: both.marks }
    have ready : Ready src s u lead ctx left marked p.span.stop :=
      { next with seen := by simpa [marked, both, Trace, Initial.Derivation.append] using next.seen }
    rw [hit, Full.import_bind_hit]
    simp only [Initial.prependReply, Initial.markReply]
    rw [Full.import_bind_hit]
    exact ready.end_spec «name» p.id types key value args (keyId.grow more.2.2.1) means
      (full.resolveOptionalItems_grow resolved more.2.2.1)

end seedbed_typescript.parser.driver.jsx_open
