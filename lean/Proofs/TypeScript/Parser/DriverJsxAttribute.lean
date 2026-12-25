import Proofs.TypeScript.Parser.DriverJsxCommon
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsx_attribute

open Spec.TypeScript

open seedbed_typescript.parser.driver.jsx

private theorem finish_spec {src : reader.Input} [src.Fresh] {s t : full.Parser} {depth : Nat}
    {head : Head} {ctx : Initial.Context} {first : Initial.Derivation} {«name» : Full.Node}
    {value : Option full.NodeId} {node : Option Full.Node} {stop : Usize}
    {answer : Initial.Reply Full.Node} (hc : head.context = full.project ctx)
    (wide : U32.max < Usize.max) (ext : full.Extends s t) (tokens : Trace s t first)
    (key : full.NodeRel src.spec t head.name «name» head.name.span.stop.val)
    (init : full.resolveOptional (full.decode src.spec t.nodes.val) value = some node)
    (span : (node.getD «name»).span.stop = stop.val) (order : head.name.span.stop.val ≤ stop.val)
    (hi : stop.val ≤ src.spec.bytes.length)
    (eq : answer = .hit (Full.jsxAttributeNode ctx «name» node) stop.val first) :
    finish t head value stop ⦃ next u => jsx.Goal src s depth answer next u ⦄ := by
  have limits := key.2.2.bounds
  rw [key.2.1] at limits
  have bound : head.name.span.start.val ≤ stop.val ∧ stop.val ≤ src.spec.bytes.length :=
    ⟨Nat.le_trans limits.1 order, hi⟩
  have means := key.2.2
  unfold full.Means at means
  unfold finish
  apply publish_node wide ext tokens _ eq
  rw [full.decodeNode, ite_eq_left bound]
  simp [means, init, Full.jsxAttributeNode, Full.Node.inContext, hc, full.fullFlags_project,
    span, key.2.1, specSpan]

private theorem value_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) («name» : full.Parsed) (v : Full.Node)
    (first eqTr : Initial.Derivation) (atPos : Usize)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (wide : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (tokens : Trace s t (first.append eqTr))
    (key : full.NodeRel src.spec t «name» v «name».span.stop.val)
    (le : «name».span.stop.val ≤ atPos.val) :
    let inner := ctx.enter (.jsx .attribute)
    let call := Run src q.depth.val
    let head : Head := ⟨s.log.live, «name», q.context, atPos⟩
    jsx.Goal src s q.depth.val (Initial.prependReply first
      (match Full.jsxValueOperand src.spec ctx call atPos.val with
       | .fail why => .fail why
       | .hit value stop tr => .hit (Full.jsxAttributeNode ctx v (some value)) stop
            { (eqTr.append tr) with marks := ⟨.jsx_attribute, "value", «name».span.stop.val, stop⟩ ::
              (eqTr.append tr).marks }))
      (.Call (.Node .JsxAttributeValue)
        { q with pos := atPos, context := full.project inner } (.Jsx (.AttributeValue head))) t := by
  intro inner call head
  let child := { q with pos := atPos, context := full.project inner }
  apply Delivers.call (Nat.lt_succ_self _)
    (ih t child (.Node .JsxAttributeValue) inner rfl hm (Linked.attribute t ctx) ext.2.1)
  intro r u post
  change nodePost src t (call .jsx_attribute_value inner atPos.val) r u at post
  obtain ⟨grow, reply⟩ := post
  have out := ext.trans grow
  simp only [resume, resume_jsx, after_value, head, Full.jsxValueOperand, Full.recoverExpression]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      apply pending_node h out
      rw [reply.2]; rfl
    | Parse e =>
      cases e
      case Miss =>
        apply missing (ctx := inner) (hm.trans (congrArg specMode grow.1.symm)) out
        rw [reply.2, Initial.choiceReply]
        unfold Full.missingExpressionReply
        cases Initial.Doc.Reader.scan ⟨inner.mode, src.spec.entry⟩ src.spec.bytes atPos.val .normal <;> rfl
      all_goals rw [WP.spec_ok]; apply Delivers.done; refine ⟨out, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨value, _, tr, hit, ⟨p, rfl, rfl, span, valid⟩, seen⟩ := reply
    have order := le.trans (Full.Read.run_hit_le hit)
    have bound := valid.bounds
    rw [span] at bound
    rw [hit]
    refine finish_spec (ctx := ctx) (node := some value) (first := first.append
      { (eqTr.append tr) with marks := ⟨.jsx_attribute, "value", «name».span.stop.val, p.span.stop.val⟩ ::
        (eqTr.append tr).marks }) hc wide out ?_ (key.grow grow) ?_ ?_ order bound.2 rfl
    · simpa [Trace, Initial.Derivation.append] using concat tokens (last := tr) seen
    · rw [full.resolveOptional, show full.resolve _ _ = _ from valid]; rfl
    · change value.span.stop = _; rw [span]; rfl

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (wide : U32.max < Usize.max) (ih : Children src q.depth.val) :
    let call := Run src q.depth.val
    jsx.Goal src s q.depth.val (Initial.bindReply
      (Initial.markReply .jsx_attribute "name" q.pos.val (call .jsx_attribute_name ctx q.pos.val))
      (Full.jsxAfterName src.spec ctx call))
      (.Call (.Node .JsxAttributeName) q (.Jsx (.AttributeName s.log.live q))) s := by
  intro call
  apply Delivers.call (Nat.lt_succ_self _) (ih s q (.Node .JsxAttributeName) ctx rfl hm hc h)
  intro r t answer
  change nodePost src s (call .jsx_attribute_name ctx q.pos.val) r t at answer
  have post := dispatch.StagePost.tagged answer .jsx_attribute "name" q.pos.val
  obtain ⟨ext, result⟩ := post
  cases r with
  | Err err =>
    simp only [resume, resume_jsx, after_name, WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases err with
    | Pending => exact ⟨result.1, by rw [result.2]; rfl⟩
    | Parse e =>
      cases e
      case Miss => exact ⟨result.1, by rw [result.2]; rfl⟩
      case TooLarge => exact result
      all_goals rw [result]; rfl
  | Ok x =>
    obtain ⟨«name», _, first, hit, ⟨id, rfl, rfl, span, means⟩, seen⟩ := result
    have mode := hm.trans (congrArg specMode ext.1.symm)
    have key : full.NodeRel src.spec t id «name» id.span.stop.val := ⟨rfl, span, means⟩
    rw [hit, Full.import_bind_hit]
    simp only [resume, resume_jsx, after_name]
    apply WP.spec_bind (import_token.take_spec src t id.span.stop .Equal .Token ctx mode ext.2.1 trivial)
    rintro ⟨r, u⟩ ⟨grow, result⟩
    have out := ext.trans grow
    cases r with
    | Err e =>
      cases e
      case Miss =>
        have bound := means.bounds
        rw [span] at bound
        refine finish_spec (ctx := ctx) (node := none) (first := first) hc wide out
          (by rw [Trace, result.1]; exact seen) (key.grow grow) rfl ?_ (Nat.le_refl _) bound.2 ?_
        · change «name».span.stop = _; rw [span]; rfl
        · rw [Full.jsxAfterName_none «name» result.2]
          simp [Initial.prependReply, Initial.Derivation.append]
      all_goals
        change (do let k ← failed _; ok (k, u)) ⦃_⦄
        simp only [failed, Std.bind_ok, WP.spec_ok]
        apply Delivers.done
        refine ⟨out, ?_⟩
      case TooLarge => exact result
      all_goals
        simp only [import_token.Mode.read, show specTokenKind .Equal = .equal by rfl] at result
        rw [Full.jsxAfterName, Full.jsxAttributeInit, result]; rfl
    | Ok sp =>
      obtain ⟨tok, _, eqTr, eq, ⟨_, rfl, _, le, _⟩, tokens⟩ := result
      rw [Full.jsxAfterName_some «name» tok sp.stop.val eqTr eq]
      erw [WP.spec_ok]
      rw [hc]
      exact value_spec src s u { q with context := full.project ctx } ctx id «name» first eqTr sp.stop
        (mode.trans (congrArg specMode grow.1.symm)) rfl h wide ih out
        (concat (first := first) seen tokens) (key.grow grow) le

end seedbed_typescript.parser.driver.jsx_attribute
