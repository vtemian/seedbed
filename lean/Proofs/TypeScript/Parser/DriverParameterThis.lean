import Proofs.TypeScript.Parser.DriverParameterBinding
import Spec.TypeScript.Full.ModifierGroupHit
import Spec.TypeScript.Full.ParameterRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.parameter

open Spec.TypeScript

private theorem this_progress {src : Source} {d pos stop : Nat} {ctx : Initial.Context}
    {v : Full.Node} {tr : Initial.Derivation}
    (hit : Initial.run (Full.incremental Full.driverRules) src d .this_parameter ctx pos =
      .hit v stop tr) : pos < stop ∧ stop ≤ src.length := by
  refine Full.incremental_progress (r := .this_parameter) rfl ?_ hit
  cases d with
  | zero => cases hit
  | succ d =>
    rw [Full.run_incremental_this_parameter d rfl, Full.thisParameterReply] at hit
    cases hs : Initial.scan src pos .normal ctx.mode with
    | error => rw [hs] at hit; cases hit
    | ok kw =>
      have bounds := (Initial.scan_valid hs).1.1.bounds
      exact Nat.le_trans bounds.1 bounds.2

private theorem publish_modified (src : Slice U8) (s t : full.Parser) (ctx : Initial.Context)
    (items : full.Items) (xs : Initial.Items Full.Node) (start : Usize) (p : full.Parsed)
    (kw : Token) (ty : Option Full.Node) (d : Nat) (tr : Initial.Derivation)
    (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (resolved : full.resolveItems (specSource src) (full.decode (specSource src) t.nodes.val)
      items = some xs)
    (means : full.Means (specSource src) t p.id (Full.Node.thisParameter ctx kw ty p.span.stop.val))
    (head : xs.values.head?.map (·.span.start) = some start.val)
    (bounds : start.val ≤ p.span.stop.val ∧ p.span.stop.val ≤ (specSource src).length)
    (tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ tr.tokens) :
    publish t ⟨⟨start, p.span.stop⟩, full.project ctx, .ModifiedParameter items p.id⟩
      ⦃ next u => Delivers src d (nodePost src s
        (.hit (Full.applyParameterModifiers xs (Full.Node.thisParameter ctx kw ty p.span.stop.val))
          p.span.stop.val tr)) next u ⦄ := by
  let node : full.Node := ⟨⟨start, p.span.stop⟩, full.project ctx, .ModifiedParameter items p.id⟩
  let value := Full.applyParameterModifiers xs (Full.Node.thisParameter ctx kw ty p.span.stop.val)
  have decode : full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val) node =
      some value := by
    unfold full.Means at means
    rw [full.decodeNode, ite_eq_left bounds]
    simp only [node, full.resolveModifiedParameter, resolved, means, value,
      Full.applyParameterModifiers, Full.Node.thisParameter, Full.Node.inContext, head]
    rfl
  have span : value.span = specSpan node.span := by
    simp only [value, Full.applyParameterModifiers, Full.Node.thisParameter, Full.Node.inContext, head]
    rfl
  apply WP.spec_mono (publish_spec (s := t) ext.2.1 h32 decode span)
  rintro ⟨next, out⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨v, rfl, built⟩)⟩
  · exact Delivers.done ⟨ext.trans more, Or.inl size⟩
  apply Delivers.done
  exact ⟨ext.trans more, value, p.span.stop.val, tr, rfl, ⟨v, rfl, built⟩, by rw [same]; exact tokens⟩

private theorem after_this_hit (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (front : Front) (ctx : Initial.Context) (mods : Option (Initial.Items Full.Node))
    (first tr : Initial.Derivation) (p : full.Parsed) (v : Full.Node)
    (hc : q.context = full.project ctx) (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens ++ tr.tokens)
    (hf : front.Valid (specSource src) s t mods q.pos.val)
    (hit : Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
      .this_parameter ctx q.pos.val = .hit v p.span.stop.val tr)
    (rel : full.NodeRel (specSource src) t p v p.span.stop.val) :
    after_this t q front (.Ok (.Node p)) ⦃ next u => Delivers src (q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.parameterAfterThis (specSource src)
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val)
        ctx q.pos.val mods (.hit v p.span.stop.val tr)))) next u ⦄ := by
  let marked := first.append { tr with
    marks := ⟨.parameter, "this", q.pos.val, p.span.stop.val⟩ :: tr.marks }
  have tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ marked.tokens := by
    simp [marked, ht, Initial.Derivation.append]
  have resolved := hf.2.1
  cases eq : front.mods with
  | none =>
    rw [eq, full.resolveOptionalItems] at resolved
    cases resolved
    simp only [after_this, eq, WP.spec_ok]
    apply Delivers.done
    exact ⟨ext, v, p.span.stop.val, marked, rfl, ⟨p, rfl, rel⟩, tokens⟩
  | some items =>
    rw [eq, full.resolveOptionalItems] at resolved
    obtain ⟨xs, hv, rfl⟩ := Option.map_eq_some_iff.mp resolved
    have direct : (full.project ctx).type_probe = ctx.flags.typeProbe := rfl
    cases probe : ctx.flags.typeProbe with
    | false =>
      have valid : full.ItemsRel (specSource src) t items xs items.span.stop.val := ⟨rfl, hv⟩
      simp [after_this, eq, hc, direct, probe, failed, Full.parameterAfterThis,
        Initial.prependReply, valid.span]
      exact Delivers.done ⟨ext, rfl⟩
    | true =>
      have progress := this_progress hit
      obtain ⟨kw, ty, rfl⟩ := Full.incremental_this_parameter_shape hit
      obtain ⟨head, lo⟩ := hf.2.2 xs rfl
      simp [after_this, eq, hc, direct, probe, Full.parameterAfterThis]
      exact publish_modified src s t ctx items xs front.first p kw ty (q.depth.val + 1)
        marked h32 ext hv rel.2.2 head ⟨lo.trans progress.1.le, progress.2⟩ tokens

theorem request_spec (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (front : Front) (ctx : Initial.Context) (mods : Option (Initial.Items Full.Node))
    (first : Initial.Derivation) (hm : ctx.mode = specMode t.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val) (ext : full.Extends s t)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (hf : Front.Valid (specSource src) s t front mods q.pos.val) :
    request q front ⦃ next => Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.prependReply first (Full.parameterStart (specSource src)
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val)
        ctx q.pos.val mods))) next t ⦄ := by
  rw [request, WP.spec_ok, Full.parameterStart]
  apply Delivers.call (Nat.lt_succ_self _)
    (ih t q (.Node .ThisParameter) ctx rfl hm hc ext.2.1)
  intro r u post
  change dispatch.StagePost (NodeValue (specSource src)) t r u
    (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
      .this_parameter ctx q.pos.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  have valid := hf.grow more.2.2.1
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [resume, resume_parameter, after_this, hf.1]
      exact pending_spec h grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [resume, resume_parameter, after_this, WP.spec_ok]
      case Miss =>
        have bound := Full.incremental_this_parameter_miss_bound reply.2
        have mode := hm.trans (congrArg specMode more.1.symm)
        rw [reply.2]
        apply WP.spec_bind (parameter_binding.start_spec src s u q front
          (ctx.enter .parameterBinding) mods first mode hc h h32 ih grow
          (by rw [reply.1]; exact ht) valid bound)
        intro next done
        rw [WP.spec_ok]
        exact done
      all_goals
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, ⟨p, rfl, rfl, span, means⟩, tokens⟩ := reply
    rw [resume, resume_parameter, hit]
    exact after_this_hit src s u q front ctx mods first tr p v hc h32 grow
      (by rw [tokens, ht]) valid hit ⟨rfl, span, means⟩

end seedbed_typescript.parser.driver.parameter
