import Proofs.TypeScript.Parser.DriverParenPublish
import Proofs.TypeScript.Parser.DriverTypeParameterName
import Proofs.TypeScript.Parser.DriverTypeParameterTyped
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_parameter

open Spec.TypeScript

private theorem emit_spec (src : Slice U8) (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (front : Full.TypeParamLead) (bound : Option (Sum Full.Node Full.Node)) (fallback : Option Full.Node)
    (constraintId defaultId expr : Option full.NodeId) (stop : Usize) (first : Initial.Derivation)
    (h32 : U32.max < Usize.max) (ext : full.Extends s t) (hc : head.q.context = full.project ctx)
    (valid : type_parameter_name.Valid (specSource src) t head.lead front head.lead.stop.val)
    (hcst : full.resolveOptional (full.decode (specSource src) t.nodes.val) constraintId =
      some (bound.bind Sum.getLeft?))
    (hd : full.resolveOptional (full.decode (specSource src) t.nodes.val) defaultId = some fallback)
    (he : full.resolveOptional (full.decode (specSource src) t.nodes.val) expr =
      some (bound.bind Sum.getRight?))
    (lo : head.lead.start.val ≤ stop.val) (hi : stop.val ≤ (specSource src).length)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    emit t head (constraintId, expr) defaultId stop ⦃ k u => Delivers src (head.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (.hit
        (Full.Node.typeParam ctx front.modifiers front.ident bound fallback stop.val) stop.val {})))
      k u ⦄ := by
  rw [emit, hc]
  apply WP.spec_mono (publish_fields_spec (ctx := ctx) (start := head.lead.start)
    (stop := stop) (bound := bound) ext.2.1 h32 valid.mods valid.ident hcst hd he valid.first lo hi)
  rintro ⟨next, out⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨node, rfl, rel⟩)⟩
  · exact Delivers.done ⟨ext.trans more, Or.inl size⟩
  apply Delivers.done
  refine ⟨ext.trans more, _, _, _, rfl, ⟨node, rfl, rel⟩, ?_⟩
  simp [same, ht, Initial.Derivation.append]

theorem complete_spec (src : Slice U8) (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (front : Full.TypeParamLead) (constraintId expr : Option full.NodeId)
    (bound : Option (Sum Full.Node Full.Node)) (stop : Usize) (next : token.Token)
    (first : Initial.Derivation) (hm : ctx.mode = specMode t.mode)
    (hc : head.q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src head.q.depth.val) (ext : full.Extends s t) (saved : head.saved = s.log.live)
    (valid : type_parameter_name.Valid (specSource src) t head.lead front head.lead.stop.val)
    (hcst : full.resolveOptional (full.decode (specSource src) t.nodes.val) constraintId =
      some (bound.bind Sum.getLeft?))
    (he : full.resolveOptional (full.decode (specSource src) t.nodes.val) expr =
      some (bound.bind Sum.getRight?))
    (lo : head.lead.start.val ≤ stop.val) (hi : stop.val ≤ (specSource src).length)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (hs : Initial.scan (specSource src) stop.val .normal ctx.mode = .ok (specToken next)) :
    tail t head (constraintId, expr) stop next ⦃ k u => Delivers src (head.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.finishTypeParameter ctx front bound
        stop.val (specToken next) (readType src head ctx)))) k u ⦄ := by
  simp only [tail, kind_eq, Std.bind_ok, decide_eq_true_eq,
    show (specToken next).kind = specTokenKind next.kind by rfl,
    show specTokenKind .Equal = .equal by rfl, Full.finishTypeParameter]
  by_cases eq : specTokenKind next.kind = .equal
  case neg =>
    simp only [ite_eq_right eq]
    exact emit_spec src s t head ctx front bound none constraintId none expr stop first
      h32 ext hc valid hcst rfl he lo hi ht
  simp only [ite_eq_left eq]
  apply typed_spec src s t head ctx (.Default constraintId expr) "default" stop.val next first
    (fun fallback last => .hit
      (Full.Node.typeParam ctx front.modifiers front.ident bound (some fallback) last) last {})
    hm hc h ih ext saved ht hs
  intro u p v trace more means start upper tokens
  have lower := lo.trans ((Initial.scan_valid hs).1.1.bounds.1.trans start)
  simp only [accept]
  exact emit_spec src s u head ctx front bound (some v) constraintId (some p.node.id) expr
    p.stop trace h32 (ext.trans more) hc (valid.grow more.2.2.1)
    (arrow.optional_grow hcst more.2.2.1) (Option.map_eq_some_iff.mpr ⟨v, means, rfl⟩)
    (arrow.optional_grow he more.2.2.1) lower upper tokens

end seedbed_typescript.parser.driver.type_parameter
