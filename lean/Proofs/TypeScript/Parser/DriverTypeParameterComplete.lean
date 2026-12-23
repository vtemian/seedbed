import Proofs.TypeScript.Parser.DriverPending
import Proofs.TypeScript.Parser.DriverTypeParameterName
import Proofs.TypeScript.Parser.DriverTypeParameterPublish
import Spec.TypeScript.Full.TypeBoundRun
import Spec.TypeScript.Full.TypeParameterRun
import Spec.TypeScript.Full.TypeParameterTail
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_parameter

open Spec.TypeScript

theorem typed_spec {src : Slice U8} {s t : full.Parser} {depth : Usize} {d : Nat}
    (h : s.log.Valid) (ext : full.Extends s t) :
    typed t s.log.live depth ⦃ next u => Delivers src d
      (nodePost src s (.fail (Full.typePending depth.val))) next u ⦄ := by
  unfold typed
  split
  next =>
    rw [Full.typePending, ite_eq_left (show depth.val = 0 by scalar_tac)]
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨ext, rfl⟩
  next =>
    apply pending_spec h ext
    rw [Full.typePending, ite_eq_right (show depth.val ≠ 0 by scalar_tac)]
    rfl

theorem complete_spec (src : Slice U8) (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (front : Full.TypeParamLead) (expr : Option full.NodeId) (expression : Option Full.Node)
    (stop : Usize) (next : token.TokenKind) (first : Initial.Derivation)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (saved : head.saved = s.log.live) (hc : head.q.context = full.project ctx)
    (valid : type_parameter_name.Valid (specSource src) t head.lead front head.lead.stop.val)
    (he : full.resolveOptional (full.decode (specSource src) t.nodes.val) expr = some expression)
    (lo : head.lead.start.val ≤ stop.val) (hi : stop.val ≤ (specSource src).length)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    complete t head expr stop next ⦃ k u => Delivers src (head.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first
        (Full.finishTypeParameter ctx front expression stop.val head.q.depth.val
          (specTokenKind next)))) k u ⦄ := by
  simp only [complete, kind_eq, Std.bind_ok, decide_eq_true_eq,
    show specTokenKind .Equal = .equal by rfl, Full.finishTypeParameter]
  by_cases eq : specTokenKind next = .equal
  · simp only [ite_eq_left eq, saved, Initial.prependReply]
    exact typed_spec h ext
  simp only [ite_eq_right eq, hc, Initial.prependReply]
  apply WP.spec_mono (publish_type_parameter_spec (ctx := ctx) (start := head.lead.start)
    (stop := stop) ext.2.1 h32 valid.mods valid.ident he valid.first lo hi)
  rintro ⟨next, out⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨node, rfl, rel⟩)⟩
  · exact Delivers.done ⟨ext.trans more, Or.inl size⟩
  apply Delivers.done
  refine ⟨ext.trans more, _, _, _, rfl, ⟨node, rfl, rel⟩, ?_⟩
  simp [same, ht, Initial.Derivation.append]

end seedbed_typescript.parser.driver.type_parameter
