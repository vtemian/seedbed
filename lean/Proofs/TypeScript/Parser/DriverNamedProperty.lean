import Proofs.TypeScript.Parser.DriverNamedFinish
import Proofs.TypeScript.Parser.DriverPending
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.named_signature

open Spec.TypeScript
open signature (calls prepend_pure prepend_bind)

variable {src : Slice U8} {s t : full.Parser} {head : Head} {ctx : Initial.Context}
  {key : Full.Node} {question : Option Full.Node} {first : Initial.Derivation}

theorem initializer_spec (h : Ready src s t head ctx key question first)
    {ty : Option full.NodeId} {annotation : Option Full.Node}
    (typeEq : full.resolveOptional (full.decode (specSource src) t.nodes.val) ty = some annotation) :
    initializer head ty ⦃ next => Delivers src (head.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.propertySignatureInit (specSource src)
        ctx head.q.pos.val (calls src head.q.depth) key question annotation))) next t ⦄ := by
  rw [initializer, WP.spec_ok, Full.propertySignatureInit]
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t head.q (.Node .Initializer) ctx rfl h.mode h.context h.ext.2.1)
  intro r u child
  change dispatch.StagePost (dispatch.CursorValue (specSource src) head.q.pos.val) t r u
    (calls src head.q.depth .initializer ctx head.q.pos.val) at child
  obtain ⟨more, post⟩ := child
  have grow := h.ext.trans more
  have annotationEq := arrow.optional_grow typeEq more.2.2.1
  simp only [driver.resume, resume_signature, resume, after_init]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [h.saved]
      exact pending_spec h.valid grow (by rw [post.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        rw [post.2, Initial.optReply, prepend_pure]
        exact finish_spec (init := none) (value := none) (h.move more post.1) annotationEq rfl
      all_goals rw [WP.spec_ok]; apply Delivers.done; refine ⟨grow, ?_⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, rel, tokens⟩ := post
    obtain ⟨item, unpacked, read⟩ := cursor.unpack_spec rel (Initial.run_hit_le hit)
    have resolved : full.resolveOptional (full.decode (specSource src) u.nodes.val)
        (some item.node.id) = some (some v) :=
      Option.map_eq_some_iff.mpr ⟨v, read.node_rel.2.2, rfl⟩
    rw [hit, read.end_eq, Initial.optReply, prepend_bind]
    simp only [unpacked, Std.bind_ok]
    exact finish_spec (h.advance more (pos := item.stop) (read.lo.trans read.gap) tr tokens)
      annotationEq resolved

theorem property_spec (h : Ready src s t head ctx key question first) :
    Delivers src (head.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.propertySignatureReply (specSource src)
        ctx head.q.pos.val (calls src head.q.depth) key question)))
      (.Call (.Node .Annotation) head.q (.Signatures (.Named (.Annotation head)))) t := by
  rw [Full.propertySignatureReply]
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t head.q (.Node .Annotation) ctx rfl h.mode h.context h.ext.2.1)
  intro r u child
  change dispatch.StagePost (dispatch.CursorValue (specSource src) head.q.pos.val) t r u
    (calls src head.q.depth .annotation ctx head.q.pos.val) at child
  obtain ⟨more, post⟩ := child
  have grow := h.ext.trans more
  simp only [driver.resume, resume_signature, resume, after_annotation]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [h.saved]
      exact pending_spec h.valid grow (by rw [post.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        rw [post.2, Initial.optReply, prepend_pure]
        apply WP.spec_bind (initializer_spec (ty := none) (annotation := none) (h.move more post.1) rfl)
        intro k go
        rw [WP.spec_ok]
        exact go
      all_goals rw [WP.spec_ok]; apply Delivers.done; refine ⟨grow, ?_⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, rel, tokens⟩ := post
    obtain ⟨item, unpacked, read⟩ := cursor.unpack_spec rel (Initial.run_hit_le hit)
    have resolved : full.resolveOptional (full.decode (specSource src) u.nodes.val)
        (some item.node.id) = some (some v) :=
      Option.map_eq_some_iff.mpr ⟨v, read.node_rel.2.2, rfl⟩
    rw [hit, read.end_eq, Initial.optReply, prepend_bind]
    simp only [unpacked, Std.bind_ok]
    apply WP.spec_bind (initializer_spec
      (h.advance more (pos := item.stop) (read.lo.trans read.gap) tr tokens) resolved)
    intro k go
    rw [WP.spec_ok]
    exact go

end seedbed_typescript.parser.driver.named_signature
