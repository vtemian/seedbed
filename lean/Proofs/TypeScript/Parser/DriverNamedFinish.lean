import Proofs.TypeScript.Parser.DriverSignatureTail
import Spec.TypeScript.Full.NamedSignatureRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.named_signature

open Spec.TypeScript
open signature (calls)

structure Ready (src : Slice U8) (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (key : Full.Node) (question : Option Full.Node) (first : Initial.Derivation) : Prop where
  mode : ctx.mode = specMode t.mode
  context : head.q.context = full.project ctx
  valid : s.log.Valid
  width : U32.max < Usize.max
  children : Children src head.q.depth.val
  saved : head.saved = s.log.live
  ext : full.Extends s t
  rel : full.NodeRel (specSource src) t head.key key head.key.span.stop.val
  marker : full.resolveOptional (full.decode (specSource src) t.nodes.val) head.question = some question
  lo : head.key.span.start.val ≤ head.q.pos.val
  tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens

variable {src : Slice U8} {s t u : full.Parser} {head : Head} {ctx : Initial.Context}
  {key : Full.Node} {question : Option Full.Node} {first : Initial.Derivation}

theorem Ready.move (h : Ready src s t head ctx key question first) (more : full.Extends t u)
    (same : u.log.tokens = t.log.tokens) : Ready src s u head ctx key question first :=
  ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.valid, h.width, h.children,
    h.saved, h.ext.trans more, h.rel.grow more, arrow.optional_grow h.marker more.2.2.1, h.lo,
    by rw [same, h.tokens]⟩

def Head.advance (h : Head) (pos : Usize) := { h with q := { h.q with pos } }

theorem Ready.advance (h : Ready src s t head ctx key question first) (more : full.Extends t u)
    {pos : Usize} (lo : head.q.pos.val ≤ pos.val) (tr : Initial.Derivation)
    (seen : u.log.tokens.map specToken = t.log.tokens.map specToken ++ tr.tokens) :
    Ready src s u (head.advance pos) ctx key question (first.append tr) :=
  ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.valid, h.width, h.children,
    h.saved, h.ext.trans more, h.rel.grow more, arrow.optional_grow h.marker more.2.2.1,
    h.lo.trans lo, by simp [seen, h.tokens, Initial.Derivation.append]⟩

theorem finish_spec (h : Ready src s t head ctx key question first)
    {ty init : Option full.NodeId} {annotation value : Option Full.Node}
    (typeEq : full.resolveOptional (full.decode (specSource src) t.nodes.val) ty = some annotation)
    (initEq : full.resolveOptional (full.decode (specSource src) t.nodes.val) init = some value) :
    finish src t head ty init ⦃ next out => Delivers src (head.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.signatureFinish (specSource src) ctx
        head.q.pos.val (calls src head.q.depth)
        (fun p => Full.NamedTail.build ctx key question (.property annotation value p))))) next out ⦄ := by
  rw [finish, Full.signatureFinish]
  apply WP.spec_bind (signature.stop_spec src t head.q ctx h.mode h.context h.ext.2.1)
  rintro ⟨r, u⟩ ⟨more, post⟩
  have grow := h.ext.trans more
  cases r with
  | Err e =>
    cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;> apply Delivers.done
    case Miss => exact False.elim (Full.memberStopReply_committed post.2)
    case TooLarge => exact ⟨grow, post⟩
    all_goals
      refine ⟨grow, ?_⟩
      simp only [calls] at post ⊢
      rw [post]
      rfl
  | Ok ending =>
    obtain ⟨_, _, tr, hit, ⟨rfl, rfl, advance, bound⟩, seen⟩ := post
    let node : full.Node := ⟨⟨head.key.span.start, ending⟩, head.q.context,
      .PropertySignature head.key.id head.question ty init⟩
    let n := Full.NamedTail.build ctx key question (.property annotation value ending.val)
    have span : n.span = specSpan node.span := by
      change (⟨key.span.start, ending.val⟩ : Span) = _
      rw [h.rel.2.1]
      rfl
    have decode : full.decodeNode (specSource src) (full.decode (specSource src) u.nodes.val)
        node = some n := by
      have keyEq := (h.rel.grow more).2.2
      unfold full.Means at keyEq
      rw [full.decodeNode, ite_eq_left (And.intro (h.lo.trans advance) bound), ← span]
      simp only [node, full.resolvePropertySignature, h.context, keyEq,
        arrow.optional_grow h.marker more.2.2.1, arrow.optional_grow typeEq more.2.2.1,
        arrow.optional_grow initEq more.2.2.1]
      rfl
    apply WP.spec_mono (publish_spec grow.2.1 h.width decode span)
    rintro ⟨k, out⟩ ⟨bigger, log, (⟨rfl, size⟩ | ⟨item, rfl, rel⟩)⟩
    · exact Delivers.done ⟨grow.trans bigger, Or.inl size⟩
    simp only [calls] at hit ⊢
    rw [hit]
    apply Delivers.done
    exact ⟨grow.trans bigger, _, _, _, rfl, ⟨item, rfl, rel⟩,
      by simp [log, seen, h.tokens, Initial.Derivation.append]⟩

end seedbed_typescript.parser.driver.named_signature
