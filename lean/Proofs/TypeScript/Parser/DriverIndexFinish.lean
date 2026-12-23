import Proofs.TypeScript.Parser.DriverSignatureFinish
import Spec.TypeScript.Full.IndexSignatureRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.index_signature

open Spec.TypeScript
open signature (calls)

structure Tail.Valid (src : Source) (s : full.Parser) (ctx : Initial.Context) (tail : Tail)
    (ps : Full.Delimited) : Prop where
  context : tail.lead.q.context = full.project ctx
  outer : ps.span = specSpan tail.span
  items : full.ItemsRel src s tail.parameters ps.items tail.parameters.span.stop.val
  lo : tail.span.start.val ≤ tail.span.stop.val

variable {src : Source} {s t : full.Parser} {ctx : Initial.Context} {tail : Tail} {ps : Full.Delimited}

theorem Tail.Valid.grow (h : tail.Valid src s ctx ps) (hp : s.nodes.val <+: t.nodes.val) :
    tail.Valid src t ctx ps := ⟨h.context, h.outer, h.items.grow hp, h.lo⟩

def Tail.node (tail : Tail) (ty : Option full.NodeId) (ending : Usize) : full.Node :=
  ⟨⟨tail.span.start, ending⟩, tail.lead.q.context, .IndexSignature tail.parameters ty⟩

theorem Tail.Valid.decode {ty : Option full.NodeId} {v : Option Full.Node} {ending : Usize}
    (h : tail.Valid src t ctx ps)
    (value : full.resolveOptional (full.decode src t.nodes.val) ty = some v)
    (lo : tail.span.start.val ≤ ending.val) (hi : ending.val ≤ src.length) :
    full.decodeNode src (full.decode src t.nodes.val) (tail.node ty ending) =
      some (Full.Node.indexSignature ctx ps v ending.val) := by
  have bounds : (tail.node ty ending).span.start.val ≤ (tail.node ty ending).span.stop.val ∧
      (tail.node ty ending).span.stop.val ≤ src.length := ⟨lo, hi⟩
  rw [full.decodeNode, ite_eq_left bounds]
  simp only [Tail.node, full.resolveIndexSignature, h.items.2, value, h.context,
    Full.Node.indexSignature, h.outer]
  rfl

theorem finish_spec (src : Slice U8) (s t : full.Parser) (tail : Tail) (ctx : Initial.Context)
    (ps : Full.Delimited) (first : Initial.Derivation) (ty : Option full.NodeId)
    (v : Option Full.Node) (pos : Usize)
    (hm : ctx.mode = specMode t.mode) (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (valid : tail.Valid (specSource src) t ctx ps)
    (value : full.resolveOptional (full.decode (specSource src) t.nodes.val) ty = some v)
    (lo : tail.span.stop.val ≤ pos.val)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    finish src t tail ty pos ⦃ next u => Delivers src (tail.lead.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first
        (Full.signatureFinish (specSource src) ctx pos.val (calls src tail.lead.q.depth)
          (Full.Node.indexSignature ctx ps v)))) next u ⦄ := by
  let q := {tail.lead.q with pos}
  rw [finish, Full.signatureFinish]
  apply WP.spec_bind (signature.stop_spec src t q ctx hm valid.context ext.2.1)
  rintro ⟨r, u⟩ ⟨ext', post⟩
  have grow := ext.trans ext'
  cases r with
  | Err e =>
    cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;> apply Delivers.done
    case Miss => exact False.elim (Full.memberStopReply_committed post.2)
    case TooLarge => exact ⟨grow, post⟩
    all_goals
      refine ⟨grow, ?_⟩
      simp only [calls, q] at post ⊢
      rw [post]
      rfl
  | Ok ending =>
    obtain ⟨_, _, tr, hit, ⟨rfl, rfl, advance, bound⟩, seen⟩ := post
    have low := valid.lo.trans (lo.trans advance)
    have current := valid.grow ext'.2.2.1
    have decode := current.decode (arrow.optional_grow value ext'.2.2.1) low bound
    have span : (Full.Node.indexSignature ctx ps v ending.val).span =
        specSpan (tail.node ty ending).span := by
      rw [Full.Node.indexSignature, current.outer]
      rfl
    apply WP.spec_mono (publish_spec grow.2.1 h32 decode span)
    rintro ⟨next, out⟩ ⟨bigger, log, (⟨rfl, size⟩ | ⟨item, rfl, rel⟩)⟩
    · exact Delivers.done ⟨grow.trans bigger, Or.inl size⟩
    simp only [q, calls] at hit ⊢
    rw [hit]
    apply Delivers.done
    exact ⟨grow.trans bigger, _, _, _, rfl, ⟨item, rfl, rel⟩,
      by simp [log, seen, ht, Initial.Derivation.append]⟩

end seedbed_typescript.parser.driver.index_signature
