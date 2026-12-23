import Proofs.TypeScript.Parser.DriverSignatureHead
import Spec.TypeScript.RunHitLe
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.signature

open Spec.TypeScript

theorem prepend_bind {α : Type} (first tr : Initial.Derivation) (v : α) (pos : Nat)
    (k : α → Nat → Initial.Reply Full.Node) :
    Initial.prependReply first (Initial.bindReply (.hit v pos tr) k) =
      Initial.prependReply (first.append tr) (k v pos) := by
  rw [Full.import_bind_hit]
  cases k v pos <;> simp [Initial.prependReply, Initial.Derivation.append]

theorem prepend_pure {α : Type} (first : Initial.Derivation) (v : α) (pos : Nat)
    (k : α → Nat → Initial.Reply Full.Node) :
    Initial.prependReply first (Initial.bindReply (.hit v pos {}) k) =
      Initial.prependReply first (k v pos) := by rw [Initial.bindReply_pure]

abbrev calls (src : Slice U8) (depth : Usize) :=
  Initial.run (Full.incremental Full.driverRules) (specSource src) depth.val

theorem finish_spec (src : Slice U8) (s t : full.Parser) (tail : Tail) (ctx : Initial.Context)
    (build : Full.SignatureBuilder) (types : Option Full.Delimited) (ps : Full.Delimited)
    (first : Initial.Derivation) (ty : Option full.NodeId) (v : Option Full.Node) (pos : Usize)
    (hm : ctx.mode = specMode t.mode) (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (valid : tail.Valid (specSource src) t ctx build types ps)
    (value : full.resolveOptional (full.decode (specSource src) t.nodes.val) ty = some v)
    (lo : tail.pos.val ≤ pos.val)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    finish src t tail ty pos ⦃ next u => Delivers src (tail.head.lead.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first
        (Full.signatureFinish (specSource src) ctx pos.val (calls src tail.head.lead.q.depth)
          (build types ps v)))) next u ⦄ := by
  let q := {tail.head.lead.q with pos}
  rw [finish, Full.signatureFinish]
  apply WP.spec_bind (stop_spec src t q ctx hm valid.context ext.2.1)
  rintro ⟨r, u⟩ ⟨more, post⟩
  have grow := ext.trans more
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
    have current := valid.grow more.2.2.1
    have decode := current.decode (arrow.optional_grow value more.2.2.1) low bound
    simp only [complete_eq]
    apply WP.spec_mono (publish_spec grow.2.1 h32 decode (current.span v ending.val))
    rintro ⟨next, out⟩ ⟨bigger, log, (⟨rfl, size⟩ | ⟨item, rfl, rel⟩)⟩
    · exact Delivers.done ⟨grow.trans bigger, Or.inl size⟩
    simp only [q, calls] at hit ⊢
    rw [hit]
    apply Delivers.done
    exact ⟨grow.trans bigger, _, _, _, rfl, ⟨item, rfl, rel⟩,
      by simp [log, seen, ht, Initial.Derivation.append]⟩

end seedbed_typescript.parser.driver.signature
