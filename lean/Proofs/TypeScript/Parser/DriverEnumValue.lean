import Proofs.TypeScript.Parser.DriverCursorRead
import Spec.TypeScript.Full.EnumMemberRun
import Spec.TypeScript.RunHitLe
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.enumeration

open Spec.TypeScript

variable {src : Slice U8} {s t : full.Parser} {key : Key} {ctx : Initial.Context}
    {v : Full.Node} {d : Nat}

theorem emit_spec (first : Initial.Derivation) (value : Option full.NodeId)
    (init : Option Full.Node) (stop : Usize)
    (hc : key.context = full.project ctx) (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (named : full.NodeRel (specSource src) t key.parsed v key.parsed.span.stop.val)
    (resolved : full.resolveOptional (full.decode (specSource src) t.nodes.val) value = some init)
    (lo : key.parsed.span.stop.val ≤ stop.val) (hi : stop.val ≤ (specSource src).length)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    emit t key value stop ⦃ next out => Delivers src d (nodePost src s
      (.hit (Full.enumMemberNode ctx v init stop.val) stop.val first)) next out ⦄ := by
  have limits := named.2.2.bounds
  rw [named.2.1] at limits
  have low := limits.1.trans lo
  let n : full.Node := ⟨⟨key.parsed.span.start, stop⟩, key.context, .EnumMember key.parsed.id value⟩
  have hd : full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val) n =
      some (Full.enumMemberNode ctx v init stop.val) := by
    have «name» := named.2.2
    unfold full.Means at «name»
    rw [full.decodeNode, ite_eq_left ⟨low, hi⟩]
    simp [n, hc, «name», resolved, Full.enumMemberNode, named.2.1] <;> rfl
  have span : (Full.enumMemberNode ctx v init stop.val).span = specSpan n.span := by
    rw [Full.enumMemberNode, named.2.1]
    rfl
  rw [emit]
  apply WP.spec_mono (publish_spec ext.2.1 h32 hd span)
  rintro ⟨next, out⟩ ⟨more, log, (⟨rfl, size⟩ | ⟨p, rfl, rel⟩)⟩
  · exact Delivers.done ⟨ext.trans more, Or.inl size⟩
  exact Delivers.done ⟨ext.trans more, _, _, first, rfl, ⟨p, rfl, rel⟩, by rw [log, ht]⟩

theorem after_value_spec (first : Initial.Derivation) (u : full.Parser) (r : Reply)
    (hc : key.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (saved : key.saved = s.log.live) (ext : full.Extends s t)
    (named : full.NodeRel (specSource src) t key.parsed v key.parsed.span.stop.val)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (answer : dispatch.StagePost (dispatch.CursorValue (specSource src) key.parsed.span.stop.val)
      t r u (Initial.run (Full.incremental Full.driverRules) (specSource src) d
        .initializer (ctx.enter .allowIn) key.parsed.span.stop.val)) :
    after_value u key r ⦃ next out => Delivers src (d + 1)
      (nodePost src s (Initial.prependReply first (Full.enumMemberValue ctx key.parsed.span.stop.val
        (Initial.run (Full.incremental Full.driverRules) (specSource src) d) v))) next out ⦄ := by
  obtain ⟨more, post⟩ := answer
  have grow := ext.trans more
  have kept := named.grow more
  rw [Full.enumMemberValue]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_value, saved]
      exact pending_spec h grow (by rw [post.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        have limits := named.2.2.bounds
        rw [named.2.1] at limits
        rw [post.2, Initial.optReply, Initial.bindReply_pure]
        exact emit_spec (first.append {}) none none key.parsed.span.stop hc h32 grow kept rfl
          (Nat.le_refl _) limits.2 (by simp [post.1, ht, Initial.Derivation.append])
      all_goals
        simp only [after_value, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨init, _, tr, hit, rel, tokens⟩ := post
    obtain ⟨item, unpacked, valid⟩ := cursor.unpack_spec rel (Initial.run_hit_le hit)
    have resolved : full.resolveOptional (full.decode (specSource src) u.nodes.val)
        (some item.node.id) = some (some init) :=
      Option.map_eq_some_iff.mpr ⟨init, valid.node_rel.2.2, rfl⟩
    rw [hit, valid.end_eq, Initial.optReply, Full.import_bind_hit]
    simp only [after_value, unpacked, Std.bind_ok]
    exact emit_spec (first.append (tr.append {})) (some item.node.id) (some init) item.stop hc h32
      grow kept resolved (valid.lo.trans valid.gap) valid.bound
      (by simp [tokens, ht, Initial.Derivation.append])

end seedbed_typescript.parser.driver.enumeration
