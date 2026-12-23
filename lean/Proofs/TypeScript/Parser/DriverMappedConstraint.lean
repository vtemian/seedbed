import Proofs.TypeScript.Parser.DriverCursorRead
import Proofs.TypeScript.Parser.DriverTypeParameterPublish
import Proofs.TypeScript.Parser.DriverRemap
import Spec.TypeScript.Full.IncrementalGrowth
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.mapped_parameter

open Spec.TypeScript

theorem constraint_spec (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (p : full.Parsed) («name» : Full.Node) (kw : token.Token)
    (first : Initial.Derivation) (hm : ctx.mode = specMode t.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val) (ext : full.Extends s t)
    (rel : full.NodeRel (specSource src) t p «name» p.span.stop.val)
    (scan : Initial.scan (specSource src) p.span.stop.val .normal ctx.mode = .ok (specToken kw))
    (ht : t.log.tokens.map specToken =
      s.log.tokens.map specToken ++ first.tokens ++ [specToken kw]) :
    let child := {q with pos := kw.span.stop}
    Delivers src (q.depth.val + 1) (nodePost src s
      (Full.mappedParameterFinish ctx q.pos.val «name» p.span.stop.val first (specToken kw)
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
          .type ctx kw.span.stop.val)))
      (.Call (.Node .«Type») child (.Types (.MappedConstraint ⟨s.log.live, child, p⟩))) t := by
  intro child
  apply Delivers.call (Nat.lt_succ_self _)
    (ih t child (.Node .«Type») ctx rfl hm hc ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue (specSource src) kw.span.stop.val) t r u
    (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
      .type ctx kw.span.stop.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  rw [resume, resume_type]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [finish]
      exact pending_spec h grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [finish, failed, Std.bind_ok, WP.spec_ok]
      all_goals
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case Miss => rw [reply.2]; rfl
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok value =>
    obtain ⟨v, _, tr, hit, relation, tokens⟩ := reply
    have bounds := (Initial.scan_valid scan).1.1.bounds
    have progress := Full.incremental_progress (r := .type) rfl bounds.2 hit
    obtain ⟨ty, unpack, valid⟩ := cursor.unpack_spec relation progress.1.le
    have left := rel.2.2.bounds
    rw [rel.2.1] at left
    have lo := left.1.trans (bounds.1.trans (valid.lo.trans valid.gap))
    have constraint : full.resolveOptional (full.decode (specSource src) u.nodes.val)
        (some ty.node.id) = some (some v) :=
      Option.map_eq_some_iff.mpr ⟨v, valid.node_rel.2.2, rfl⟩
    rw [hit, valid.end_eq]
    simp only [finish, unpack, Std.bind_ok, child, hc]
    apply WP.spec_mono (type_parameter.publish_fields_spec
      (ctx := ctx) (modifiers := none) (mods := none) (fallback := none)
      (defaultId := none) (expr := none) (bound := some (.inl v)) (start := p.span.start)
      (stop := ty.stop)
      more.2.1 h32 rfl (rel.grow more).2.2 constraint rfl rfl
      (congrArg Span.start rel.2.1) lo valid.bound)
    rintro ⟨next, out⟩ ⟨bigger, same, (⟨rfl, size⟩ | ⟨node, rfl, built⟩)⟩
    · exact Delivers.done ⟨grow.trans bigger, Or.inl size⟩
    apply Delivers.done
    refine ⟨grow.trans bigger, _, _, _, rfl, ⟨node, rfl, built⟩, ?_⟩
    simp [same, tokens, ht]

end seedbed_typescript.parser.driver.mapped_parameter
