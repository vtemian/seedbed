import Proofs.TypeScript.Parser.DriverTupleConvert
import Proofs.TypeScript.Parser.DriverCursorRead
import Spec.TypeScript.Full.TypeProgress
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.tuple

open Spec.TypeScript

theorem optional_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    (do let next ← optional q; ok (next, s)) ⦃ next t => Delivers src (q.depth.val + 1)
      (cursorPost src q.pos.val s (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .optional_type ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_optional_type _ rfl]
  simp only [optional, Std.bind_ok, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _) (ih s q (.Node .«Type») ctx rfl hm hc h)
  intro r t answer
  change dispatch.StagePost (dispatch.CursorValue src.spec q.pos.val) s r t
    (Full.Read.run (Full.incremental Full.driverRules) src.spec
      q.depth.val .type ctx q.pos.val) at answer
  obtain ⟨ext, post⟩ := answer
  rw [resume, resume_type]
  cases r with
  | Err err =>
    simp only [after_optional, WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases err with
    | Pending target => exact ⟨post.1, by rw [post.2]; rfl⟩
    | Parse e =>
      cases e
      case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok value =>
    obtain ⟨n, _, tr, hit, rel, seen⟩ := post
    have progress := Full.type_progress (extra := Full.driverRules) rfl rfl rfl hit
    obtain ⟨child, unpack, valid⟩ := cursor.unpack_spec rel progress.1.le
    rw [hit, valid.end_eq, Full.optionalReply]
    simp only [after_optional, unpack, Std.bind_ok]
    apply WP.spec_bind (optional_node_spec valid.node_rel.2.2)
    intro candidate spec
    cases candidate with
    | none =>
      change n.tupleOptional = none at spec
      rw [spec]
      apply WP.spec_bind valid.done_spec
      rintro next ⟨x, rfl, result⟩
      rw [WP.spec_ok]
      rw [← valid.end_eq]
      exact Delivers.done ⟨ext, _, _, _, rfl, result, seen⟩
    | some node =>
      obtain ⟨v, eq, decode, cursorEq⟩ := spec
      rw [eq]
      apply WP.spec_bind (reader.scan_doc_spec src child.stop .Normal t.mode)
      intro item hs
      simp only [specGoal, ext.1, ← hm] at hs
      rw [← hs]
      cases item with
      | Err =>
        simp only [failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨ext, rfl⟩
      | Ok x =>
        have stop : node.span.stop.val = child.node.span.stop.val :=
          cursorEq.trans (congrArg Span.stop valid.node_rel.2.1)
        apply WP.spec_mono (cursor.publish_spec (s := t) (stop := child.stop) (pos := q.pos.val)
          ext.2.1 h32 decode (full.decodeNode_span decode)
          (valid.lo.trans stop.ge) (stop.le.trans valid.gap) valid.bound)
        rintro ⟨next, out⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨result, rfl, built⟩)⟩
        · exact Delivers.done ⟨ext.trans grow, Or.inl size⟩
        apply Delivers.done
        refine ⟨ext.trans grow, _, _, _, rfl, built, ?_⟩
        have quiet := Initial.Derivation.observed_suffix tr .optional_type "question"
          child.stop.val child.stop.val (by decide) (by decide)
        simpa [same, quiet] using seen

end seedbed_typescript.parser.driver.tuple
