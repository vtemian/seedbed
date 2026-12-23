import Proofs.TypeScript.Parser.DriverIndexFinish
import Proofs.TypeScript.Parser.DriverIndexLook
import Proofs.TypeScript.Parser.DriverIndexParameters
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.index_signature

open Spec.TypeScript
open signature (calls)

structure Returning (src : Slice U8) (s t : full.Parser) (tail : Tail) (ctx : Initial.Context)
    (ps : Full.Delimited) (first : Initial.Derivation) : Prop where
  mode : ctx.mode = specMode t.mode
  log : s.log.Valid
  width : U32.max < Usize.max
  children : Children src tail.lead.q.depth.val
  saved : tail.lead.saved = s.log.live
  ext : full.Extends s t
  valid : tail.Valid (specSource src) t ctx ps
  tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens

variable {src : Slice U8} {s t : full.Parser} {tail : Tail} {ctx : Initial.Context}
    {ps : Full.Delimited} {first : Initial.Derivation}

theorem after_annotation_spec (h : Returning src s t tail ctx ps first)
    (u : full.Parser) (r : Reply)
    (answer : dispatch.StagePost (dispatch.CursorValue (specSource src) tail.span.stop.val) t r u
      (calls src tail.lead.q.depth .annotation ctx tail.span.stop.val)) :
    let call := calls src tail.lead.q.depth
    after_annotation src u tail r ⦃ next out => Delivers src (tail.lead.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first
        (Initial.bindReply (Initial.optReply tail.span.stop.val (call .annotation ctx tail.span.stop.val))
          fun ty p => Full.signatureFinish (specSource src) ctx p call (Full.Node.indexSignature ctx ps ty))))
      next out ⦄ := by
  dsimp only
  obtain ⟨more, post⟩ := answer
  have grow := h.ext.trans more
  have mode := h.mode.trans (congrArg specMode more.1.symm)
  have valid := h.valid.grow more.2.2.1
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_annotation, h.saved]
      exact pending_spec h.log grow (by rw [post.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        rw [post.2, Initial.optReply, signature.prepend_pure]
        exact finish_spec src s u tail ctx ps first none none tail.span.stop
          mode h.width grow valid rfl (Nat.le_refl _) (by rw [post.1, h.tokens])
      all_goals
        simp only [after_annotation, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, rel, tokens⟩ := post
    obtain ⟨item, unpacked, read⟩ := cursor.unpack_spec rel (Initial.run_hit_le hit)
    have resolved : full.resolveOptional (full.decode (specSource src) u.nodes.val)
        (some item.node.id) = some (some v) :=
      Option.map_eq_some_iff.mpr ⟨v, read.node_rel.2.2, rfl⟩
    rw [hit, read.end_eq, Initial.optReply, signature.prepend_bind]
    simp only [after_annotation, unpacked, Std.bind_ok]
    exact finish_spec src s u tail ctx ps (first.append tr) (some item.node.id)
      (some v) item.stop mode h.width grow valid resolved (read.lo.trans read.gap)
      (by simp [tokens, h.tokens, Initial.Derivation.append])

theorem annotation_spec (h : Returning src s t tail ctx ps first) :
    Delivers src (tail.lead.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.indexAnnotation (specSource src)
        ctx tail.span.stop.val (calls src tail.lead.q.depth) ps)))
      (.Call (.Node .Annotation) {tail.lead.q with pos := tail.span.stop}
        (.Signatures (.IndexAnnotation tail))) t := by
  let q := {tail.lead.q with pos := tail.span.stop}
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children.cursorNode (q := q) .Annotation rfl h.mode h.valid.context h.ext.2.1)
  intro r u post
  simp only [driver.resume, resume_signature]
  exact after_annotation_spec h u r post

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next => Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .index_signature ctx q.pos.val)) next s ⦄ := by
  rw [Full.run_incremental_index_signature _ rfl, start, Full.indexSignatureReply,
    ahead_eq src s.mode ctx q hm hc, Std.bind_ok]
  cases Full.indexLook (specSource src) ctx q.pos.val with
  | false =>
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, trace.Trace.checkpoint, WP.spec_ok]
    apply Delivers.tagged
    apply Delivers.call (Nat.lt_succ_self _)
      (ih s q (.Delimited .IndexParameters) ctx rfl hm hc h)
    intro r t answer
    change dispatch.StagePost (dispatch.DelimitedValue (specSource src)) s r t
      (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
        .index_parameters ctx q.pos.val) at answer
    obtain ⟨ext, post⟩ := answer
    cases r with
    | Err err =>
      cases err with
      | Pending target =>
        simp only [driver.resume, resume_signature, after_parameters]
        exact pending_spec h ext (by rw [post.2]; rfl)
      | Parse e =>
        cases e <;> simp only [driver.resume, resume_signature, after_parameters, failed,
          Std.bind_ok, WP.spec_ok] <;> apply Delivers.done <;> refine ⟨ext, ?_⟩
        case Miss => rw [post.2]; rfl
        case TooLarge => exact post
        all_goals rw [post]; rfl
    | Ok value =>
      obtain ⟨args, _, tr, hit, ⟨span, items, rfl, rel⟩, seen⟩ := post
      have ready : Returning src s t ⟨⟨q, s.log.live⟩, span, items⟩ ctx args tr :=
        ⟨hm.trans (congrArg specMode ext.1.symm), h, h32, ih, rfl, ext,
          ⟨hc, rel.outer, rel.inner, rel.bounds.1⟩, seen⟩
      rw [hit, rel.cursor, Initial.cutReply, Full.import_bind_hit]
      simp only [driver.resume, resume_signature, after_parameters, WP.spec_ok]
      exact annotation_spec ready

end seedbed_typescript.parser.driver.index_signature
