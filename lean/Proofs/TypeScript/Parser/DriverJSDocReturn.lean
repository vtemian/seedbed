import Proofs.TypeScript.Parser.DriverCursorRead
import Proofs.TypeScript.Parser.DriverPending
import Proofs.TypeScript.Parser.TokenEq
import Spec.TypeScript.Full.IncrementalGrowth
import Spec.TypeScript.Full.JSDocFunctionRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsdoc

open Spec.TypeScript

structure Returning (src : reader.Input) (s t : full.Parser) (lead : Lead) (ctx : Initial.Context)
    (kw : token.Token) (items : full.Items) (ps : Full.Delimited)
    (body : Initial.Derivation) (pos : Usize) : Prop where
  mode : ctx.mode = specMode t.mode
  context : lead.q.context = full.project ctx
  keyword : lead.keyword = kw.span
  valid : s.log.Valid
  width : U32.max < Usize.max
  children : Children src lead.q.depth.val
  saved : lead.saved = s.log.live
  ext : full.Extends s t
  inner : full.ItemsRel src.spec t items ps.items items.span.stop.val
  lo : kw.span.start.val ≤ pos.val
  hi : pos.val ≤ src.spec.bytes.length
  tokens : trace.view t.log.entries =
    trace.view s.log.entries ++ (Full.HintReport.atom (specToken kw) ++ body.observed)

variable {src : reader.Input} {s t : full.Parser} {lead : Lead} {ctx : Initial.Context}
  {kw : token.Token} {items : full.Items} {ps : Full.Delimited}
  {body : Initial.Derivation} {pos : Usize}

private theorem finish_spec [src.Fresh] (h : Returning src s t lead ctx kw items ps body pos)
    (u : full.Parser) (stop : Usize) (id : Option full.NodeId) (value : Option Full.Node)
    (rest : Initial.Derivation) (more : full.Extends t u)
    (rel : full.resolveOptional (full.decode src.spec u.nodes.val) id = some value)
    (lo : pos.val ≤ stop.val) (hi : stop.val ≤ src.spec.bytes.length)
    (ht : trace.view u.log.entries = trace.view t.log.entries ++ rest.observed) :
    finish u lead items stop id ⦃ next out => Delivers src (lead.q.depth.val + 1)
      (nodePost src s (.hit (Full.Node.jsdocSignature ctx ⟨kw.span.start.val, stop.val⟩ ps.items value)
        stop.val ⟨specToken kw :: (body.tokens ++ rest.tokens),
          ⟨.jsdoc_function_type, "signature", lead.q.pos.val, stop.val⟩ ::
            (body.marks ++ rest.marks)⟩)) next out ⦄ := by
  let node : full.Node := ⟨⟨lead.keyword.start, stop⟩, lead.q.context, .JsDocFunctionType items id⟩
  let sig := Full.Node.jsdocSignature ctx ⟨kw.span.start.val, stop.val⟩ ps.items value
  have hd : full.decodeNode src.spec (full.decode src.spec u.nodes.val)
      node = some sig := by
    have bounds : node.span.start.val ≤ node.span.stop.val ∧
        node.span.stop.val ≤ src.spec.bytes.length := by
      simp only [node, h.keyword]
      exact ⟨h.lo.trans lo, hi⟩
    rw [full.decodeNode, ite_eq_left bounds]
    simp only [node, h.keyword, h.context, (h.inner.grow more.2.2.1).2, rel]
    rfl
  have span : sig.span = specSpan node.span := by
    simp only [node, h.keyword]
    rfl
  unfold finish
  apply WP.spec_mono (driver.publish_spec more.2.1 h.width hd span)
  rintro ⟨next, out⟩ ⟨big, same, (⟨rfl, size⟩ | ⟨p, rfl, published⟩)⟩
  · exact Delivers.done ⟨(h.ext.trans more).trans big, Or.inl size⟩
  apply Delivers.done
  refine ⟨(h.ext.trans more).trans big, _, _, _, rfl, ⟨p, rfl, published⟩, ?_⟩
  simp [same, ht, h.tokens]

private theorem missing_spec [src.Fresh] (h : Returning src s t lead ctx kw items ps body pos)
    (u : full.Parser) (more : full.Extends t u) (same : u.log.entries = t.log.entries) :
    finish u lead items pos none ⦃ next out => Delivers src (lead.q.depth.val + 1)
      (nodePost src s (Full.jsdocReturn ctx lead.q.pos.val (specToken kw)
        ps pos.val body (.fail .miss))) next out ⦄ := by
  exact finish_spec h u pos none none {} more rfl (Nat.le_refl _) h.hi (by simp [same])

private theorem call_return [src.Fresh] (h : Returning src s t lead ctx kw items ps body pos) :
    Delivers src (lead.q.depth.val + 1) (nodePost src s
      (Full.jsdocReturn ctx lead.q.pos.val (specToken kw) ps pos.val body
        (Full.Read.run (Full.incremental Full.driverRules) src.spec lead.q.depth.val
          .signature_return ctx pos.val)))
      (.Call (.Node .SignatureReturn) { lead.q with pos }
        (.Types (.DocResult lead items pos))) t := by
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children.cursorNode (q := { lead.q with pos }) (ctx := ctx) .SignatureReturn rfl
      h.mode h.context h.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue src.spec pos.val) t r u
    (Full.Read.run (Full.incremental Full.driverRules) src.spec lead.q.depth.val
      .signature_return ctx pos.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := h.ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [resume, resume_type, after_result, h.saved]
      exact pending_spec h.valid grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [resume, resume_type, after_result]
      case Miss =>
        rw [reply.2]
        exact missing_spec h u more reply.1
      all_goals rw [WP.spec_ok]; apply Delivers.done; refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, rel, tokens⟩ := reply
    have progress := Full.Read.incremental_progress (r := .signature_return) rfl h.hi hit
    obtain ⟨item, unpacked, read⟩ := cursor.unpack_spec rel progress.1.le
    rw [hit, read.end_eq]
    simp only [resume, resume_type, after_result, unpacked, Std.bind_ok]
    have resolved : full.resolveOptional (full.decode src.spec u.nodes.val)
        (some item.node.id) = some (some v) :=
      Option.map_eq_some_iff.mpr ⟨v, read.node_rel.2.2, rfl⟩
    exact finish_spec h u item.stop (some item.node.id) (some v) tr more resolved
      (read.lo.trans read.gap) read.bound tokens

theorem result_spec [src.Fresh] (h : Returning src s t lead ctx kw items ps body pos) :
    result src t lead items pos ⦃ next out => Delivers src (lead.q.depth.val + 1)
      (nodePost src s (Full.jsdocReturn ctx lead.q.pos.val (specToken kw) ps pos.val body
        (Full.returnAfterReply src.spec ctx pos.val .colon
          (Full.Read.run (Full.incremental Full.driverRules) src.spec lead.q.depth.val
            .signature_return ctx pos.val)))) next out ⦄ := by
  unfold result Full.returnAfterReply
  apply WP.spec_bind (reader.scan_doc_spec src pos .Normal t.mode)
  intro item hs
  simp only [specGoal, ← h.mode] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨h.ext, rfl⟩
  | Ok first =>
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken first).kind = specTokenKind first.kind by rfl,
      show specTokenKind .Colon = .colon by rfl]
    by_cases hc : specTokenKind first.kind = .colon
    · simp only [ite_eq_left hc, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact call_return h
    · simp only [ite_eq_right hc, ↓reduceIte]
      exact missing_spec h t (.refl h.ext.2.1) rfl

end seedbed_typescript.parser.driver.jsdoc
