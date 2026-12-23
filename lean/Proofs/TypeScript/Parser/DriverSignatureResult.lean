import Proofs.TypeScript.Parser.DriverSignatureFinish
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.signature

open Spec.TypeScript

structure Returning (src : Slice U8) (s t : full.Parser) (tail : Tail) (ctx : Initial.Context)
    (build : Full.SignatureBuilder) (types : Option Full.Delimited)
    (ps : Full.Delimited) (first : Initial.Derivation) : Prop where
  mode : ctx.mode = specMode t.mode
  log : s.log.Valid
  width : U32.max < Usize.max
  children : Children src tail.head.lead.q.depth.val
  saved : tail.head.lead.saved = s.log.live
  ext : full.Extends s t
  valid : tail.Valid (specSource src) t ctx build types ps
  tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens

variable {src : Slice U8} {s t : full.Parser} {tail : Tail} {ctx : Initial.Context}
    {build : Full.SignatureBuilder} {types : Option Full.Delimited}
    {ps : Full.Delimited} {first : Initial.Derivation}

theorem after_result_spec (h : Returning src s t tail ctx build types ps first)
    (u : full.Parser) (r : Reply)
    (answer : dispatch.StagePost (dispatch.CursorValue (specSource src) tail.pos.val) t r u
      (calls src tail.head.lead.q.depth .signature_return ctx tail.pos.val)) :
    let call := calls src tail.head.lead.q.depth
    after_result src u tail r ⦃ next out => Delivers src (tail.head.lead.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first
        (Initial.bindReply (Initial.optReply tail.pos.val (call .signature_return ctx tail.pos.val))
          fun ty p => Full.signatureFinish (specSource src) ctx p call (build types ps ty))))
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
      simp only [after_result, h.saved]
      exact pending_spec h.log grow (by rw [post.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        rw [post.2, Initial.optReply, prepend_pure]
        exact finish_spec src s u tail ctx build types ps first none none tail.pos
          mode h.width grow valid rfl (Nat.le_refl _) (by rw [post.1, h.tokens])
      all_goals
        simp only [after_result, WP.spec_ok]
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
    rw [hit, read.end_eq, Initial.optReply, prepend_bind]
    simp only [after_result, unpacked, Std.bind_ok]
    exact finish_spec src s u tail ctx build types ps (first.append tr) (some item.node.id)
      (some v) item.stop mode h.width grow valid resolved (read.lo.trans read.gap)
      (by simp [tokens, h.tokens, Initial.Derivation.append])

theorem result_spec (h : Returning src s t tail ctx build types ps first) :
    result src t tail ⦃ next => Delivers src (tail.head.lead.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.signatureResult (specSource src)
        ctx tail.pos.val (calls src tail.head.lead.q.depth) (build types ps)))) next t ⦄ := by
  have probe : tail.head.lead.q.context.type_probe = ctx.flags.typeProbe := by rw [h.valid.context]; rfl
  rw [result, Full.signatureResult, Full.memberResultReply]
  apply WP.spec_bind (scanner.scan_correct src tail.pos .Normal t.mode)
  intro item hs
  simp only [specGoal, ← h.mode] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨h.ext, rfl⟩
  | Ok x =>
    simp only [specScan, probe, kind_eq, Std.bind_ok, decide_eq_true_eq, beq_iff_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .Arrow = .arrow by rfl]
    cases ctx.flags.typeProbe <;> by_cases arrow : specTokenKind x.kind = .arrow <;>
      simp [arrow, failed]
    all_goals first | exact Delivers.done ⟨h.ext, rfl⟩ | skip
    all_goals
      let q := {tail.head.lead.q with pos := tail.pos}
      apply Delivers.call (Nat.lt_succ_self _)
        (h.children.cursorNode (q := q) .SignatureReturn rfl h.mode h.valid.context h.ext.2.1)
      intro r u post
      simp only [driver.resume, resume_signature, resume]
      exact after_result_spec h u r post

end seedbed_typescript.parser.driver.signature
