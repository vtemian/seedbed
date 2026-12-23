import Proofs.TypeScript.Parser.DriverSignatureParameters
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.signature

open Spec.TypeScript

theorem after_types_spec (src : Slice U8) (s t u : full.Parser) (lead : Lead) (ctx : Initial.Context)
    (build : Full.SignatureBuilder) (first : Initial.Derivation) (r : Reply)
    (hm : ctx.mode = specMode t.mode) (hc : lead.q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src lead.q.depth.val)
    (saved : lead.saved = s.log.live) (ext : full.Extends s t)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (own : Owner.Valid (specSource src) t ctx lead.start lead.owner build)
    (lo : lead.start.val ≤ lead.q.pos.val)
    (answer : dispatch.StagePost (dispatch.DelimitedValue (specSource src)) t r u
      (calls src lead.q.depth .type_parameters ctx lead.q.pos.val)) :
    after_types src u lead r ⦃ next out => Delivers src (lead.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.signatureTailReply (specSource src) ctx
        lead.q.pos.val (calls src lead.q.depth) build))) next out ⦄ := by
  obtain ⟨more, post⟩ := answer
  have grow := ext.trans more
  have mode := hm.trans (congrArg specMode more.1.symm)
  have current := own.grow more.2.2.1
  rw [Full.signatureTailReply]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_types, saved]
      exact pending_spec h grow (by rw [post.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        have ready : Parameterizing src s u ⟨lead, none, lead.start⟩ ctx build none lead.q.pos first :=
          ⟨mode, h, h32, ih, saved, grow, Head.Valid.absent hc current lo, by rw [post.1, ht]⟩
        rw [post.2, Initial.optReply, prepend_pure]
        simp only [after_types]
        apply WP.spec_bind (parameters_spec ready)
        intro k ok
        rw [WP.spec_ok]
        exact ok
      all_goals
        simp only [after_types, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨ts, _, tr, hit, ⟨span, items, rfl, rel⟩, seen⟩ := post
    have valid := Head.Valid.present hc current lo (Initial.run_hit_le hit) rel
    have ready : Parameterizing src s u (lead.generic span items) ctx build (some ts) span.stop
        (first.append tr) :=
      ⟨mode, h, h32, ih, saved, grow, valid, by simp [seen, ht, Initial.Derivation.append]⟩
    rw [hit, rel.cursor, Initial.optReply, prepend_bind, after_types_ok]
    apply WP.spec_bind (parameters_spec ready)
    intro k ok
    rw [WP.spec_ok]
    exact ok

theorem tail_spec (src : Slice U8) (s t : full.Parser) (q : full.Request) (owner : Owner)
    (start : Usize) (ctx : Initial.Context) (build : Full.SignatureBuilder) (first : Initial.Derivation)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (own : Owner.Valid (specSource src) t ctx start owner build) (lo : start.val ≤ q.pos.val) :
    tail t q owner start s.log.live ⦃ next => Delivers src (q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.signatureTailReply (specSource src) ctx
        q.pos.val (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val)
          build))) next t ⦄ := by
  rw [tail, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (ih t q (.Delimited .TypeParameters) ctx rfl hm hc ext.2.1)
  intro r u post
  simp only [driver.resume, resume_signature, resume]
  exact after_types_spec src s t u ⟨q, owner, start, s.log.live⟩ ctx build first r
    hm hc h h32 ih rfl ext ht own lo post

end seedbed_typescript.parser.driver.signature
