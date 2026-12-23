import Proofs.TypeScript.Parser.DriverSignatureResult
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.signature

open Spec.TypeScript

structure Parameterizing (src : Slice U8) (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (build : Full.SignatureBuilder) (types : Option Full.Delimited)
    (pos : Usize) (first : Initial.Derivation) : Prop where
  mode : ctx.mode = specMode t.mode
  log : s.log.Valid
  width : U32.max < Usize.max
  children : Children src head.lead.q.depth.val
  saved : head.lead.saved = s.log.live
  ext : full.Extends s t
  valid : head.Valid (specSource src) t ctx build types pos.val
  tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens

variable {src : Slice U8} {s t : full.Parser} {head : Head} {ctx : Initial.Context}
    {build : Full.SignatureBuilder} {types : Option Full.Delimited}
    {pos : Usize} {first : Initial.Derivation}

theorem after_parameters_spec (h : Parameterizing src s t head ctx build types pos first)
    (u : full.Parser) (r : Reply)
    (answer : dispatch.StagePost (dispatch.DelimitedValue (specSource src)) t r u
      (calls src head.lead.q.depth .parameter_list (ctx.enter (.parameters .ordinary)) pos.val)) :
    let call := calls src head.lead.q.depth
    after_parameters src u head r ⦃ next out => Delivers src (head.lead.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first
        (Initial.bindReply (Initial.cutReply head.lead.q.pos.val
          (call .parameter_list (ctx.enter (.parameters .ordinary)) pos.val))
          fun ps p => Full.signatureResult (specSource src) ctx p call (build types ps))))
      next out ⦄ := by
  dsimp only
  obtain ⟨more, post⟩ := answer
  have grow := h.ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_parameters, h.saved]
      exact pending_spec h.log grow (by rw [post.2]; rfl)
    | Parse e =>
      cases e <;> simp only [after_parameters, failed, Std.bind_ok, WP.spec_ok] <;>
        apply Delivers.done <;> refine ⟨grow, ?_⟩
      case Miss => rw [post.2]; rfl
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨ps, _, tr, hit, ⟨span, items, rfl, rel⟩, seen⟩ := post
    have valid := (h.valid.grow more.2.2.1).parameters rel (Initial.run_hit_le hit)
    have ready : Returning src s u ⟨head, items, head.aligned span, span.stop⟩ ctx
        build types ps (first.append tr) :=
      ⟨h.mode.trans (congrArg specMode more.1.symm), h.log, h.width, h.children, h.saved, grow,
        valid, by simp [seen, h.tokens, Initial.Derivation.append]⟩
    rw [hit, rel.cursor, Initial.cutReply, prepend_bind, after_parameters_ok]
    apply WP.spec_bind (result_spec ready)
    intro k ok
    rw [WP.spec_ok]
    exact ok

theorem parameters_spec (h : Parameterizing src s t head ctx build types pos first) :
    parameters src t head pos ⦃ next => Delivers src (head.lead.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.signatureParameters (specSource src) ctx
        head.lead.q.pos.val pos.val (calls src head.lead.q.depth) (build types)))) next t ⦄ := by
  rw [parameters, Full.signatureParameters, Full.callableParametersReply]
  apply WP.spec_bind (scanner.scan_correct src pos .Normal t.mode)
  intro item hs
  simp only [specGoal, ← h.mode] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨h.ext, rfl⟩
  | Ok x =>
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .LeftParen = .leftParen by rfl]
    by_cases left : specTokenKind x.kind = .leftParen
    case neg =>
      simp only [ite_eq_right left, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨h.ext, rfl⟩
    simp only [ite_eq_left left, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    let scope := ctx.enter (.parameters .ordinary)
    let q : full.Request := ⟨pos, head.lead.q.depth, full.project scope⟩
    have mode : scope.mode = specMode t.mode := (Initial.Context.enter_mode _ _).trans h.mode
    rw [h.valid.context]
    apply Delivers.call (Nat.lt_succ_self _)
      (h.children t q (.Delimited .ParameterList) scope rfl mode rfl h.ext.2.1)
    intro r u post
    simp only [driver.resume, resume_signature, resume]
    exact after_parameters_spec h u r post

end seedbed_typescript.parser.driver.signature
