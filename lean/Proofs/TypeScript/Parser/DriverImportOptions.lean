import Proofs.TypeScript.Parser.DriverOptionsEnd
import Proofs.TypeScript.Parser.DriverImportAttributes
import Proofs.TypeScript.Parser.DriverAttributeEntry
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.import_options

open Spec.TypeScript

private theorem allowed_eq (k : token.TokenKind) :
    allowed k = ok (specTokenKind k == .kwWith || specTokenKind k == .kwAssert) := by
  cases k <;> rfl

private theorem request_spec (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (first : Initial.Derivation) (hm : ctx.mode = specMode t.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (ih : Children src q.depth.val)
    (ext : full.Extends s t)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    request src t q s.log.live ⦃ next => Delivers src (q.depth.val + 1) (optionsPost src s
      (Initial.prependReply first (Full.importOptionsRead (specSource src) ctx
        (Initial.run (Full.incremental Full.driverRules) (specSource src)
          q.depth.val .import_attributes ctx) q.pos.val))) next t ⦄ := by
  unfold request Full.importOptionsRead Full.attributeOptionsGuard
  apply WP.spec_bind (scanner.scan_correct src q.pos .Normal t.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err err =>
    simp only [failed, WP.spec_ok]
    exact Delivers.done ⟨ext, rfl⟩
  | Ok x =>
    simp only [specScan, allowed_eq, Std.bind_ok, show specTokenKind x.kind = (specToken x).kind by rfl]
    cases (specToken x).kind == .kwWith || (specToken x).kind == .kwAssert with
    | false =>
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, failed, WP.spec_ok]
      exact Delivers.done ⟨ext, rfl⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      apply Delivers.call (Nat.lt_succ_self _)
        (ih t q (.Node .ImportAttributes) ctx rfl hm hc ext.2.1)
      intro r u post
      rw [resume, resume_type, hc]
      exact finish_spec src s t u ctx q.pos first
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
          .import_attributes ctx q.pos.val) r hm h ext ht post

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    start src s q ⦃ k u => Delivers src (q.depth.val + 1)
      (optionsPost src s (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .import_type_attributes ctx q.pos.val)) k u ⦄ := by
  rw [Full.run_incremental_import_type_attributes _ rfl, Full.importOptionsReply]
  simp only [start, trace.Trace.checkpoint, Std.bind_ok]
  apply WP.spec_bind (import_token.take_spec src s q.pos .Comma .Token ctx hm h True.intro)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  simp only [import_token.Mode.read, show specTokenKind .Comma = .comma by rfl] at post
  cases r with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases e
    case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok comma =>
    obtain ⟨_, _, first, hit, ⟨_, rfl, _⟩, seen⟩ := post
    rw [hit, Full.import_bind_hit]
    apply WP.spec_bind (import_token.take_spec src t comma.stop .LeftBrace .Required ctx
      (hm.trans (congrArg specMode ext.1.symm)) ext.2.1 True.intro)
    rintro ⟨r, u⟩ ⟨more, post⟩
    have grow := ext.trans more
    simp only [import_token.Mode.read, show specTokenKind .LeftBrace = .leftBrace by rfl] at post
    cases r with
    | Err e =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      refine ⟨grow, ?_⟩
      cases e
      case Miss => exact False.elim (Full.import_required_noMiss post.2)
      case TooLarge => exact post
      all_goals rw [post]; rfl
    | Ok left =>
      obtain ⟨_, _, tr, hit', ⟨_, rfl, _⟩, last⟩ := post
      rw [hit', Full.import_bind_hit, Full.prependReply_append]
      apply WP.spec_bind (request_spec src s u { q with pos := left.stop } ctx (first.append tr)
        (hm.trans (congrArg specMode grow.1.symm)) hc h ih grow
        (by simp [last, seen, Initial.Derivation.append]))
      intro next result
      rw [WP.spec_ok]
      exact result.tagged _ _ _

end seedbed_typescript.parser.driver.import_options
