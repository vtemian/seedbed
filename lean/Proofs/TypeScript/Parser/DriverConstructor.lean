import Proofs.TypeScript.Parser.DriverConstructorMember
import Proofs.TypeScript.Parser.FullNames
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.constructor

open Spec.TypeScript

private theorem ordinary_eq (k : token.TokenKind) :
    name_role.NameRole.Ordinary.accepts k =
      ok (Initial.NameRole.ordinary.accepts (specTokenKind k)) := by
  obtain ⟨_, eq, rfl⟩ := file.result_of_spec (name_role.NameRole.accepts_spec .Ordinary k)
  exact eq

private theorem and_result (a b : Bool) : (if a then ok b else ok false) = ok (a && b) := by
  cases a <;> rfl

theorem lead_eq (ctx : Initial.Context) (k : token.TokenKind) :
    lead (full.project ctx) k =
      ok (specTokenKind k == .eof || Full.primaryLead ctx (specTokenKind k)) := by
  cases k <;>
    simp only [lead, ordinary_eq, primary.permits_reference_eq, Std.bind_ok, and_result] <;> rfl

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .new_expression ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_new_expression _ rfl, Full.newReply, Full.constructorReply]
  unfold start
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok kw =>
    have bounds := reader.scanned_bounds (x := kw) hs.symm
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken kw).kind = specTokenKind kw.kind by rfl,
      show specTokenKind .KwNew = .kwNew by rfl,
      show (specToken kw).span.stop = kw.span.stop.val by rfl]
    by_cases start : specTokenKind kw.kind = .kwNew
    case neg =>
      simp only [ite_eq_right start, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left start, Bool.false_eq_true, ↓reduceIte]
    simp only [Full.constructorPeek, show (specToken kw).span.stop = kw.span.stop.val by rfl]
    apply WP.spec_bind (reader.scan_doc_spec src kw.span.stop .Normal s.mode)
    intro peek hp
    simp only [specGoal, ← hm] at hp
    rw [← hp]
    cases peek with
    | Err e =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl⟩
    | Ok t =>
      simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
        show (specToken t).kind = specTokenKind t.kind by rfl,
        show specTokenKind .Dot = .dot by rfl]
      by_cases dot : specTokenKind t.kind = .dot
      · simp only [ite_eq_left dot, failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨.refl h, rfl, rfl⟩
      have valid := lead_eq ctx t.kind
      rw [← hc] at valid
      simp only [ite_eq_right dot, valid, Std.bind_ok]
      by_cases allowed : (specTokenKind t.kind == .eof || Full.primaryLead ctx (specTokenKind t.kind)) = true
      case neg =>
        simp only [ite_eq_right allowed, failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨.refl h, rfl⟩
      simp only [ite_eq_left allowed, trace.Trace.checkpoint, Std.bind_ok]
      step with trace.Trace.push_entries s.log kw h as ⟨r, log, pushed⟩
      rcases pushed with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
      · simp only [failed, Std.bind_ok, WP.spec_ok]
        apply Delivers.done
        exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
      let t := { s with log }
      let child := { q with pos := kw.span.stop }
      simp only [WP.spec_ok]
      apply Delivers.call (Nat.lt_succ_self _)
        (ih t child (.Node .MemberExpression) ctx rfl hm hc hv)
      intro reply u post
      rw [resume]
      exact after_member_spec src s t u q ctx kw reply hm hc h h32 ih
        (full.Extends.append_log hv ht) ht bounds post

end seedbed_typescript.parser.driver.constructor
