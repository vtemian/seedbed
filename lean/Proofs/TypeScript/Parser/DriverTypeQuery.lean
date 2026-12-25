import Proofs.TypeScript.Parser.DriverQueryName
import Proofs.TypeScript.Parser.DriverTypeAttached
import Proofs.TypeScript.Parser.FullTypeWord
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_query

open Spec.TypeScript

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next u => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .type_query ctx q.pos.val)) next u ⦄ := by
  rw [Full.run_incremental_type_query _ rfl, Full.typeQueryReply, Full.queryHeadReply]
  unfold start
  step with reader.scan_doc_spec src q.pos .Normal s.mode as ⟨item, hi⟩
  simp only [specGoal, ← hm] at hi
  rw [← hi]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok kw =>
    have bounds := reader.scanned_bounds (x := kw) hi.symm
    have escape := type_word.invalid_escape_eq ctx kw
    rw [← hc] at escape
    simp only [specScan, kind_ne, Std.bind_ok, escape,
      show (specToken kw).kind = specTokenKind kw.kind by rfl,
      show specTokenKind .KwTypeof = .kwTypeof by rfl,
      show (specToken kw).span.stop = kw.span.stop.val by rfl]
    by_cases hk : specTokenKind kw.kind = .kwTypeof
    case neg =>
      simp only [ite_eq_right hk, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte]
    by_cases bad : (!ctx.flags.typeProbe &&
        ((specToken kw).flags.fixed || (specToken kw).flags.braced)) = true
    · simp only [ite_eq_left bad, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl⟩
    simp only [ite_eq_right bad]
    step with reader.scan_doc_spec src kw.span.stop .Normal s.mode as ⟨follow, hn⟩
    simp only [specGoal, ← hm] at hn
    rw [← hn]
    cases follow with
    | Err =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl⟩
    | Ok item =>
      simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
        show (specToken item).kind = specTokenKind item.kind by rfl,
        show specTokenKind .KwImport = .kwImport by rfl]
      by_cases skip : specTokenKind item.kind = .kwImport
      · simp only [ite_eq_left skip, failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨.refl h, rfl, rfl⟩
      simp only [ite_eq_right skip, trace.Trace.checkpoint, Std.bind_ok]
      step with trace.Trace.push_entries s.log kw h as ⟨r, log, hp⟩
      rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, valid, _, tokens⟩
      · simp only [failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨.refl h,
          Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
      let inner := { q with pos := kw.span.stop }
      step with subject_spec src { s with log } inner ctx item hm hc valid h32 hn.symm
        as ⟨r, t, answer⟩
      obtain ⟨more, post⟩ := answer
      have ext := (full.Extends.append_log (s := s) valid tokens).trans more
      cases r with
      | Err e =>
        simp only [failed, Std.bind_ok, WP.spec_ok]
        apply Delivers.done
        refine ⟨ext, ?_⟩
        cases e
        case Miss => exact False.elim (Full.queryName_committed post.2)
        case TooLarge => exact post
        all_goals rw [post]; rfl
      | Ok pair =>
        obtain ⟨id, pos⟩ := pair
        obtain ⟨subjectNode, stop, tr, hit, ⟨rfl, _, _, means⟩, seen⟩ := post
        have range := Full.queryName_bounds bounds.2 hit
        let head : type_reference.Head := ⟨s.log.live, {q with pos}, kw.span.start, id.id, true⟩
        let first : Initial.Derivation :=
          ⟨specToken kw :: tr.tokens, ⟨.type_query, "name", q.pos.val, pos.val⟩ :: tr.marks⟩
        have ready : type_reference.Ready src s t head ctx subjectNode first :=
          ⟨hm.trans (congrArg specMode ext.1.symm), hc, h, h32, ih, rfl, ext,
            ⟨bounds.1.trans range.1, range.2⟩, means, by simp [seen, tokens, first]⟩
        rw [hit]
        exact ready.tail_spec

end seedbed_typescript.parser.driver.type_query
