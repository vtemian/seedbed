import Proofs.TypeScript.Parser.DriverCursorCut
import Spec.TypeScript.Full.AnnotationRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.annotation

open Spec.TypeScript

theorem boundary_eq (k : token.TokenKind) :
    boundary k = ok (Full.typeOperandBoundary (specTokenKind k)) := by
  cases k <;> rfl

theorem missing_spec (src : Source) (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (hi : q.pos.val ≤ src.length) :
    missing s q ⦃ next u => Published src s (Full.Node.missingType ctx q.pos.val)
      q.pos.val next u ⦄ := by
  rw [missing, hc]
  refine publish_spec h h32 ?_ rfl
  rw [full.decodeNode, ite_eq_left (And.intro (Nat.le_refl _) hi)]
  rfl

private theorem target_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (child : full.Request)
    (ctx : Initial.Context) (pos : Nat) (colon : token.Token) (a : Initial.Reply Full.Node)
    (hm : ctx.mode = specMode t.mode) (hc : child.context = full.project ctx)
    (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (ht : t.log.entries = s.log.entries ++ [trace.blank colon]) (hi : child.pos.val ≤ src.spec.bytes.length)
    (takeChild : Delivers src (child.depth.val + 1)
      (cursorPost src pos s (Full.annotationFinish pos (specToken colon) a))
      (.Call (.Node .«Type») child (.Cut s.log.live child.pos)) t) :
    target src t child s.log.live ⦃ next u => Delivers src (child.depth.val + 1)
      (cursorPost src pos s (Full.annotationFinish pos (specToken colon)
        (Full.typeOperandReply src.spec ctx child.pos.val a))) next u ⦄ := by
  have probe : child.context.type_probe = ctx.flags.typeProbe := by rw [hc]; rfl
  unfold target Full.typeOperandReply
  rw [probe]
  cases ctx.flags.typeProbe with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact takeChild
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (reader.scan_doc_spec src child.pos .TypeDelimiter t.mode)
    intro item hs
    simp only [specGoal, ← hm] at hs
    rw [← hs]
    cases item with
    | Err e =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨ext, rfl⟩
    | Ok x =>
      simp only [specScan, boundary_eq, Std.bind_ok,
        show (specToken x).kind = specTokenKind x.kind by rfl]
      cases Full.typeOperandBoundary (specTokenKind x.kind) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        exact takeChild
      | true =>
        simp only [↓reduceIte]
        apply WP.spec_mono (missing_spec src.spec t child ctx hc ext.2.1 h32 hi)
        rintro ⟨next, u⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨p, rfl, built⟩)⟩
        · exact Delivers.done ⟨ext.trans grow, Or.inl size⟩
        apply Delivers.done
        refine ⟨ext.trans grow, _, _, _, rfl, Or.inl ⟨p, rfl, built⟩, ?_⟩
        simp [same, ht, Initial.Derivation.append]

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next t => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .annotation ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_annotation _ rfl, Full.annotationReply]
  unfold start
  step with reader.scan_doc_spec src q.pos .Normal s.mode as ⟨item, hi⟩
  simp only [specGoal, ← hm] at hi
  rw [← hi]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok colon =>
    have bounds := reader.scanned_bounds (x := colon) hi.symm
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken colon).kind = specTokenKind colon.kind by rfl,
      show specTokenKind .Colon = .colon by rfl,
      show (specToken colon).span.stop = colon.span.stop.val by rfl]
    by_cases hk : specTokenKind colon.kind = .colon
    case neg =>
      simp only [ite_eq_right hk, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte]
    step as ⟨saved, eq⟩
    subst saved
    step with trace.Trace.push_entries s.log colon h as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    let child := { q with pos := colon.span.stop }
    let t := { s with log }
    have ext := full.Extends.append_log (s := s) hv ht
    refine target_spec src s t child ctx q.pos.val colon _ hm hc h32 ext ht bounds.2 ?_
    rw [Full.annotationFinish]
    refine Delivers.tagged _ _ _ ?_
    exact Delivers.cursor_cut (q := child) (reader.scan_valid (t := specToken colon) hi.symm).1.1.bounds.1
      { tokens := [specToken colon] } h ext (by simp [t, ht])
      (ih t child (.Node .«Type») ctx rfl hm hc hv)

end seedbed_typescript.parser.driver.annotation
