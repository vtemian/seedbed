import Proofs.TypeScript.Parser.DriverCursorRead
import Proofs.TypeScript.Parser.DriverPending
import Spec.TypeScript.Full.ArrayItemsRun
import Spec.TypeScript.Full.IncrementalGrowth
import Spec.TypeScript.Full.TypeParameterTail
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_parameter

open Spec.TypeScript

abbrev readType (src : reader.Input) (head : Head) (ctx : Initial.Context) :=
  Full.Read.run (Full.incremental Full.driverRules) src.spec head.q.depth.val .type ctx

theorem typed_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (phase : Phase) (label : String) (pos : Nat) (marker : token.Token)
    (first : Initial.Derivation) (next : Full.Node → Nat → Initial.Reply Full.Node)
    (hm : ctx.mode = specMode t.mode) (hc : head.q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src head.q.depth.val)
    (ext : full.Extends s t) (saved : head.saved = s.log.live)
    (ht : seedbed_typescript.trace.view t.log.entries = seedbed_typescript.trace.view s.log.entries ++ first.observed)
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes pos .normal = .ok (specToken marker))
    (accepted : ∀ (u : full.Parser) (p : cursor.Read) (v : Full.Node) (trace : Initial.Derivation),
      full.Extends t u → full.Means src.spec u p.node.id v →
      marker.span.stop.val ≤ p.stop.val → p.stop.val ≤ src.spec.bytes.length →
      seedbed_typescript.trace.view u.log.entries = seedbed_typescript.trace.view s.log.entries ++ trace.observed →
      accept src u head phase p ⦃ k out => Delivers src (head.q.depth.val + 1)
        (nodePost src s (Initial.prependReply trace (next v p.stop.val))) k out ⦄) :
    typed t head phase marker ⦃ k u => Delivers src (head.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.typeParamTyped label pos (specToken marker)
        (readType src head ctx marker.span.stop.val) next))) k u ⦄ := by
  unfold typed
  step with trace.Trace.push_entries t.log marker ext.2.1 as ⟨r, log, hp⟩
  rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, pushed⟩
  · simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨ext, Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from ext.2.1))⟩
  simp only [WP.spec_ok]
  let w := { t with log }
  let child := { head.q with pos := marker.span.stop }
  have written : full.Extends t w := full.Extends.append_log hv pushed
  apply Delivers.call (Nat.lt_succ_self _) (ih.cursorNode (s := w) (q := child) .«Type» rfl hm hc hv)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue src.spec marker.span.stop.val) w r u
    (readType src head ctx marker.span.stop.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := written.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [resume, resume_type, finish_type, saved]
      exact pending_spec h (ext.trans grow) (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [resume, resume_type, finish_type, failed, Std.bind_ok, WP.spec_ok]
      case Miss =>
        simp
        exact Delivers.done ⟨ext.trans grow, by rw [reply.2]; rfl⟩
      all_goals
        apply Delivers.done
        refine ⟨ext.trans grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨v, _, last, hit, value, tokens⟩ := reply
    have progress := Full.Read.incremental_progress (r := .type) rfl
      (show marker.span.stop.val ≤ src.spec.bytes.length from (reader.scan_valid hs).1.1.bounds.2)
      hit
    obtain ⟨p, read, rel⟩ := cursor.unpack_spec value progress.1.le
    rw [rel.end_eq] at hit progress
    rw [hit, Full.typeParamTyped, Full.prependReply_append]
    simp only [resume, resume_type, finish_type, read, Std.bind_ok]
    let trace := first.append (Full.typeParamTrace label pos (specToken marker) p.stop.val last)
    apply accepted u p v trace grow rel.node_rel.2.2 progress.1.le progress.2
    rw [tokens]
    simp [w, pushed, ht, trace, Initial.Derivation.append, Full.typeParamTrace]

end seedbed_typescript.parser.driver.type_parameter
