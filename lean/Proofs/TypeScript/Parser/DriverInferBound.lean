import Proofs.TypeScript.Parser.DriverInferFinish
import Proofs.TypeScript.Parser.DriverAnnotation
import Proofs.TypeScript.Parser.FullTypeWord
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.infer

open Spec.TypeScript

variable {src : reader.Input} {s t u : full.Parser} {head : Head} {ctx : Initial.Context}
  {keyword : Token} {ident : Full.Node} {first : Initial.Derivation}

private theorem Ready.target_call [src.Fresh] (h : Ready src s t head ctx keyword ident first)
    (kw : token.Token) (more : full.Extends t u)
    (ht : u.log.entries = t.log.entries ++ [trace.blank kw])
    (lo : head.ident.span.stop.val ≤ kw.span.stop.val)
    (hi : kw.span.stop.val ≤ src.spec.bytes.length) :
    Delivers src (head.q.depth.val + 1) (nodePost src s (answer head ctx keyword ident first
      (Full.inferBoundFinish src.spec ctx head.ident.span.stop.val (specToken kw)
        (calls src head .type (ctx.enter .conditionalBound) kw.span.stop.val))))
      (.Call (.Node .«Type»)
        ⟨kw.span.stop, head.q.depth, full.project (ctx.enter .conditionalBound)⟩
        (.Types (.Infer head (.Constraint kw.span.stop)))) u := by
  let child : full.Request :=
    ⟨kw.span.stop, head.q.depth, full.project (ctx.enter .conditionalBound)⟩
  have mode : (ctx.enter .conditionalBound).mode = specMode u.mode := by
    rw [Initial.Context.enter_mode, more.1, ← h.mode]
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children.cursorNode (q := child) (ctx := ctx.enter .conditionalBound) .«Type» rfl mode rfl more.2.1)
  intro r v post
  change dispatch.StagePost (dispatch.CursorValue src.spec kw.span.stop.val) u r v
    (calls src head .type (ctx.enter .conditionalBound) kw.span.stop.val) at post
  obtain ⟨ext, reply⟩ := post
  have grow := more.trans ext
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [driver.resume, resume_type, resume, h.saved]
      exact pending_spec h.valid (h.ext.trans grow) (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [driver.resume, resume_type, resume, failed, Std.bind_ok, WP.spec_ok]
      all_goals
        apply Delivers.done
        refine ⟨h.ext.trans grow, ?_⟩
      case TooLarge => exact reply
      case Miss => rw [reply.2]; rfl
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨value, _, tr, hit, hv, tokens⟩ := reply
    have progress := Full.Read.incremental_progress (r := .type) rfl hi hit
    obtain ⟨p, read, rel⟩ := cursor.unpack_spec hv progress.1.le
    rw [rel.end_eq] at hit progress
    rw [hit]
    simp only [driver.resume, resume_type, resume, read, Std.bind_ok]
    exact h.finish_spec kw p value tr grow rel.node_rel.2.2 (lo.trans progress.1.le) progress.2
      (by simp [tokens, ht])

private theorem Ready.target_spec [src.Fresh] (h : Ready src s t head ctx keyword ident first)
    (kw : token.Token) (more : full.Extends t u)
    (ht : u.log.entries = t.log.entries ++ [trace.blank kw])
    (lo : head.ident.span.stop.val ≤ kw.span.stop.val)
    (hi : kw.span.stop.val ≤ src.spec.bytes.length) :
    target src u head kw.span.stop ⦃ next out => Delivers src (head.q.depth.val + 1)
      (nodePost src s (answer head ctx keyword ident first
        (Full.inferBoundFinish src.spec ctx head.ident.span.stop.val (specToken kw)
          (Full.inferOperand src.spec ctx kw.span.stop.val (calls src head)))))
      next out ⦄ := by
  let q := {head.q with pos := kw.span.stop}
  have ask := h.target_call kw more ht lo hi
  have project : q.context = full.project ctx := h.context
  have probe : head.q.context.type_probe = ctx.flags.typeProbe := by rw [h.context]; rfl
  simp only [target, Full.inferOperand, Full.typeOperandReply, probe,
    operand_eq {head.q with pos := kw.span.stop} ctx h.context, Std.bind_ok]
  cases onProbe : ctx.flags.typeProbe with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ask
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (reader.scan_doc_spec src kw.span.stop .TypeDelimiter u.mode)
    intro item hs
    simp only [specGoal, more.1, ← h.mode] at hs
    rw [← hs]
    cases item with
    | Err =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨h.ext.trans more, rfl⟩
    | Ok x =>
      simp only [specScan, annotation.boundary_eq, Std.bind_ok,
        show (specToken x).kind = specTokenKind x.kind by rfl]
      cases Full.typeOperandBoundary (specTokenKind x.kind) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        exact ask
      | true =>
        simp only [↓reduceIte]
        apply WP.spec_bind (annotation.missing_spec src.spec u q ctx project more.2.1
          h.width hi)
        rintro ⟨next, v⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨p, rfl, built⟩)⟩
        · erw [WP.spec_ok]
          exact Delivers.done ⟨(h.ext.trans more).trans grow, Or.inl size⟩
        have stop : kw.span.stop.val = p.span.stop.val := built.1
        have seen : trace.view v.log.entries =
            trace.view t.log.entries ++ (Full.HintReport.atom (specToken kw) ++ Full.HintReport.empty) := by simp [same, ht]
        have done := h.finish_spec kw ⟨p, p.span.stop⟩ (Full.Node.missingType ctx kw.span.stop.val) {}
          (more.trans grow) built.2.2 (lo.trans stop.le) (stop.ge.trans hi) seen
        simp only [← stop] at done
        exact done

theorem Ready.bound_spec [src.Fresh] (h : Ready src s t head ctx keyword ident first)
    (kw : token.Token)
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes head.ident.span.stop.val .normal =
      .ok (specToken kw)) :
    bound src t head kw ⦃ next out => Delivers src (head.q.depth.val + 1)
      (nodePost src s (answer head ctx keyword ident first
        (Full.inferBound src.spec ctx head.ident.span.stop.val (specToken kw)
          (calls src head)))) next out ⦄ := by
  simp only [bound, Full.inferBound, h.context, type_word.invalid_escape_eq, Std.bind_ok]
  by_cases escaped : (!ctx.flags.typeProbe &&
      ((specToken kw).flags.fixed || (specToken kw).flags.braced)) = true
  · simp only [ite_eq_left escaped, failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨h.ext, rfl⟩
  simp only [ite_eq_right escaped]
  step with trace.Trace.push_entries t.log kw h.ext.2.1 as ⟨r, log, pushed⟩
  rcases pushed with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
  · simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨h.ext, Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from h.ext.2.1))⟩
  have bounds := (reader.scan_valid hs).1.1.bounds
  exact h.target_spec kw (u := {t with log}) (full.Extends.append_log hv ht) ht bounds.1 bounds.2

end seedbed_typescript.parser.driver.infer
