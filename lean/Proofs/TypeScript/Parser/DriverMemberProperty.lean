import Proofs.TypeScript.Parser.DriverMemberChild
import Proofs.TypeScript.Parser.FullProperty
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.member.Path

open Spec.TypeScript

variable {p : Path} {t : full.Parser}

private theorem Ready.after_dot (h : p.Ready t) (recur : p.Recur)
    (dot : token.Token) (step : p.cursor < dot.span.stop.val ∧ dot.span.stop.val ≤ p.source.length)
    (single : Initial.Doc.Logical p.source.bytes p.ctx.mode p.cursor dot.span.stop.val [specToken dot])
    {u : full.Parser} (ext : full.Extends t u) (ht : u.log.entries = t.log.entries ++ [trace.blank dot]) :
    property p.src u p.input dot.span.stop ⦃ next =>
      p.sends (Full.accessProperty p.source p.ctx p.site p.read p.cursor (specToken dot)) next u ⦄ := by
  have mode := h.mode.trans (congrArg specMode ext.1.symm)
  rw [Full.accessProperty, Full.Read.requiredPropertyReply]
  simp only [show (specToken dot).span.stop = dot.span.stop.val by rfl]
  unfold property
  apply WP.spec_bind (reader.scan_doc_spec p.src dot.span.stop .Normal u.mode)
  intro item hs
  simp only [specGoal, ← mode] at hs
  change specScan item = Initial.Doc.Reader.scan ⟨p.ctx.mode, p.source.entry⟩ p.source.bytes dot.span.stop.val .normal at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, WP.spec_ok]
    exact Delivers.done ⟨h.ext.trans ext, rfl⟩
  | Ok x =>
    simp only [specScan, keyword_head.property_or_eof_eq, Std.bind_ok]
    by_cases allowed : (Full.propertyWord (specToken x) || (specToken x).kind == .eof) = true
    case neg =>
      simp only [ite_eq_right allowed, failed, WP.spec_ok]
      exact Delivers.done ⟨h.ext.trans ext, rfl⟩
    simp only [ite_eq_left allowed, WP.spec_ok]
    let q := { p.head.inner with pos := dot.span.stop }
    apply Delivers.call (Nat.lt_succ_self _)
      (p.children u q (.Node .PropertyAccess) p.ctx rfl mode p.context ext.2.1)
    intro r out post
    change dispatch.StagePost (NodeValue p.source) u r out
      (p.read .property_access p.ctx dot.span.stop.val) at post
    obtain ⟨more, reply⟩ := post
    have grow := ext.trans more
    rw [resume, resume_member]
    cases r with
    | Err err =>
      cases err with
      | Pending d =>
        simp only [after_property, p.saved]
        apply pending_spec p.valid (h.ext.trans grow)
        rw [reply.2]
        rfl
      | Parse e =>
        cases e <;> simp only [after_property, failed, Std.bind_ok, WP.spec_ok] <;>
          apply Delivers.done <;> refine ⟨h.ext.trans grow, ?_⟩
        case Miss => rw [reply.2]; rfl
        case TooLarge => exact reply
        all_goals rw [reply]; rfl
    | Ok value =>
      obtain ⟨node, q, tr, hit, ⟨item, rfl, rel⟩, tokens⟩ := reply
      have advance := Full.Read.incremental_progress (r := .property_access) rfl step.2 hit
      have progress := And.intro (Nat.lt_trans step.1 advance.1) advance.2
      rw [rel.1] at progress
      rw [hit, rel.1]
      simp only [after_property, Initial.cutReply, Initial.prependReply, Full.accessChild]
      refine h.append_spec recur item.span.stop (.property node)
        (.PropertyAccessExpression p.left.id item.id) "property"
        (Initial.Derivation.append {tokens := [specToken dot]} tr) grow progress ?_ ?_
        (h.property_projects grow progress rel.2.2)
      · simp [tokens, ht]
      · rw [← rel.1]
        exact single.append (Full.Read.run_logical (src := p.source) step.2 hit)

theorem Ready.common_spec (h : p.Ready t) (recur : p.Recur) :
    common p.src t p.input ⦃ next u =>
      p.sends (Full.accessMember p.source p.ctx p.site p.read p.cursor) next u ⦄ := by
  rw [Full.accessMember]
  unfold common
  apply WP.spec_bind (reader.scan_doc_spec p.src p.left.span.stop .Normal t.mode)
  intro item hs
  simp only [specGoal, ← h.mode] at hs
  change specScan item = Initial.Doc.Reader.scan ⟨p.ctx.mode, p.source.entry⟩ p.source.bytes p.cursor .normal at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨h.ext, rfl⟩
  | Ok dot =>
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
      show (specToken dot).kind = specTokenKind dot.kind by rfl,
      show specTokenKind .Dot = .dot by rfl]
    by_cases hd : specTokenKind dot.kind = .dot
    case neg =>
      have ctx : p.head.inner.context.decorator = p.ctx.flags.decorator := by
        rw [p.context]
        rfl
      simp only [ite_eq_right hd, Full.accessElement, ctx, tag, request, Std.bind_ok]
      by_cases dec : p.ctx.flags.decorator = true
      · simp only [ite_eq_left dec, WP.spec_ok]
        exact h.tag_spec recur
      · simp only [ite_eq_right dec, WP.spec_ok]
        exact h.element_spec recur
    have scan : Initial.Doc.Reader.scan ⟨p.ctx.mode, p.source.entry⟩ p.source.bytes p.cursor .normal = .ok (specToken dot) := hs.symm
    have ne : (specToken dot).kind ≠ .eof := by
      change specTokenKind dot.kind ≠ .eof
      rw [hd]
      decide
    simp only [ite_eq_left hd]
    step with trace.Trace.push_entries t.log dot h.ext.2.1 as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨h.ext, Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from h.ext.2.1))⟩
    apply WP.spec_bind (h.after_dot recur dot (reader.scan_progress scan ne)
      (Initial.Doc.Logical.one scan)
      (u := { t with log }) (full.Extends.append_log hv ht) ht)
    intro next ans
    rw [WP.spec_ok]
    exact ans

end seedbed_typescript.parser.driver.member.Path
