import Proofs.TypeScript.Parser.DriverJsxOpenAttrs
import Proofs.TypeScript.Parser.FullJsxDelimiter
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsx_open

open Spec.TypeScript

open seedbed_typescript.parser.driver.jsx

variable {src : reader.Input} {s t : full.Parser} {lead : Lead} {ctx : Initial.Context}
  {left : Token} {first : Initial.Derivation}

private theorem Ready.types_spec [src.Fresh] («name» : full.Parsed) (key : Full.Node)
    (h : Ready src s t lead ctx left first «name».span.stop)
    (keyId : full.Means src.spec t «name».id key) :
    jsx.Goal src s lead.q.depth.val (deliver src lead ctx first
      (Initial.bindReply (Initial.optReply «name».span.stop.val
        (Run src lead.q.depth.val .type_arguments ctx «name».span.stop.val))
        (properties src lead ctx left key)))
      (.Call (.Delimited .TypeArguments) { lead.q with pos := «name».span.stop }
        (.Jsx (.TypeArguments lead «name»))) t := by
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t { lead.q with pos := «name».span.stop } (.Delimited .TypeArguments) ctx
      rfl h.mode h.context h.ext.2.1)
  intro r u post
  change relatedPost (dispatch.DelimitedValue src.spec) t
    (Run src lead.q.depth.val .type_arguments ctx «name».span.stop.val) r u at post
  obtain ⟨more, result⟩ := post
  have grow := h.ext.trans more
  simp only [resume, resume_jsx, after_types]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      rw [h.saved]
      exact pending_node h.valid grow (by rw [result.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        have next := h.advance u «name».span.stop {} more (Nat.le_refl _) (by simp [Trace, result.1])
        rw [result.2, Initial.optReply, Full.import_bind_hit, deliver, Full.prependReply_append]
        apply WP.spec_bind (next.attrs_spec «name».id none key none (keyId.grow more.2.2.1) rfl)
        intro k good; rw [WP.spec_ok]; exact good
      all_goals rw [WP.spec_ok]; apply Delivers.done; refine ⟨grow, ?_⟩
      case TooLarge => exact result
      all_goals rw [result]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, ⟨span, items, rfl, rel⟩, seen⟩ := result
    have order := (Full.Read.run_hit_le hit).trans rel.cursor.le
    have next := h.advance u span.stop tr more order seen
    rw [hit, rel.cursor, Initial.optReply, Full.import_bind_hit, deliver, Full.prependReply_append]
    apply WP.spec_bind (next.attrs_spec «name».id (some items) key (some v)
      (keyId.grow more.2.2.1) (by rw [full.resolveOptionalItems, rel.inner.2]; rfl))
    intro k good; rw [WP.spec_ok]; exact good

private theorem Ready.arguments_spec [src.Fresh] («name» : full.Parsed) (key : Full.Node)
    (h : Ready src s t lead ctx left first «name».span.stop)
    (keyId : full.Means src.spec t «name».id key) :
    after_name src t lead (.Ok (.Node «name»)) ⦃ next u => jsx.Goal src s lead.q.depth.val
      (deliver src lead ctx first (Initial.bindReply
        (Full.jsxTypeArgs src.spec ctx (Run src lead.q.depth.val) «name».span.stop.val)
        (properties src lead ctx left key))) next u ⦄ := by
  unfold after_name Full.jsxTypeArgs
  apply WP.spec_bind (reader.scan_doc_spec src «name».span.stop .Normal t.mode)
  intro r hs
  simp only [specGoal, ← h.mode] at hs
  rw [← hs]
  cases r with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨h.ext, rfl⟩
  | Ok item =>
    simp only [specScan, kind_eq, Std.bind_ok, show specTokenKind .Less = .less by rfl,
      show (specToken item).kind = specTokenKind item.kind by rfl, decide_eq_true_eq, beq_iff_eq]
    split
    · rw [WP.spec_ok]
      exact Ready.types_spec «name» key h keyId
    rw [Full.import_bind_hit, deliver, Full.prependReply_append]
    have next := h.advance t «name».span.stop {} (.refl h.ext.2.1) (Nat.le_refl _) (by simp [Trace])
    apply WP.spec_bind (next.attrs_spec «name».id none key none keyId rfl)
    intro k good; rw [WP.spec_ok]; exact good

private theorem Ready.name_spec [src.Fresh] (pos : Usize) (h : Ready src s t lead ctx left first pos) :
    jsx.Goal src s lead.q.depth.val (deliver src lead ctx first
      (Initial.bindReply (Run src lead.q.depth.val .jsx_tag_name ctx pos.val) fun «name» p =>
        Initial.bindReply (Full.jsxTypeArgs src.spec ctx (Run src lead.q.depth.val) p)
          (properties src lead ctx left «name»)))
      (.Call (.Node .JsxTagName) { lead.q with pos := pos } (.Jsx (.TagName lead))) t := by
  apply Delivers.call (Nat.lt_succ_self _) (h.children t { lead.q with pos := pos }
    (.Node .JsxTagName) ctx rfl h.mode h.context h.ext.2.1)
  intro r u post
  change nodePost src t (Run src lead.q.depth.val .jsx_tag_name ctx pos.val) r u at post
  obtain ⟨more, result⟩ := post
  have grow := h.ext.trans more
  rw [resume, resume_jsx]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_name, h.saved]
      exact pending_node h.valid grow (by rw [result.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        simp only [after_name, decline, h.saved]
        exact reject h.valid grow (by rw [result.2]; rfl)
      all_goals rw [after_name, WP.spec_ok]; apply Delivers.done; refine ⟨grow, ?_⟩
      case TooLarge => exact result
      all_goals rw [result]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, ⟨«name», rfl, rfl, _, means⟩, trace⟩ := result
    have next := h.advance u «name».span.stop tr more (Full.Read.run_hit_le hit) trace
    rw [hit, Full.import_bind_hit, deliver, Full.prependReply_append]
    exact Ready.arguments_spec «name» v next means

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (wide : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next t => jsx.Goal src s q.depth.val (Initial.bindReply
      (Full.jsxFront src.spec ctx (Run src q.depth.val) q.pos.val)
      (Full.jsxFinishHead src.spec ctx)) next t ⦄ := by
  obtain ⟨g, read, goal⟩ := jsx_delimiter.entry_goal_eq ctx.flags.jsxEntry
  have entry : jsx_delimiter.entry_goal q.context.jsx_entry = ok g := by rw [hc]; exact read
  simp only [start, trace.Trace.checkpoint, entry, Std.bind_ok, Full.jsxFront, Full.jsxToken]
  apply WP.spec_bind (reader.scan_doc_spec src q.pos g s.mode)
  intro r hs
  rw [goal, ← hm] at hs
  rw [← hs]
  cases r with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok x =>
    have lo := (reader.scanned_bounds (x := x) hs.symm).1
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
      show specTokenKind .Less = .less by rfl, show (specToken x).kind = specTokenKind x.kind by rfl]
    by_cases less : specTokenKind x.kind = .less
    case neg =>
      simp [less, failed]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left less]
    step with trace.Trace.push_entries s.log x h as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp [failed]
      exact Delivers.done ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    rw [WP.spec_ok, Full.import_bind_hit]
    have ready : Ready src s { s with log } ⟨s.log.live, x.span.start, q⟩ ctx (specToken x)
        ⟨[specToken x], []⟩ x.span.stop :=
      ⟨hc, hm, h, wide, ih, rfl, .append_log hv ht, rfl, lo, by simp [Trace, ht]⟩
    exact Ready.name_spec x.span.stop ready

end seedbed_typescript.parser.driver.jsx_open
