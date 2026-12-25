import Proofs.TypeScript.Parser.DriverCallableSuffix
import Proofs.TypeScript.Parser.DriverParenReject
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.callable

open Spec.TypeScript

structure Looking (src : reader.Input) (s t : full.Parser) (lead : Lead) (ctx : Initial.Context) :
    Prop where
  mode : ctx.mode = specMode t.mode
  context : lead.q.context = full.project ctx
  log : s.log.Valid
  width : U32.max < Usize.max
  children : Children src lead.q.depth.val
  saved : lead.saved = s.log.live
  ext : full.Extends s t
  seen : ∃ left, Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes lead.q.pos.val .normal = .ok left ∧
    left.kind = .leftParen

def afterLook (src : reader.Input) (lead : Lead) (ctx : Initial.Context)
    (issue : Option Initial.Failure) : Initial.Reply Full.Node :=
  Full.functionAfterLook src.spec ctx lead.q.pos.val
    (Full.Read.run (Full.incremental Full.driverRules) src.spec lead.q.depth.val) issue

variable {src : reader.Input} {s t u : full.Parser} {lead : Lead} {ctx : Initial.Context}

theorem Looking.grow (h : Looking src s t lead ctx) (more : full.Extends t u) :
    Looking src s u lead ctx :=
  ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.log, h.width, h.children,
    h.saved, h.ext.trans more, h.seen⟩

private theorem Looking.rewind [src.Fresh] (h : Looking src s t lead ctx) :
    trace.Trace.rewind t.log lead.saved ⦃ log =>
      full.Extends s {t with log} ∧ log.entries = s.log.entries ∧ log.slots = t.log.slots ⦄ := by
  rw [h.saved]
  apply WP.spec_mono (trace.Trace.rewind_entries t.log s.log.live h.ext.2.1)
  rintro log ⟨valid, slots, _, tokens⟩
  have same : log.entries = s.log.entries := by
    obtain ⟨suffix, eq⟩ := h.ext.2.2.2
    rw [tokens, ← eq, ← trace.Trace.entries_length h.log, List.take_left]
  exact ⟨⟨h.ext.1, valid, h.ext.2.2.1, by simp [same]⟩, same, slots⟩

theorem Looking.selected_spec [src.Fresh] (h : Looking src s t lead ctx) (accept : Bool) :
    selected t lead accept ⦃ next u => Delivers src (lead.q.depth.val + 1)
      (cursorPost src lead.q.pos.val s (afterLook src lead ctx (if accept then none else some .miss))) next u ⦄ := by
  unfold selected
  apply WP.spec_bind h.rewind
  rintro log ⟨ext, tokens, _⟩
  cases accept with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨ext, tokens, rfl⟩
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (parenthesized_spec src s {t with log} lead ctx h.mode h.context h.log
      h.width h.children h.saved ext tokens h.seen)
    intro next done
    rw [WP.spec_ok]
    exact done

theorem Looking.speculative_large [src.Fresh] (h : Looking src s t lead ctx) {a : Initial.Reply Full.Node}
    (size : U32.max < t.nodes.val.length ∨ Usize.max ≤ t.log.slots.val.length) :
    speculative t lead (.Parse .TooLarge) ⦃ next u => Delivers src (lead.q.depth.val + 1)
      (cursorPost src lead.q.pos.val s a) next u ⦄ := by
  rw [speculative]
  apply WP.spec_bind h.rewind
  rintro log ⟨ext, _, slots⟩
  simp only [failed, Std.bind_ok, ↓reduceIte, WP.spec_ok]
  apply Delivers.done
  refine ⟨ext, ?_⟩
  change U32.max < t.nodes.val.length ∨ Usize.max ≤ log.slots.val.length
  rw [slots]
  exact size

theorem Looking.speculative_spec [src.Fresh] (h : Looking src s t lead ctx)
    {e : dispatch.StageError} {why : Initial.Failure} (agree : StageFailure e why) :
    speculative t lead e ⦃ next u => Delivers src (lead.q.depth.val + 1)
      (cursorPost src lead.q.pos.val s (afterLook src lead ctx (some why.speculate))) next u ⦄ := by
  cases e with
  | Pending target =>
    simp only [speculative, h.saved]
    apply cursor_pending_spec h.log h.ext
    rw [show why = .pending (rule.decode target) from agree]
    rfl
  | Parse reason =>
    simp only [speculative]
    apply WP.spec_bind h.rewind
    rintro log ⟨ext, tokens, _⟩
    cases reason
    case TooLarge => exact False.elim agree
    all_goals
      simp only [StageFailure] at agree
      subst why
      simp only [failed, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      apply Delivers.done
    case Exhausted => exact ⟨ext, rfl⟩
    all_goals exact ⟨ext, tokens, rfl⟩

end seedbed_typescript.parser.driver.callable
