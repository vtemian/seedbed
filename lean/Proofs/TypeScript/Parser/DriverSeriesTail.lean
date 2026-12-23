import Proofs.TypeScript.Parser.DriverSeriesSeparate
import Proofs.TypeScript.Parser.DriverSeriesFinish
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_series

open Spec.TypeScript

private def leftOf (head : Head) (item : cursor.Read) : Usize :=
  head.start.getD item.node.span.start

private theorem another_eq (s : full.Parser) (head : Head) (item : cursor.Read) (op : token.Token) :
    another s head item op = (do
      let xs ← list.append head.list item.node item.stop false
      separate s ⟨head.level, xs, some (leftOf head item)⟩ op) := by
  obtain ⟨level, xs, start⟩ := head
  cases start <;> simp only [another, Std.bind_ok] <;> rfl

theorem advance_spec (src : Slice U8) (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (depth start : Nat) (prior : List Full.Node) (item : cursor.Read) (v : Full.Node)
    (first : Initial.Derivation) (fuel : Nat)
    (h : s.log.Valid) (wide : U32.max < Usize.max) (ih : Children src depth)
    (hm : ctx.mode = specMode s.mode) (hc : head.list.context = full.project ctx)
    (hd : head.list.depth.val = depth) (saved : head.list.saved = s.log.live)
    (ext : full.Extends s t) (valid : head.list.Valid (specSource src) t
      ⟨⟨start, head.list.items.span.stop.val⟩, prior, false⟩)
    (lo : ∀ a, head.start = some a → a.val ≤ item.stop.val)
    (rel : item.Valid (specSource src) start t v item.stop.val)
    (lt : head.list.items.span.stop.val < item.stop.val)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (bound : (specSource src).length - item.stop.val < fuel) :
    advance src t head item ⦃ next u => Goal src s depth start (Initial.prependReply first
      (head.level.spec.rest (specSource src) ctx (calls src depth) start
        (head.start.map (·.val)) prior v item.stop.val fuel)) next u ⦄ := by
  induction fuel generalizing t head prior item v first with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel recur =>
    have mode := hm.trans (congrArg specMode ext.1.symm)
    rw [Full.TypeSeries.rest_succ, advance]
    apply WP.spec_bind (scanner.scan_correct src item.stop .Normal t.mode)
    intro token hs
    simp only [specGoal, ← mode] at hs
    rw [← hs]
    cases token with
    | Err e =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨ext, rfl⟩
    | Ok op =>
      have scan : Initial.scan (specSource src) item.stop.val .normal ctx.mode =
          .ok (specToken op) := hs.symm
      simp only [specScan, separator_eq, kind_eq, op_eq, Std.bind_ok, decide_eq_true_iff,
        show (specToken op).kind = specTokenKind op.kind by rfl]
      by_cases hk : specTokenKind op.kind = head.level.spec.token
      case neg =>
        simp only [ite_eq_right hk]
        exact finish_spec src s t head ctx depth start prior item v first wide hc ext valid lo rel lt ht
      have ne : (specToken op).kind ≠ .eof := by
        change specTokenKind op.kind ≠ _
        rw [hk]
        cases head.level.spec <;> decide
      have step : item.stop.val < op.span.stop.val ∧
          op.span.stop.val ≤ (specSource src).length := Initial.scan_progress scan ne
      have limits := rel.node_rel.2.2.bounds
      rw [rel.node_rel.2.1] at limits
      have left : (leftOf head item).val ≤ item.stop.val := by
        unfold leftOf
        cases anchor : head.start with
        | none => exact limits.1.trans rel.gap
        | some a => exact lo a anchor
      have origin : (head.start.map (·.val)).getD v.span.start = (leftOf head item).val := by
        rw [rel.node_rel.2.1]
        unfold leftOf
        cases head.start <;> rfl
      simp only [ite_eq_left hk, another_eq]
      step with list.append_spec src t head.list item.node item.stop false valid rel.node_rel.2.2 lt rel.bound
        as ⟨xs, save, _, level, context, _, ok⟩
      let after : Head := ⟨head.level, xs, some (leftOf head item)⟩
      let done := fun a => Initial.prependReply first (head.level.spec.later (specSource src)
        ctx (calls src depth) start (head.start.map (·.val)) prior v item.stop.val fuel
          (specToken op) a)
      apply separate_spec src s t after ctx depth start op done ext
      intro u more pushed
      refine ⟨h, wide, ih, mode.trans (congrArg specMode more.1.symm), context.trans hc,
        (congrArg UScalar.val level).trans hd, save.trans saved, ext.trans more, step.2,
        fun _ => rfl, ?_⟩
      intro out p n tr grow node progress tokens
      have advance := Nat.lt_of_lt_of_le step.1 progress
      have hi := node.bound
      have remaining := Full.TypeSeries.remaining bound advance hi
      have cursor : item.stop.val = xs.items.span.stop.val := congrArg Span.stop ok.rel.span
      let marks := head.level.spec.marked "more" item.stop.val p.stop.val (some (specToken op)) tr
      have history : out.log.tokens.map specToken =
          s.log.tokens.map specToken ++ (first.append marks).tokens := by
        simp [tokens, pushed, ht, marks, Full.TypeSeries.marked, Initial.Derivation.append]
      have ready : xs.Valid (specSource src) out
          ⟨⟨start, xs.items.span.stop.val⟩, prior ++ [v], false⟩ := by
        rw [← cursor]
        exact ok.grow (more.trans grow)
      simp only [done, Full.TypeSeries.later, ite_eq_right (Nat.not_le_of_lt advance),
        Full.prependReply_append, origin]
      exact recur out after (prior ++ [v]) p n (first.append marks)
        (context.trans hc) ((congrArg UScalar.val level).trans hd) (save.trans saved)
        ((ext.trans more).trans grow) ready
        (fun a eq => by cases eq; exact left.trans advance.le)
        (node.weaken (rel.lo.trans (rel.gap.trans step.1.le)))
        (by change xs.items.span.stop.val < _; rw [← cursor]; exact advance) history remaining

end seedbed_typescript.parser.driver.type_series
