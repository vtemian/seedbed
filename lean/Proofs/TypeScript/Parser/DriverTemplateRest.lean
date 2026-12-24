import Proofs.TypeScript.Parser.DriverChoice
import Proofs.TypeScript.Parser.DriverTemplateFinish
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.template

open Spec.TypeScript

theorem rest_spec (src : Slice U8) (s t : full.Parser) (f : Flavor) (head : full.NodeId)
    (spans : list.Head) (ctx : Initial.Context) (opening : Token) (items : Initial.Items Full.Node)
    (first : Initial.Derivation) (depth fuel : Nat)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src depth)
    (hm : ctx.mode = specMode s.mode) (hc : spans.context = full.project ctx)
    (hd : spans.depth.val = depth) (saved : spans.saved = s.log.live)
    (ext : full.Extends s t) (valid : spans.Valid (specSource src) t items)
    (hs : opening.span.start = spans.start.val) (hi : opening.span.stop = items.span.start)
    (means : full.Means (specSource src) t head
      (Full.Node.inContext ctx opening.span .templateHead Full.templateFields))
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (bound : (specSource src).length - items.span.stop < fuel) :
    Delivers src (depth + 1) (nodePost src s (Initial.prependReply first
      (Full.templateRest f.target ctx opening items (nodeRun (specSource src) depth f.spanRule ctx) fuel)))
      (.Call (.Node f.spanRule) ⟨spans.items.span.stop, spans.depth, spans.context⟩
        (.TemplateSpans f head spans)) t := by
  induction fuel generalizing t spans items first with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel recur =>
    have mode := hm.trans (congrArg specMode ext.1.symm)
    have cursor : items.span.stop = spans.items.span.stop.val := congrArg Span.stop valid.rel.span
    have le : items.span.stop ≤ (specSource src).length := by rw [cursor]; exact valid.rel.bounds.2
    have progress : Full.ArrayProgress (specSource src)
        (nodeRun (specSource src) depth f.spanRule ctx) := spanProgress f
    rw [Full.templateRest_succ progress le fuel]
    let q : full.Request := ⟨spans.items.span.stop, spans.depth, spans.context⟩
    apply Delivers.call (Nat.lt_succ_of_le hd.le)
      (ih t q (.Node f.spanRule) ctx hd mode (by cases f <;> exact hc) ext.2.1)
    intro r u stage
    have post := (post_span (src := specSource src) (d := spans.depth.val)
      (pos := spans.items.span.stop.val) (ctx := ctx) f).mp stage
    rw [hd, ← cursor] at post
    obtain ⟨more, reply⟩ := post
    have grow := ext.trans more
    cases r with
    | Err err =>
      cases err with
      | Pending d =>
        simp only [resume, after_span, saved]
        apply WP.spec_bind (trace.Trace.rollback h grow.2.1 grow.2.2.2)
        rintro log ⟨ok, _, tokens⟩
        rw [WP.spec_ok]
        apply Delivers.done
        exact ⟨⟨grow.1, ok, grow.2.2.1, by simp [tokens]⟩, tokens, by rw [reply.2]; rfl⟩
      | Parse e =>
        cases e
        case Miss =>
          simp only [resume, after_span, failed, Std.bind_ok, WP.spec_ok]
          apply Delivers.done
          exact ⟨grow, by rw [reply.2, cursor]; rfl⟩
        all_goals
          simp only [resume, after_span, WP.spec_ok]
          apply Delivers.done
          refine ⟨grow, ?_⟩
        case TooLarge => exact reply
        all_goals rw [reply]; rfl
    | Ok x =>
      obtain ⟨value, _, tr, hit, ⟨item, rfl, rfl, _, child⟩, tokens⟩ := reply
      have step := progress le hit
      have remaining := Full.templateSpan_remaining progress le bound hit
      rw [hit]
      simp only [resume, after_span, Initial.cutReply]
      apply WP.spec_bind (list.append_spec src u spans item item.span.stop false
        (valid.grow more) child (cursor ▸ step.1) step.2)
      rintro next ⟨saved', start', depth', context', _, ok⟩
      apply WP.spec_bind (is_tail_spec child)
      intro last eq
      rw [eq]
      have start := hs.trans (congrArg UScalar.val start').symm
      have history : u.log.tokens.map specToken =
          s.log.tokens.map specToken ++ (first.append tr).tokens := by
        simp [tokens, ht, Initial.Derivation.append]
      cases value.isTemplateTail with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Full.prependReply_append, next_span_eq,
          Std.bind_ok, WP.spec_ok]
        exact recur u next (Full.pushArray items value item.span.stop.val false) (first.append tr)
          (context'.trans hc) ((congrArg UScalar.val depth').trans hd) (saved'.trans saved)
          grow ok start hi (means.grow more.2.2.1) history remaining
      | true =>
        simp only [↓reduceIte]
        apply WP.spec_mono (finish_spec f head next ctx opening (items.values ++ [value])
          item.span.stop.val grow.2.1 h32 (context'.trans hc) start (means.grow more.2.2.1)
          (by rw [hi]; exact ok))
        rintro ⟨final, out⟩ ⟨advance, same, (⟨rfl, size⟩ | ⟨p, rfl, rel⟩)⟩
        · apply Delivers.done
          exact ⟨grow.trans advance, Or.inl size⟩
        · apply Delivers.done
          refine ⟨grow.trans advance, _, _, first.append tr, rfl, ⟨p, rfl, rel⟩, ?_⟩
          rw [same]
          exact history

end seedbed_typescript.parser.driver.template
