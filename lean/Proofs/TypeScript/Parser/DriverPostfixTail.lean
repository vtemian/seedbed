import Proofs.TypeScript.Parser.DriverPostfixBracket
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_postfix.Path

open Spec.TypeScript

variable {p : Path} {t : full.Parser}

theorem Ready.tail_step (h : p.Ready t) (recur : p.Recur) :
    tail p.src t p.head p.item ⦃ next u =>
      p.sends (Full.postfixStep p.source p.ctx p.read p.cursor) next u ⦄ := by
  rw [tail, tail_loop, Full.postfixStep]
  apply WP.spec_bind (reader.scan_doc_spec p.src p.stop .Normal t.mode)
  intro item hs
  simp only [specGoal, ← h.mode] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨h.ext, rfl⟩
  | Ok x =>
    have scan : Initial.Doc.Reader.scan ⟨p.ctx.mode, p.source.entry⟩ p.source.bytes p.cursor .normal = .ok (specToken x) := hs.symm
    have hi := (reader.scan_valid scan).1.1.bounds.2
    simp only [specScan, p.context]
    apply WP.spec_bind (route_spec p.src t.mode p.ctx x h.mode hi)
    intro routeResult hr
    rw [← hr]
    cases routeResult with
    | Err =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨h.ext, rfl⟩
    | Ok maybe =>
      cases maybe with
      | none =>
        exact h.close
      | some form =>
        have progress : p.cursor < x.span.stop.val ∧ x.span.stop.val ≤ p.source.length :=
          ⟨route_progress (form := form.decode) scan hr.symm, hi⟩
        step with trace.Trace.push_entries t.log x h.ext.2.1 as ⟨r, log, hp⟩
        rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
        · simp only [failed, Std.bind_ok, WP.spec_ok]
          apply Delivers.done
          exact ⟨h.ext, Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from h.ext.2.1))⟩
        have grow := full.Extends.append_log (s := t) hv ht
        cases form with
        | Index =>
          erw [WP.spec_ok]
          have answer := h.index_spec recur x grow progress ht
          simp only [p.context] at answer
          exact answer
        | Array =>
          exact h.bracket_spec recur x x.span.stop none none {} grow progress True.intro
            (by simp [ht])
        | Nullable =>
          let tr : Initial.Derivation :=
            ⟨[specToken x], [⟨.postfix_type, "nullable", p.cursor, x.span.stop.val⟩]⟩
          exact h.append_spec recur x.span.stop (.nullable x.span.stop.val)
            (.JsDocNullableType p.left.id true) tr grow progress rfl (by simp [ht, tr])
            (h.nullable_projects grow progress)
        | NonNullable =>
          let tr : Initial.Derivation :=
            ⟨[specToken x], [⟨.postfix_type, "non_nullable", p.cursor, x.span.stop.val⟩]⟩
          exact h.append_spec recur x.span.stop (.nonNullable x.span.stop.val)
            (.JsDocNonNullableType p.left.id true) tr grow progress rfl (by simp [ht, tr])
            (h.nonNullable_projects grow progress)

end seedbed_typescript.parser.driver.type_postfix.Path

namespace seedbed_typescript.parser.driver.type_postfix

open Spec.TypeScript

theorem tail_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (head : Head)
    (ctx : Initial.Context) (left : cursor.Read) (a : Full.Node) (first : Initial.Derivation)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src head.inner.depth.val)
    (hm : ctx.mode = specMode s.mode) (hc : head.inner.context = full.project ctx)
    (saved : head.saved = s.log.live) (ext : full.Extends s t)
    (rel : left.Valid src.spec head.inner.pos.val t a left.stop.val)
    (ht : trace.view t.log.entries = trace.view s.log.entries ++ first.observed)
    (fuel : Nat) (enough : src.spec.bytes.length - left.stop.val < fuel) :
    tail src t head left ⦃ next u => Delivers src (head.inner.depth.val + 1) (cursorPost src head.inner.pos.val s
      (Initial.prependReply first (Full.postfixRest src.spec ctx
        (Full.Read.run (Full.incremental Full.driverRules) src.spec head.inner.depth.val)
        a left.stop.val fuel))) next u ⦄ := by
  induction fuel generalizing t left a first with
  | zero => exact False.elim (Nat.not_lt_zero _ enough)
  | succ fuel recur =>
    let p : Path := ⟨src, s, head, ctx, left.node, left.stop, a, first, fuel, h, h32, ih, hm, hc, saved, enough⟩
    have ready : p.Ready t := ⟨ext, rel, ht⟩
    have next : p.Recur := by
      intro out item v tr grow node tokens bound
      exact recur out ⟨item, item.span.stop⟩ v tr grow node tokens bound
    rw [Full.postfixRest]
    exact ready.tail_step next

end seedbed_typescript.parser.driver.type_postfix
