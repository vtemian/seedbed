import Proofs.TypeScript.Parser.DriverAnnotation
import Proofs.TypeScript.Parser.DriverPredicatePublish
import Spec.TypeScript.Full.IncrementalGrowth
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_predicate

open Spec.TypeScript

structure Target (src : reader.Input) (s t u : full.Parser) (head : Head) (ctx : Initial.Context)
    (a : Full.PredicateHead) (kw : token.Token) : Prop where
  ready : Ready src s t head ctx a
  appended : full.Extends t u
  tokens : u.log.entries = t.log.entries ++ [trace.blank kw]
  order : head.subject.span.stop.val ≤ kw.span.stop.val
  bound : kw.span.stop.val ≤ src.spec.bytes.length

abbrev child (head : Head) (kw : token.Token) := { head.seed.q with pos := kw.span.stop }

abbrev readType (src : reader.Input) (head : Head) (ctx : Initial.Context) :=
  Full.Read.run (Full.incremental Full.driverRules) src.spec head.seed.q.depth.val .type ctx

abbrev finishType (head : Head) (ctx : Initial.Context) (a : Full.PredicateHead)
    (kw : token.Token) :=
  Full.predicateFinish ctx head.seed.q.pos.val head.subject.span.stop.val a (specToken kw)

variable {src : reader.Input} {s t u : full.Parser} {head : Head} {ctx : Initial.Context}
  {a : Full.PredicateHead} {kw : token.Token}

private theorem finish_hit (head : Head) (ctx : Initial.Context) (a : Full.PredicateHead)
    (kw : token.Token) (v : Full.Node) (stop : Nat) (tr : Initial.Derivation) :
    ∃ all, finishType head ctx a kw (.hit v stop tr) =
      .hit (Full.Node.predicate ctx (a.mod ctx) a.subject (some v)) stop all ∧
        all.observed = (Full.HintReport.bare a.modifier.toList ++ a.first.observed) ++
          (Full.HintReport.atom (specToken kw) ++ tr.observed) := by
  simp only [finishType, Full.predicateFinish, Initial.cutReply]
  cases hm : a.modifier <;>
    exact ⟨_, rfl, by simp [Full.PredicateHead.prefix, hm, Initial.Derivation.append]⟩

theorem Target.finish_spec [src.Fresh] (h : Target src s t u head ctx a kw) (w : full.Parser)
    (p : full.Parsed) (v : Full.Node) (tr : Initial.Derivation) (more : full.Extends u w)
    (rel : full.NodeRel src.spec w p v p.span.stop.val)
    (advance : kw.span.stop.val ≤ p.span.stop.val)
    (ht : trace.view w.log.entries = trace.view u.log.entries ++ tr.observed) :
    finish w head (some p) ⦃ next out => Delivers src (head.seed.q.depth.val + 1)
      (cursorPost src head.seed.q.pos.val s (finishType head ctx a kw (.hit v p.span.stop.val tr))) next out ⦄ := by
  obtain ⟨all, heq, tokens⟩ := finish_hit head ctx a kw v p.span.stop.val tr
  rw [heq]
  have hi := rel.2.2.bounds.2
  rw [rel.2.1] at hi
  have ty : full.resolveOptional (full.decode src.spec w.nodes.val) (some p.id) =
      some (some v) := Option.map_eq_some_iff.mpr ⟨v, rel.2.2, rfl⟩
  have ext := h.appended.trans more
  apply WP.spec_mono (h.ready.finish_spec ext (some p) (some v)
    (congrArg Span.stop rel.2.1) ty (h.order.trans advance) hi)
  rintro ⟨next, out⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨item, rfl, built⟩)⟩
  · exact Delivers.done ⟨(h.ready.ext.trans ext).trans grow, Or.inl size⟩
  apply Delivers.done
  refine ⟨(h.ready.ext.trans ext).trans grow, _, _, _, rfl, Or.inl ⟨item, rfl, built⟩, ?_⟩
  simp [same, ht, h.tokens, h.ready.tokens, tokens]

theorem Target.call_spec [src.Fresh] (h : Target src s t u head ctx a kw) :
    Delivers src (head.seed.q.depth.val + 1)
      (cursorPost src head.seed.q.pos.val s (finishType head ctx a kw (readType src head ctx kw.span.stop.val)))
      (.Call (.Node .«Type») (child head kw) (.Types (.Predicate head kw.span.stop))) u := by
  have mode := h.ready.mode.trans (congrArg specMode h.appended.1.symm)
  apply Delivers.call (Nat.lt_succ_self _)
    (h.ready.children u (child head kw) (.Node .«Type») ctx rfl mode h.ready.context h.appended.2.1)
  intro r w post
  change dispatch.StagePost (dispatch.CursorValue src.spec kw.span.stop.val) u r w
    (readType src head ctx kw.span.stop.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := (h.ready.ext.trans h.appended).trans more
  rw [resume, resume_type]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_type, h.ready.saved]
      exact cursor_pending_spec h.ready.valid grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [after_type, failed, Std.bind_ok, WP.spec_ok]
      all_goals
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case Miss => rw [reply.2]; rfl
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok value =>
    obtain ⟨v, _, tr, hit, rel, tokens⟩ := reply
    have progress := Full.Read.incremental_progress (r := .type) rfl h.bound hit
    obtain ⟨item, unpack, valid⟩ := cursor.unpack_spec rel progress.1.le
    obtain ⟨all, heq, seen⟩ := finish_hit head ctx a kw v item.stop.val tr
    rw [hit, valid.end_eq, heq]
    simp only [after_type, unpack, Std.bind_ok]
    have ty : full.resolveOptional (full.decode src.spec w.nodes.val)
        (some item.node.id) = some (some v) :=
      Option.map_eq_some_iff.mpr ⟨v, valid.node_rel.2.2, rfl⟩
    have order := h.order.trans valid.lo
    apply WP.spec_bind (h.ready.finish_spec (h.appended.trans more) (some item.node) (some v)
      (congrArg Span.stop valid.node_rel.2.1) ty order (valid.gap.trans valid.bound))
    rintro ⟨result, out⟩ published
    apply WP.spec_bind (cursor.carry_spec published (h.ready.before.trans order)
      valid.gap valid.bound)
    rintro k ⟨bigger, same, (⟨rfl, size⟩ | ⟨x, rfl, built⟩)⟩
    · rw [WP.spec_ok]
      exact Delivers.done ⟨grow.trans bigger, Or.inl size⟩
    rw [WP.spec_ok]
    apply Delivers.done
    refine ⟨grow.trans bigger, _, _, _, rfl, built, ?_⟩
    simp [same, tokens, h.tokens, h.ready.tokens, seen]

theorem Target.target_spec [src.Fresh] (h : Target src s t u head ctx a kw) :
    target src u head kw.span.stop ⦃ next out => Delivers src (head.seed.q.depth.val + 1)
      (cursorPost src head.seed.q.pos.val s (finishType head ctx a kw (Full.typeOperandReply src.spec ctx
        kw.span.stop.val (readType src head ctx kw.span.stop.val)))) next out ⦄ := by
  have probe : head.seed.q.context.type_probe = ctx.flags.typeProbe := by rw [h.ready.context]; rfl
  have mode := h.ready.mode.trans (congrArg specMode h.appended.1.symm)
  have ext := h.ready.ext.trans h.appended
  simp only [target, Full.typeOperandReply, probe]
  cases ctx.flags.typeProbe with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact h.call_spec
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (reader.scan_doc_spec src kw.span.stop .TypeDelimiter u.mode)
    intro item hs
    simp only [specGoal, ← mode] at hs
    rw [← hs]
    cases item with
    | Err =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨ext, rfl⟩
    | Ok next =>
      simp only [specScan, annotation.boundary_eq, Std.bind_ok,
        show (specToken next).kind = specTokenKind next.kind by rfl]
      cases Full.typeOperandBoundary (specTokenKind next.kind) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        exact h.call_spec
      | true =>
        simp only [↓reduceIte]
        apply WP.spec_bind (annotation.missing_spec src.spec u (child head kw)
          ctx h.ready.context ext.2.1 h.ready.wide h.bound)
        rintro ⟨result, w⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨p, rfl, built⟩)⟩
        · erw [WP.spec_ok]
          exact Delivers.done ⟨ext.trans more, Or.inl size⟩
        have stop : kw.span.stop.val = p.span.stop.val := built.1
        have final := h.finish_spec w p (Full.Node.missingType ctx kw.span.stop.val)
          {} more ⟨rfl, built.2⟩ stop.le (by simp [same])
        rw [← stop] at final
        exact final

end seedbed_typescript.parser.driver.type_predicate
