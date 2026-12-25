import Proofs.TypeScript.Parser.DriverClassConstructor
import Spec.TypeScript.Full.ClassStaticRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.class_special

open Spec.TypeScript object_entry

variable {src : reader.Input} {s t : full.Parser} {q : full.Request} {ctx : Initial.Context}
  {kw : token.Token}

abbrev inside (ctx : Initial.Context) (q : full.Request) (kw : token.Token) : full.Request :=
  ⟨kw.span.stop, q.depth, full.project (ctx.enter .staticBlock)⟩

private theorem static_call [src.Fresh] (h : Ready src s s q ctx {})
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal = .ok (specToken kw))
    (ext : full.Extends s t) (seen : t.log.entries = s.log.entries ++ [trace.blank kw]) :
    Nodes src s q (Initial.prependReply {tokens := [specToken kw]}
      (Full.staticBodyReply ctx (specToken kw) (call src q)))
      (.Call (.Node .Block) (inside ctx q kw) (.Classes (.Static ⟨q, s.log.live, kw.span⟩))) t := by
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t (inside ctx q kw) (.Node .Block) (ctx.enter .staticBlock) rfl
      (h.mode.trans (congrArg specMode ext.1.symm)) rfl ext.2.1)
  intro r u post
  change dispatch.StagePost (NodeValue src.spec) t r u
    (call src q .block (ctx.enter .staticBlock) kw.span.stop.val) at post
  obtain ⟨more, result⟩ := post
  have grow := ext.trans more
  simp only [resume, resume_class, after_block, Full.staticBodyReply,
    show (specToken kw).span.stop = kw.span.stop.val by rfl]
  cases r with
  | Err err =>
    cases err with
    | Pending target => exact pending_spec h.valid grow (by rw [result.2]; rfl)
    | Parse e =>
      cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;> apply Delivers.done <;>
        refine ⟨grow, ?_⟩
      case Miss => rw [result.2]; rfl
      case TooLarge => exact result
      all_goals rw [result]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, ⟨item, rfl, rfl, span, means⟩, tokens⟩ := result
    let node : full.Node := ⟨⟨kw.span.start, item.span.stop⟩, q.context,
      .ClassStaticBlockDeclaration item.id⟩
    let value := Full.Node.inContext ctx ⟨kw.span.start.val, item.span.stop.val⟩
      .classStaticBlockDeclaration (.optionalMany none (.child v .nil))
    have low := (reader.scanned_bounds (x := kw) hs).1.trans (Full.Read.run_hit_le hit)
    have hi := means.bounds.2
    rw [span] at hi
    have decode : full.decodeNode src.spec (full.decode src.spec u.nodes.val)
        node = some value := by
      unfold full.Means at means
      rw [full.decodeNode, ite_eq_left ⟨low, hi⟩]
      simp only [node, means, h.context]
      rfl
    apply WP.spec_mono (publish_spec grow.2.1 h.wide decode rfl)
    rintro ⟨k, out⟩ ⟨extra, same, (⟨rfl, size⟩ | ⟨n, rfl, rel⟩)⟩
    · exact Delivers.done ⟨grow.trans extra, Or.inl size⟩
    apply Delivers.done
    refine ⟨grow.trans extra, value, item.span.stop.val,
      Initial.Derivation.append {tokens := [specToken kw]} (tr.append {}), ?_,
      ⟨n, rfl, rel⟩, ?_⟩
    · simp only [hit, Initial.cutReply, Full.import_bind_hit, span]
      rfl
    · simp [same, tokens, seen]

theorem block_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val) :
    block src s q ⦃ next u => Nodes src s q
      (Full.Read.run (Full.incremental Full.driverRules) src.spec (q.depth.val + 1)
        .static_block ctx q.pos.val) next u ⦄ := by
  have ready : Ready src s s q ctx {} := ⟨hm, hc, h, h32, ih, .refl h, by simp [groups.recorded]⟩
  rw [block, Full.run_incremental_static_block _ rfl, Full.staticBlockReply]
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  | Ok kw =>
    simp only [kind_ne, Std.bind_ok, specScan, show specTokenKind .KwStatic = .kwStatic by rfl,
      show (specToken kw).kind = specTokenKind kw.kind by rfl]
    by_cases key : specTokenKind kw.kind = .kwStatic
    case neg =>
      simp [key, failed, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left key, Bool.false_eq_true, ↓reduceIte,
      Full.staticHead, show (specToken kw).span.stop = kw.span.stop.val by rfl]
    apply WP.spec_bind (reader.scan_doc_spec src kw.span.stop .Normal s.mode)
    intro next hn
    simp only [specGoal, ← hm] at hn
    rw [← hn]
    cases next with
    | Err e =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    | Ok item =>
      simp only [specScan, show specTokenKind .LeftBrace = .leftBrace by rfl,
        show (specToken item).kind = specTokenKind item.kind by rfl]
      by_cases good : specTokenKind item.kind = .leftBrace
      case neg =>
        simp [good, failed, WP.spec_ok]
        exact Delivers.done ⟨.refl h, rfl, rfl⟩
      have escapeEq := type_word.invalid_escape_eq ctx kw
      rw [← hc] at escapeEq
      simp only [ite_eq_left good, Bool.false_eq_true, ↓reduceIte,
        escapeEq, Std.bind_ok, trace.Trace.checkpoint]
      by_cases escaped : (!ctx.flags.typeProbe &&
          ((specToken kw).flags.fixed || (specToken kw).flags.braced)) = true
      · simp only [ite_eq_left escaped, failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨.refl h, rfl⟩
      simp only [ite_eq_right escaped]
      step with trace.Trace.push_entries s.log kw h as ⟨r, log, push⟩
      rcases push with ⟨rfl, rfl, top⟩ | ⟨rfl, valid, _, tokens⟩
      · simp only [failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨.refl h, Or.inr (top ▸ (show s.log.live.val ≤ s.log.slots.val.length
          from h))⟩
      have ext : full.Extends s {s with log} := full.Extends.append_log valid tokens
      rw [WP.spec_ok]
      refine Delivers.tagged _ _ _ ?_
      have child := static_call ready (kw := kw) hs.symm ext tokens
      unfold inside at child
      rw [hc]
      exact child

end seedbed_typescript.parser.driver.class_special
