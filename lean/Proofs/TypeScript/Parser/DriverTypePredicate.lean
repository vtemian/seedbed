import Proofs.TypeScript.Parser.DriverArrowRecord
import Proofs.TypeScript.Parser.DriverPredicateTail
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_predicate

open Spec.TypeScript

private def recorded (src : Source) (t : full.Parser) (ctx : Initial.Context) (pos : Usize) :
    Option full.Parsed → Option Token → Prop
  | none, none => True
  | some p, some kw =>
    full.NodeRel src t p (Full.Node.inContext ctx kw.span .assertsKeyword .nil) pos.val
  | _, _ => False

private theorem read_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (seed : Seed) (ctx : Initial.Context)
    (pos : Usize) (modifier : Option Token) (hm : ctx.mode = specMode t.mode)
    (hc : seed.q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src seed.q.depth.val) (saved : seed.saved = s.log.live)
    (lower : seed.q.pos.val ≤ pos.val)
    (ext : full.Extends s t) (mod : recorded src.spec t ctx pos seed.modifier modifier)
    (ht : trace.view t.log.entries = trace.view s.log.entries ++ Full.HintReport.bare (modifier.toList)) :
    read src t seed pos ⦃ next u => Delivers src (seed.q.depth.val + 1)
      (cursorPost src seed.q.pos.val s (Full.predicateAfterSubject src.spec ctx seed.q.pos.val
        (Full.Read.run (Full.incremental Full.driverRules) src.spec seed.q.depth.val .type ctx)
        modifier (subjects src.spec ctx pos.val seed.q.depth.val modifier.isSome))) next u ⦄ := by
  have shape : seed.modifier.isSome = modifier.isSome := by
    cases hm : seed.modifier <;> cases modifier <;> simp [hm, recorded] at mod ⊢
  have eq : core.option.Option.is_some seed.modifier = modifier.isSome := by
    rw [← shape]
    cases seed.modifier <;> rfl
  simp only [read, eq]
  step with subject_spec src t { seed.q with pos } ctx modifier.isSome hm hc ext.2.1 h32
    as ⟨r, u, result⟩
  obtain ⟨more, post⟩ := result
  have grow := ext.trans more
  cases r with
  | Err e =>
    cases e
    case Miss =>
      rw [saved, post.2, Full.predicateAfterSubject]
      exact miss_spec h grow
    all_goals
      simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      refine ⟨grow, ?_⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok p =>
    obtain ⟨⟨label, v⟩, stop, tr, hit, rel, tokens⟩ := post
    change full.NodeRel src.spec u p v stop at rel
    have subjectRel : full.NodeRel src.spec u p v p.span.stop.val := ⟨rfl, rel.2⟩
    rw [hit, rel.1, Full.predicateAfterSubject]
    have ready : Ready src s u ⟨seed, p⟩ ctx ⟨modifier, label, v, tr⟩ := by
      refine ⟨hm.trans (congrArg specMode more.1.symm), hc, h, h32, ih, saved, grow,
        subjectRel, ?_, shape, ?_, ?_,
        lower.trans ((subject_advance hit).trans rel.1.le), by simp [tokens, ht]⟩
      · cases hw : seed.modifier <;> cases modifier <;> rw [hw] at mod
        · rfl
        · contradiction
        · contradiction
        · have child := mod.2.2.grow more.2.2.1
          unfold full.Means at child
          simp only [Option.map, full.resolveOptional, child]
          rfl
      · cases hw : seed.modifier <;> cases modifier <;> rw [hw] at mod
        · simp only [Full.PredicateHead.mod, Option.map, Option.getD, subjectRel.2.1]
          rfl
        · contradiction
        · contradiction
        · simp only [Full.PredicateHead.mod, Option.map, Option.getD]
          exact congrArg Span.start mod.2.1
      · cases hw : seed.modifier <;> cases modifier <;> rw [hw] at mod
        · have bounds := subjectRel.2.2.bounds
          rw [subjectRel.2.1] at bounds
          simp only [Option.getD]
          exact bounds.1
        · contradiction
        · contradiction
        · have bounds := mod.2.2.bounds
          rw [mod.2.1] at bounds
          have advance := subject_progress (pos := pos.val) (by rw [mod.1]; exact bounds.2) hit
          rw [rel.1, mod.1] at advance
          simp only [Option.getD]
          exact bounds.1.trans advance
    exact ready.tail_spec

theorem simple_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    simple src s q ⦃ next u => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .type_predicate ctx q.pos.val)) next u ⦄ := by
  rw [Full.run_incremental_type_predicate _ rfl, Full.predicateSimple]
  simp only [simple, trace.Trace.checkpoint, Std.bind_ok]
  exact read_spec src s s ⟨s.log.live, q, none⟩ ctx q.pos none hm hc h h32 ih rfl
    (Nat.le_refl _) (.refl h) trivial (by simp)

private theorem ahead_eq (src : reader.Input) [src.Fresh] (mode : token.Mode) (pos : Usize)
    (ctx : Initial.Context) (hm : ctx.mode = specMode mode) :
    ahead src mode pos ⦃ kw => kw.map specToken =
      Full.assertionToken src.spec ctx pos.val ⦄ := by
  rw [ahead, Full.assertionToken]
  step with reader.scan_doc_spec src pos .Normal mode as ⟨item, hs⟩
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err => rw [WP.spec_ok]; rfl
  | Ok kw =>
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken kw).kind = specTokenKind kw.kind by rfl,
      show (specToken kw).span.stop = kw.span.stop.val by rfl,
      show specTokenKind .KwAsserts = .kwAsserts by rfl]
    by_cases hk : specTokenKind kw.kind = .kwAsserts
    case neg =>
      simp only [ite_eq_right hk, ↓reduceIte, WP.spec_ok]
      rfl
    simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte]
    step with reader.scan_doc_spec src kw.span.stop .Normal mode as ⟨next, hn⟩
    simp only [specGoal, ← hm] at hn
    rw [← hn]
    cases next with
    | Err => rw [WP.spec_ok]; rfl
    | Ok item =>
      simp only [specScan, yield_expression.preceding_line_break_eq, named.property_word_eq,
        Std.bind_ok]
      cases (specToken item).precedingLineBreak <;> cases Full.propertyWord (specToken item) <;>
        simp [WP.spec_ok]

theorem assertion_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    assertion src s q ⦃ next u => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .asserts_predicate ctx q.pos.val)) next u ⦄ := by
  rw [Full.run_incremental_asserts_predicate _ rfl, Full.predicateAssertion, assertion]
  apply WP.spec_bind (ahead_eq src s.mode q.pos ctx hm)
  intro item hs
  rw [← hs]
  cases item with
  | none =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  | some kw =>
    have scan := (Full.assertionToken_some hs.symm).1
    have invalid := type_word.invalid_escape_eq ctx kw
    rw [← hc] at invalid
    simp only [Option.map, invalid, Std.bind_ok]
    by_cases escaped : (!ctx.flags.typeProbe &&
        ((specToken kw).flags.fixed || (specToken kw).flags.braced)) = true
    · simp only [ite_eq_left escaped, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl⟩
    simp only [ite_eq_right escaped, trace.Trace.checkpoint, Std.bind_ok, hc]
    have decode : full.decodeNode src.spec (full.decode src.spec s.nodes.val)
        ⟨kw.span, full.project ctx, .AssertsKeyword⟩ =
        some (Full.Node.inContext ctx (specSpan kw.span) .assertsKeyword .nil) := by
      rw [full.decodeNode, ite_eq_left (reader.scanned_bounds (x := kw) scan)]
      rfl
    step with arrow.record_at (x := kw) h h32 decode rfl as ⟨r, t, ext, result⟩
    rcases result with ⟨rfl, size⟩ | ⟨p, rfl, rel, tokens⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨ext, size⟩
    exact read_spec src s t ⟨s.log.live, q, some p⟩ ctx kw.span.stop (some (specToken kw))
      (hm.trans (congrArg specMode ext.1.symm)) hc h h32 ih rfl
      (reader.scan_valid scan).1.1.bounds.1 ext rel tokens

end seedbed_typescript.parser.driver.type_predicate
