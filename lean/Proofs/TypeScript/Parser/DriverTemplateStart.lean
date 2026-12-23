import Proofs.TypeScript.Parser.DriverTemplateRest
import Proofs.TypeScript.Parser.Parse
import Proofs.TypeScript.Parser.TokenEq
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.template

open Spec.TypeScript

private def openingStep (s : full.Parser) (q : full.Request) (f : Flavor)
    (item : core.result.Result token.Token error.LexError) : Result (Step × full.Parser) :=
  match item with
  | .Err e => do
    let next ← failed (.Lexical e)
    ok (next, s)
  | .Ok x => do
    if f.target.allowsLiteral = true ∧ specTokenKind x.kind = .noSubstitutionTemplateLiteral then
      let (r, t) ← primary.record s q.context x .NoSubstitutionTemplateLiteral
      match r with
      | .Ok p => ok (.Done (.Ok (.Node p)), t)
      | .Err e =>
        let next ← failed e
        ok (next, t)
    else if specTokenKind x.kind = .templateHead then
      let (r, t) ← primary.record s q.context x .TemplateHead
      match r with
      | .Ok p =>
        let spans ← list.«begin» s.log.live q p.span
        let next ← next_span f p.id spans
        ok (next, t)
      | .Err e =>
        let next ← failed e
        ok (next, t)
    else
      let next ← failed .Miss
      ok (next, s)

private theorem start_eq (src : Slice U8) (s : full.Parser) (q : full.Request)
    (f : Flavor) (item : core.result.Result token.Token error.LexError)
    (hs : scanner.scan src q.pos f.goal s.mode = ok item) :
    start src s q f = openingStep s q f item := by
  cases item with
  | Err e =>
    cases f <;> simp only [Flavor.goal] at hs <;> simp only [start, hs, Std.bind_ok, openingStep]
  | Ok x =>
    by_cases lit : specTokenKind x.kind = .noSubstitutionTemplateLiteral <;>
      by_cases head : specTokenKind x.kind = .templateHead <;>
      cases f <;> simp only [Flavor.goal] at hs <;>
      simp only [start, hs, kind_eq, kind_ne, Std.bind_ok, decide_eq_true_eq, openingStep,
        show specTokenKind .NoSubstitutionTemplateLiteral = .noSubstitutionTemplateLiteral by rfl,
        show specTokenKind .TemplateHead = .templateHead by rfl,
        Flavor.target, Full.TemplateTarget.allowsLiteral, lit, head, ↓reduceIte,
        Bool.false_eq_true, true_and, false_and, and_false, trace.Trace.checkpoint] <;> rfl

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (f : Flavor)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (on : Full.driverRules (rule.decode (.Node f.rule)) = true) :
    start src s q f ⦃ next t => Delivers src (q.depth.val + 1) (fun v out =>
      dispatch.StagePost (EntryRel (specSource src) q.pos.val (rule.decode (.Node f.rule))) s v out
        (Initial.run (Full.incremental Full.driverRules) (specSource src) (q.depth.val + 1)
          (rule.decode (.Node f.rule)) ctx q.pos.val)) next t ⦄ := by
  obtain ⟨item, eq, hs⟩ := file.result_of_spec (scanner.scan_correct src q.pos f.goal s.mode)
  rw [← hm] at hs
  rw [start_eq src s q f item eq]
  refine WP.spec_mono (P₀ := fun pair => Delivers src (q.depth.val + 1) (nodePost src s
    (nodeRun (specSource src) (q.depth.val + 1) f.rule ctx q.pos.val)) pair.1 pair.2) ?_
    (fun _ result => result.mono fun _ _ post => (post_template f).mpr post)
  rw [run_template f q.depth.val on, Full.templateReply, ← hs]
  cases item with
  | Err e =>
    simp only [openingStep, failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨.refl h, rfl⟩
  | Ok x =>
    have bounds := primary.scanned_bounds (x := x) hs.symm
    simp only [openingStep, specScan, show (specToken x).kind = specTokenKind x.kind by rfl]
    by_cases lit : f.target.allowsLiteral = true ∧ specTokenKind x.kind = .noSubstitutionTemplateLiteral
    · simp only [ite_eq_left lit, hc]
      have decode : full.decodeNode (specSource src) (full.decode (specSource src) s.nodes.val)
          ⟨x.span, full.project ctx, .NoSubstitutionTemplateLiteral⟩ =
          some (Full.Node.inContext ctx (specSpan x.span) .noSubstitutionTemplateLiteral
            Full.templateFields) := by
        rw [full.decodeNode, ite_eq_left bounds]
        rfl
      step with primary.record_spec (x := x) (marks :=
        [⟨rule.decode (.Node f.rule), "literal", q.pos.val, x.span.stop.val⟩]) h h32 decode rfl
        as ⟨r, out, answer⟩
      obtain ⟨ext, post⟩ := answer
      cases r with
      | Err e =>
        simp only [failed, Std.bind_ok, WP.spec_ok]
        apply Delivers.done
        exact ⟨ext, post⟩
      | Ok p =>
        rw [WP.spec_ok]
        apply Delivers.done
        obtain ⟨n, stop, tr, hit, relation, tokens⟩ := post
        exact ⟨ext, n, stop, tr, hit, ⟨p, rfl, relation⟩, tokens⟩
    simp only [ite_eq_right lit]
    by_cases head : specTokenKind x.kind = .templateHead
    case neg =>
      simp only [ite_eq_right head, failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left head]
    have decode : full.decodeNode (specSource src) (full.decode (specSource src) s.nodes.val)
        ⟨x.span, q.context, .TemplateHead⟩ =
        some (Full.Node.inContext ctx (specSpan x.span) .templateHead Full.templateFields) := by
      rw [full.decodeNode, ite_eq_left bounds, hc]
      rfl
    step with primary.record_spec (x := x) (marks := []) h h32 decode rfl as ⟨r, t, answer⟩
    obtain ⟨ext, post⟩ := answer
    cases r with
    | Err e =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      refine ⟨ext, ?_⟩
      cases e
      case TooLarge => exact post
      case Miss => cases post.2
      all_goals cases post
    | Ok p =>
      obtain ⟨_, _, _, hit, rel, tokens⟩ := post
      cases hit
      have spansEq : specSpan x.span = specSpan p.span := rel.2.1
      have left : x.span.start.val = p.span.start.val := congrArg Span.start spansEq
      have stop : x.span.stop.val = p.span.stop.val := congrArg Span.stop spansEq
      let spans : list.Head := ⟨s.log.live, p.span.start, q.depth, q.context,
        ⟨⟨p.span.stop, p.span.stop⟩, alloc.vec.Vec.new full.NodeId, false⟩⟩
      have valid : spans.Valid (specSource src) t (Full.emptyArrayItems x.span.stop.val) := by
        rw [stop]
        exact list.Head.Valid.initial (specSource src) t s.log.live p.span.start q.depth
          q.context p.span.stop (by rw [← left, ← stop]; exact bounds.1)
          (by rw [← stop]; exact bounds.2)
      have rest := rest_spec src s t f p.id spans ctx (specToken x)
        (Full.emptyArrayItems x.span.stop.val) {tokens := [specToken x]}
        q.depth.val ((specSource src).length - x.span.stop.val + 1)
        h h32 ih hm hc rfl rfl ext valid left rfl rel.2.2 tokens (Nat.lt_succ_self _)
      simp only [list.begin_eq, next_span_eq, Std.bind_ok, WP.spec_ok]
      exact rest.mono fun _ _ result => dispatch.StagePost.tagged result
        (rule.decode (.Node f.rule)) "substituted" q.pos.val

end seedbed_typescript.parser.driver.template
