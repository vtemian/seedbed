import Proofs.TypeScript.Parser.DriverClassExport
import Proofs.TypeScript.Parser.DriverClassKeyword
import Spec.TypeScript.Full.ModifierGroupHit
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.class_definition

open Spec.TypeScript

private theorem empty_prepend (a : Initial.Reply Full.Node) :
    Initial.prependReply {} a = a := by
  cases a with
  | hit _ _ tr => cases tr; rfl
  | fail => rfl

private abbrev after (src : reader.Input) (q : full.Request) (ctx : Initial.Context)
    (answer : Initial.Reply (Option (Initial.Items Full.Node))) :=
  Initial.bindReply answer fun mods p =>
    Full.classCoreReply src.spec (Full.classExpressionScope ctx mods) p
      (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val) true mods

private theorem empty_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (ht : t.log.entries = s.log.entries) :
    after_groups src t q s.log.live none ⦃ next u => Delivers src (q.depth.val + 1)
      (nodePost src s (after src q ctx (.hit none q.pos.val {}))) next u ⦄ := by
  let inner := Full.classExpressionScope ctx none
  let child := { q with context := full.project inner }
  have mode : inner.mode = specMode t.mode := hm.trans (congrArg specMode ext.1.symm)
  have read := keyword_spec src s t child inner true none none {} mode rfl h h32 ih ext
    (by simp [groups.recorded, ht]) trivial (by intro bad; cases bad)
  rw [empty_prepend] at read
  simp only [after_groups, hc, Std.bind_ok, after, Initial.bindReply_pure]
  exact read

private theorem grouped (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    (do let k ← groups.begin ⟨s.log.live, q, .ClassExpression⟩
        ok (k, s)) ⦃ next u => Delivers src (q.depth.val + 1)
      (nodePost src s (after src q ctx (Initial.optReply q.pos.val (groups.read src q ctx))))
      next u ⦄ := by
  apply groups.begin_spec (q := q) (ctx := ctx)
  refine ⟨hm, ?_, h, h32, ih, rfl, ?_, ?_, ?_, ?_⟩
  · intro p
    simp [groups.Head.at, hc, groups.child]
  · intro t ext ht miss
    rw [miss, Initial.optReply, groups.complete]
    exact empty_spec src s t q ctx hm hc h h32 ih ext ht
  · intro t a v tr ext ht rel hit
    have head := Full.modifierGroupsReply_head hit
    let inner := Full.classExpressionScope ctx (some v)
    let child : full.Request := ⟨a.span.stop, q.depth, full.project inner⟩
    have mode : inner.mode = specMode t.mode := hm.trans (congrArg specMode ext.1.symm)
    have ready := keyword_spec src s t child inner true (some a) (some v) tr mode rfl h h32 ih
      ext ht ⟨rel, head⟩ (by intro bad; cases bad)
    simp only [groups.complete, after_groups, hit, Initial.optReply, after, Full.import_bind_hit,
      exported_spec rel, hc, Std.bind_ok]
    exact ready
  · intro t e ext ne reply
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases e
    case Miss => contradiction
    case TooLarge => exact reply
    all_goals rw [reply]; rfl
  · intro t target ext eq
    rw [eq]
    exact pending_spec h ext rfl

theorem declaration_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    declaration src s q ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .class_declaration ctx q.pos.val)) next t ⦄ := by
  have start := keyword_spec src s s q ctx false none none {} hm hc h h32 ih (.refl h)
    (by simp [groups.recorded]) trivial (by intro; rfl)
  rw [empty_prepend] at start
  simp only [declaration, trace.Trace.checkpoint, Std.bind_ok,
    Full.run_incremental_class_declaration (extra := Full.driverRules) _ rfl, Full.classDeclarationReply]
  apply WP.spec_mono start
  rintro ⟨next, t⟩ result
  exact Delivers.tagged _ _ _ result

theorem expression_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    expression src s q ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .class_expression ctx q.pos.val)) next t ⦄ := by
  simp only [expression, trace.Trace.checkpoint, Std.bind_ok,
    Full.run_incremental_class_expression (extra := Full.driverRules) _ rfl, Full.classExpressionReply, Full.classDecorators]
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok x =>
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq, show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .At = .at by rfl]
    by_cases atSign : specTokenKind x.kind = .at
    · simp only [ite_eq_left atSign]
      apply WP.spec_mono (grouped src s q ctx hm hc h h32 ih)
      rintro ⟨next, t⟩ result
      exact Delivers.tagged _ _ _ result
    simp only [ite_eq_right atSign]
    apply WP.spec_mono (empty_spec src s s q ctx hm hc h h32 ih (.refl h) rfl)
    rintro ⟨next, t⟩ result
    exact Delivers.tagged _ _ _ result

end seedbed_typescript.parser.driver.class_definition
