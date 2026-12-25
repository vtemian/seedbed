import Spec.TypeScript.Full.ModifierKinds
import Proofs.TypeScript.Parser.DriverDeclarationWrap
import Proofs.TypeScript.Parser.DriverGroupsStart
import Proofs.TypeScript.Parser.DriverClassExport
import Proofs.TypeScript.Parser.DriverCut
import Spec.TypeScript.Full.DeclarationRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.declaration

open Spec.TypeScript

private def project (style : Full.DeclarationStyle) : Style :=
  ⟨style.exported, style.isAsync, style.ambient⟩

private theorem style_eq {src : Source} {t : full.Parser} {a : full.Items}
    {v : Initial.Items Full.Node} (rel : full.ItemsRel src t a v a.span.stop.val) :
    style t a = ok (project (Full.declarationStyle v)) := by
  simp only [style, class_definition.exported_spec rel, groups_static.any_spec _ rel,
    groups_static.findKeyword_eq, Std.bind_ok]
  rfl

private theorem matches_export_eq (style : Full.DeclarationStyle) (exported : Bool) :
    matches_export (project style) exported = ok (style.exported.isSome == exported) := by
  obtain ⟨exportFlag, _, _⟩ := style
  cases exportFlag <;> cases exported <;> rfl

private theorem scoped_eq (q : full.Request) (pos : Usize) (style : Full.DeclarationStyle)
    (ctx : Initial.Context) (hc : q.context = full.project ctx) :
    «scoped» q pos (project style) = ok ⟨pos, q.depth, full.project (style.scope ctx)⟩ := by
  obtain ⟨_, _, context⟩ := q
  change context = _ at hc
  subst context
  obtain ⟨_, _, ambient⟩ := style
  cases ambient <;> rfl

private theorem accept_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (exported : Bool) (a : full.Items) (v : Initial.Items Full.Node)
    (tr : Initial.Derivation) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (ht : groups.recorded s t tr)
    (rel : full.ItemsRel src.spec t a v a.span.stop.val)
    (hit : groups.read src q ctx = .hit v a.span.stop.val tr) :
    after_groups src t q (s.log.live, exported) (some a) ⦃ next u =>
      Delivers src (q.depth.val + 1) (nodePost src s
        (Full.declarationGroups src.spec (Full.Read.run (Full.incremental Full.driverRules)
          src.spec q.depth.val) ctx q.pos.val exported (.hit v a.span.stop.val tr))) next u ⦄ := by
  simp only [after_groups, style_eq rel, matches_export_eq, Std.bind_ok, Full.declarationGroups]
  change (if ((Full.declarationStyle v).exported.isSome == exported) then do
      let inside ← «scoped» q a.span.stop (project (Full.declarationStyle v))
      let word ← parameter.start_byte t a
      worker src t (modified inside s a word (project (Full.declarationStyle v)))
    else do
      let restored ← trace.Trace.rewind t.log s.log.live
      let fail ← failed .Miss
      ok (fail, { t with log := restored })) ⦃ next u => _ ⦄
  by_cases accept : (Full.declarationStyle v).exported.isSome = exported
  · erw [ite_eq_left (beq_iff_eq.mpr accept), ite_eq_left accept]
    rw [scoped_eq q a.span.stop _ ctx hc, Std.bind_ok]
    obtain ⟨_, heads, lo⟩ := Full.modifierGroupsReply_head hit
    apply WP.spec_bind (parameter.start_byte_spec rel heads)
    intro word eq
    let style := Full.declarationStyle v
    let scope := style.scope ctx
    let child : full.Request := ⟨a.span.stop, q.depth, full.project scope⟩
    let head := modified child s a word (project style)
    have mode : scope.mode = specMode t.mode := by
      have m := hm.trans (congrArg specMode ext.1.symm)
      unfold scope Full.DeclarationStyle.scope
      split <;> exact m
    have start := worker_spec (head := head) mode rfl ext.2.1 ih
      (modified_complete (q := child) (style := project style) (ctx := scope)
        (tr := tr) (word := word) h h32 ext rel (Full.ModifierKinds.groups hit)
        (heads.trans (congrArg some eq.symm))
        (eq.symm ▸ lo) ht)
    cases (Full.declarationStyle v).exported with
    | none => exact start
    | some deflt =>
      apply WP.spec_mono start
      rintro ⟨k, out⟩ result
      exact Delivers.tagged _ _ _ result
  · erw [ite_eq_right (mt beq_iff_eq.mp accept), ite_eq_right accept]
    apply WP.spec_bind (trace.Trace.rollback_entries h ext.2.1 ext.2.2.2)
    rintro log ⟨valid, _, tokens⟩
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    apply Delivers.done
    exact ⟨⟨ext.1, valid, ext.2.2.1, by simp [tokens]⟩, tokens, rfl⟩

theorem grouped_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (exported : Bool) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val) :
    (do let k ← grouped s q exported; ok (k, s)) ⦃ next u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.declarationGroups src.spec
        (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val)
        ctx q.pos.val exported (groups.read src q ctx))) next u ⦄ := by
  simp only [grouped, trace.Trace.checkpoint, Std.bind_ok]
  apply groups.begin_spec (q := q) (ctx := ctx)
  refine ⟨hm, ?_, h, h32, ih, rfl, ?_, ?_, ?_, ?_⟩
  · intro p
    simp only [groups.Head.at, hc, groups.child, Std.bind_ok]
    change Std.bind (ok true) (fun b => if b then ok { q with pos := p, context := full.project ctx }
      else ok { q with pos := p, context := { full.project ctx with
        await_context := (full.project ctx).parameter_outer_await } }) = _
    rw [Std.bind_ok]
    rfl
  · intro t ext ht miss
    simp only [groups.complete, after_groups, failed, Std.bind_ok, miss]
    erw [WP.spec_ok]
    exact Delivers.done ⟨ext, ht, rfl⟩
  · intro t a v tr ext ht rel hit
    rw [hit, groups.complete]
    exact accept_spec src s t q ctx exported a v tr hm hc h h32 ih ext ht rel hit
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

end seedbed_typescript.parser.driver.declaration
