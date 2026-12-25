import Spec.TypeScript.Full.ModifierKinds
import Proofs.TypeScript.Parser.DriverClassCandidates
import Proofs.TypeScript.Parser.DriverGroupsStart
import Proofs.TypeScript.Parser.DriverGroupsStatic
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.class_element

open Spec.TypeScript

private theorem flags_eq {src : Source} {t : full.Parser} {a : full.Items}
    {v : Initial.Items Full.Node} (rel : full.ItemsRel src t a v a.span.stop.val) :
    flags t (some a) = ok ⟨v.values.any (fun n => n.kind == .asyncKeyword),
      v.values.any (fun n => n.kind == .declareKeyword),
      v.values.any (fun n => n.kind == .accessorKeyword)⟩ := by
  simp only [flags, groups_static.any_spec .Async rel, groups_static.any_spec .Declare rel,
    groups_static.any_spec .Accessor rel, groups_static.findKeyword_eq, Std.bind_ok]
  rfl

private theorem grouped (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    (do let k ← groups.begin ⟨s.log.live, q, .ClassElement⟩
        ok (k, s)) ⦃ next u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.classElementStart src.spec ctx q.pos.val q.depth.val
        Full.driverRules)) next u ⦄ := by
  apply groups.begin_spec (q := q) (ctx := ctx.enter .classModifiers)
  refine ⟨hm, ?_, h, h32, ih, rfl, ?_, ?_, ?_, ?_⟩
  · intro p
    simp only [groups.Head.at, hc, groups.child, Std.bind_ok]
    rfl
  · intro t ext ht miss
    unfold groups.read at miss
    rw [Full.classElementStart, Full.classModifiersReply, miss, Initial.markReply, Initial.optReply,
      Full.import_bind_hit]
    simp only [groups.complete, after_groups, flags, Std.bind_ok]
    let scope := ctx.enter (Full.classMemberScope none)
    let p : Plan := ⟨src, s, { q with context := full.project scope }, ⟨s.log.live, none, q.pos⟩,
      scope, none, {}, hm, rfl, h, h32, ih, rfl, (by intro ms eq; cases eq), (by intro ms eq; cases eq)⟩
    have ready : p.Ready t := ⟨ext, ⟨rfl, rfl, by intro x e; cases e⟩, by simp [p, ht]⟩
    simp only [hc]
    apply WP.spec_bind (p.body_spec ready)
    intro k done
    rw [WP.spec_ok]
    exact done
  · intro t a v tr ext ht rel hit
    unfold groups.read at hit
    obtain ⟨_, heads, lo⟩ := Full.modifierGroupsReply_head hit
    rw [Full.classElementStart, Full.classModifiersReply, hit, Initial.markReply, Initial.optReply,
      Full.import_bind_hit]
    simp only [groups.complete, after_groups, flags_eq rel, Std.bind_ok, Std.bind_assoc]
    apply WP.spec_bind (parameter.start_byte_spec rel heads)
    intro first eq
    let history : Initial.Derivation := { tr with marks :=
      ⟨.class_element, "modifiers", q.pos.val, a.span.stop.val⟩ :: tr.marks }
    let scope := ctx.enter (Full.classMemberScope (some v))
    let p : Plan := ⟨src, s, ⟨a.span.stop, q.depth, full.project scope⟩, ⟨s.log.live, some a, first⟩,
      scope, some v, history, hm, rfl, h, h32, ih, rfl, by
        intro ms eq
        cases Option.some.inj eq
        exact Full.ModifierKinds.groups hit, by
        intro ms eq
        cases Option.some.inj eq
        rfl⟩
    have ready : p.Ready t := by
      refine ⟨ext, ⟨rfl, ?_, ?_⟩, ht⟩
      · exact Option.map_eq_some_iff.mpr ⟨v, rel.2, rfl⟩
      · intro w e
        have eq' : v = w := Option.some.inj e
        subst w
        exact ⟨heads.trans (congrArg some eq.symm), eq.symm ▸ lo⟩
    simp only [hc]
    apply WP.spec_bind (p.body_spec ready)
    intro k done
    rw [WP.spec_ok]
    exact done
  · intro t e ext ne reply
    unfold groups.read at reply
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases e
    case Miss => contradiction
    case TooLarge => exact reply
    all_goals rw [Full.classElementStart, Full.classModifiersReply, reply]; rfl
  · intro t target ext eq
    unfold groups.read at eq
    rw [Full.classElementStart, Full.classModifiersReply, eq]
    exact pending_spec h ext rfl

private theorem keep (t : full.Parser) (q : full.Request) (r : Reply)
    (hne : r ≠ .Err (.Parse .Miss)) : after_empty t q r = ok (.Done r) := by
  cases r with
  | Ok => simp [after_empty]
  | Err err =>
    cases err with
    | Pending => simp [after_empty]
    | Parse e =>
      cases e
      case Miss => contradiction
      all_goals simp [after_empty]

private theorem miss_eq (t : full.Parser) (q : full.Request) :
    after_empty t q (.Err (.Parse .Miss)) = groups.begin ⟨t.log.live, q, .ClassElement⟩ := by
  simp [after_empty, trace.Trace.checkpoint]

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start q ⦃ k => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .class_element ctx q.pos.val)) k s ⦄ := by
  rw [Full.run_incremental_class_element _ rfl, Full.classElementReply]
  rw [start, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (ih s q (.Node .SemicolonElement) ctx rfl hm hc h)
  intro r t post
  change dispatch.StagePost (NodeValue src.spec) s r t
    (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
      .semicolon_element ctx q.pos.val) at post
  rw [resume, resume_class]
  by_cases miss : r = .Err (.Parse .Miss)
  · subst r
    obtain ⟨ext, same, absent⟩ := post
    rw [miss_eq, absent, Initial.markReply, Initial.choiceReply]
    refine WP.spec_mono (grouped src t q ctx (hm.trans (congrArg specMode ext.1.symm))
      hc ext.2.1 h32 ih) ?_
    rintro ⟨k, out⟩ delivered
    exact delivered.mono fun _ _ result => dispatch.StagePost.retry ext same result
  · simp only [keep t q r miss, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ((post.tagged .class_element "empty" q.pos.val).keep miss _)

end seedbed_typescript.parser.driver.class_element
