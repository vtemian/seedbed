import Proofs.TypeScript.Parser.DriverClassName
import Proofs.TypeScript.Parser.DriverGroupsStart
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.class_definition

open Spec.TypeScript

def Prefix (src : Source) (s : full.Parser) (pos : Nat)
    (ids : Option full.Items) (mods : Option (Initial.Items Full.Node)) : Prop :=
  match ids, mods with
  | none, none => True
  | some a, some v =>
    full.ItemsRel src s a v a.span.stop.val ∧ ∃ p, v.values.head?.map (·.span.start) = some p ∧ p ≤ pos
  | _, _ => False

theorem keyword_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (expression : Bool) (ids : Option full.Items)
    (mods : Option (Initial.Items Full.Node)) (first : Initial.Derivation)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (ht : groups.recorded s t first)
    (front : Prefix src.spec t q.pos.val ids mods)
    (declared : expression = false → mods = none) :
    keyword src t q s.log.live (expression, ids) ⦃ next u => Delivers src (q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.classCoreReply src.spec ctx
        q.pos.val (Full.Read.run (Full.incremental Full.driverRules) src.spec
          q.depth.val) expression mods))) next u ⦄ := by
  rw [keyword, Full.classCoreReply]
  apply WP.spec_bind (import_token.take_spec src t q.pos .KwClass (.Word q.context) ctx hm ext.2.1 hc)
  rintro ⟨r, out⟩ ⟨more, post⟩
  have grow := ext.trans more
  simp only [import_token.Mode.read, show specTokenKind .KwClass = .kwClass by rfl] at post
  cases r with
  | Err err =>
    cases err
    case Miss =>
      simp only [post.2, Initial.bindReply, Initial.prependReply]
      apply WP.spec_bind (trace.Trace.rollback_entries h grow.2.1 grow.2.2.2)
      rintro log ⟨valid, _, tokens⟩
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨⟨grow.1, valid, grow.2.2.1, by simp [tokens]⟩, tokens, rfl⟩
    all_goals
      simp only [failed, Std.bind_ok]
      erw [WP.spec_ok]
      apply Delivers.done
      refine ⟨grow, ?_⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok span =>
    obtain ⟨kw, _, tr, hit, ⟨value, rfl, lo, le, hi⟩, seen⟩ := post
    have mode := hm.trans (congrArg specMode more.1.symm)
    have trace := groups.recorded_append (rest := tr) ht seen
    rw [hit, Full.import_bind_hit, Full.prependReply_append]
    cases ids with
    | none =>
      cases mods
      case some => contradiction
      let lead : Lead := ⟨s.log.live, {q with pos := span.stop}, expression, none, span.start⟩
      have ready : Started src s out lead ctx none kw span.stop.val (first.append tr) :=
        ⟨mode, hc, h, h32, ih, rfl, grow, congrArg Span.start value, rfl,
          declared, lo, hi, trace⟩
      simp
      apply WP.spec_bind (name_spec ready)
      intro k result
      rw [WP.spec_ok]
      exact result
    | some a =>
      cases mods with
      | none => contradiction
      | some v =>
        obtain ⟨rel, pos, head, bound⟩ := front
        have current := rel.grow more.2.2.1
        obtain ⟨start, read, eq⟩ := file.result_of_spec (parameter.start_byte_spec current head)
        let lead : Lead := ⟨s.log.live, {q with pos := span.stop}, expression, some a, start⟩
        simp [read]
        have ready : Started src s out lead ctx (some v) kw span.stop.val (first.append tr) := by
          refine ⟨mode, hc, h, h32, ih, rfl, grow, ?_, ?_, declared, ?_, hi, trace⟩
          · simp [initial, head, lead, eq]
          · exact Option.map_eq_some_iff.mpr ⟨v, current.2, rfl⟩
          · exact eq.symm ▸ bound.trans le
        apply WP.spec_bind (name_spec ready)
        intro k result
        rw [WP.spec_ok]
        exact result

end seedbed_typescript.parser.driver.class_definition
