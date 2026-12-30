import Proofs.TypeScript.Parser.DriverAngleHole
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.angle

open Spec.TypeScript
open list (Head)

private theorem raw_eq (site : Site) (src : reader.Input) (depth : Nat) (ctx : Initial.Context)
    (pos : Nat) :
    site.raw src.spec (depth + 1) ctx pos =
      if src.spec.language.typed then
        Full.angleListReply site.site src.spec ctx pos (read src depth ctx)
      else .fail .miss := by
  cases site with
  | «Type» =>
    exact Full.run_incremental_type_arguments_list (extra := Full.driverRules) (ctx := ctx) depth rfl
  | Expression =>
    exact Full.run_incremental_expression_arguments_list (extra := Full.driverRules)
      (ctx := ctx) depth rfl

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (site : Site)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q site ⦃ k t => Delivers src (q.depth.val + 1)
      (relatedPost (dispatch.DelimitedValue src.spec) s
        (site.raw src.spec (q.depth.val + 1) ctx q.pos.val)) k t ⦄ := by
  rw [raw_eq, reader.Input.typed_eq]
  cases js : src.javascript
  case some =>
    rw [show start src s q site = ok (.Done missed, s) by
      simp [start, js, core.option.Option.is_some, failed, missed], WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  rw [ite_eq_left (by rfl), Full.angleListReply]
  simp only [start, js, core.option.Option.is_some, Option.isSome, Bool.false_eq_true,
    ↓reduceIte, trace.Trace.checkpoint, Std.bind_ok]
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .TypeDelimiter s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err e => exact rejected_lexical (first := {}) site e h (.refl h)
  | Ok left =>
    have bounds := reader.scanned_bounds (x := left) hs.symm
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken left).kind = specTokenKind left.kind by rfl,
      show specTokenKind .Less = .less by rfl]
    by_cases hl : specTokenKind left.kind = .less
    case neg =>
      simp only [ite_eq_right hl, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left hl, Bool.false_eq_true, ↓reduceIte, list.begin_eq, Std.bind_ok]
    step with trace.Trace.push_entries s.log left h as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    let t := { s with log }
    let head : Head := ⟨s.log.live, left.span.start, q.depth, q.context,
      ⟨⟨left.span.stop, left.span.stop⟩, alloc.vec.Vec.new full.NodeId, false⟩⟩
    have data := Head.Valid.initial src.spec t s.log.live left.span.start q.depth
      q.context left.span.stop bounds.1 bounds.2
    have ready : Ready src s t q.depth.val ctx head (Full.emptyArrayItems left.span.stop.val)
        {tokens := [specToken left]} :=
      ⟨hm, hc, rfl, rfl, full.Extends.append_log hv ht, data, by simp [t, ht]⟩
    have tail := next_spec (site := site) h h32 ih
      (src.spec.bytes.length - left.span.stop.val + 1) t head _ _ ready (Nat.lt_succ_self _)
    apply WP.spec_mono tail
    rintro ⟨k, out⟩ started
    exact Delivers.tagged site.site.owner "list" q.pos.val started (by cases site <;> decide)

end seedbed_typescript.parser.driver.angle
