import Proofs.TypeScript.Parser.DriverMappedAhead
import Proofs.TypeScript.Parser.DriverMappedName
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.mapped

open Spec.TypeScript mapped_body

private theorem binder_spec {src : reader.Input} [src.Fresh] {s t : full.Parser} {lead : Opening}
    {ctx : Initial.Context} {first : Initial.Derivation} {pos : Usize} {ro : Option Full.Node}
    (a : Ready src s t lead ctx pos first ro) :
    binder src t lead pos ⦃ next u => mapped_body.Goal src s lead first
      ((input src lead ctx).binder lead.left.start.val ro pos.val) next u ⦄ := by
  simp only [binder, Full.MappedInput.binder, input, Full.typeCloseRequired]
  apply WP.spec_bind (reader.scan_doc_spec src pos .Normal t.mode)
  intro item hs
  simp only [specGoal, ← a.mode] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨a.ext, rfl⟩
  | Ok x =>
    have bounds := (reader.scan_valid (t := specToken x) hs.symm).1.1.bounds
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .LeftBracket = .leftBracket by rfl]
    by_cases hk : specTokenKind x.kind = .leftBracket
    case neg =>
      simp only [ite_eq_right hk, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨a.ext, rfl⟩
    simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte]
    step with trace.Trace.push_entries t.log x a.ext.2.1 as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, seen⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨a.ext, Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from a.ext.2.1))⟩
    rw [goal_hit, WP.spec_ok]
    have more := full.Extends.append_log (s := t) hv seen
    exact parameter_spec (a.advance more (stop := x.span.stop) (last := {tokens := [specToken x]})
      bounds.1 bounds.2 (by simp [seen]))

private theorem front_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (left : token.Token) (hm : ctx.mode = specMode t.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val) (ext : full.Extends s t)
    (bounds : left.span.start.val ≤ left.span.stop.val ∧ left.span.stop.val ≤ src.spec.bytes.length)
    (ht : t.log.entries = s.log.entries ++ [trace.blank left]) :
    let lead : Opening := ⟨q, left.span, s.log.live, none⟩
    front src t lead ⦃ next u => mapped_body.Goal src s lead {tokens := [specToken left]}
      ((input src lead ctx).front (specToken left)) next u ⦄ := by
  intro lead
  have a : Ready src s t lead ctx left.span.stop {tokens := [specToken left]} none :=
    ⟨hm, hc, h, h32, ih, rfl, ext, rfl, bounds.1, bounds.2, by simp [ht]⟩
  simp only [front, Full.MappedInput.front, input, lead,
    show (specToken left).span.stop = left.span.stop.val by rfl]
  apply WP.spec_bind (signed.read_readonly_modifier_spec src t {q with pos := left.span.stop}
    ctx hm hc ext.2.1 h32)
  rintro ⟨r, u⟩ ⟨more, post⟩
  dsimp only at post
  have grow := ext.trans more
  cases r with
  | Err e =>
    cases e
    case Miss =>
      rw [post.2, goal_none]
      exact binder_spec (a.missed more post.1)
    all_goals
      simp only [failed, Std.bind_ok]
      erw [WP.spec_ok]
      apply Delivers.done
      refine ⟨grow, ?_⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok pair =>
    obtain ⟨n, pos⟩ := pair
    obtain ⟨v, _, tr, hit, ⟨rfl, rel⟩, seen⟩ := post
    have progress := Full.Read.run_progress Full.grammar_checked (r := .readonly_modifier)
      rfl bounds.2 hit
    have b := a.advance more (stop := pos) (last := tr) progress.1.le progress.2 seen
    have ready : Ready src s u {lead with readonly := some n.id} ctx pos
        (({tokens := [specToken left]} : Initial.Derivation).append tr) (some v) :=
      ⟨b.mode, hc, h, h32, ih, rfl, grow, Slot.ofNode rel.2.2, b.lo, b.hi, b.tokens⟩
    rw [hit, Initial.optReply, goal_hit]
    exact binder_spec ready

private theorem start_body_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (left : token.Token) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val)
    (scan : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal = .ok (specToken left)) :
    let lead : Opening := ⟨q, left.span, s.log.live, none⟩
    start_body src s q left ⦃ next t => mapped_body.Goal src s lead {tokens := [specToken left]}
      ((input src lead ctx).front (specToken left)) next t ⦄ := by
  intro lead
  simp only [start_body, trace.Trace.checkpoint, Std.bind_ok]
  step with trace.Trace.push_entries s.log left h as ⟨r, log, hp⟩
  rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, seen⟩
  · simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
  exact front_spec src s {s with log} q ctx left hm hc h h32 ih
    (full.Extends.append_log hv seen) (reader.scanned_bounds (x := left) scan) seen

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .mapped_type ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_mapped_type _ rfl, Full.mappedTypeReply, start]
  apply WP.spec_bind (opening_spec src s.mode q ctx hm hc)
  intro left he
  rw [← he]
  cases left with
  | none =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  | some x =>
    exact start_body_spec src s q ctx x hm hc h h32 ih (Full.mappedOpening_scan he.symm).1

end seedbed_typescript.parser.driver.mapped
