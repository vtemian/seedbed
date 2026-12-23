import Proofs.TypeScript.Parser.DriverParameterThis
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.parameter

open Spec.TypeScript

theorem after_groups_none (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (ht : t.log.tokens = s.log.tokens)
    (hit : Full.modifierGroupsReply (specSource src) q.depth.val Full.driverRules
      (ctx.enter .parameterModifiers) q.pos.val = .fail .miss) :
    after_groups src t ⟨s.log.live, q, .Parameter⟩ none ⦃ next => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.parameterAfterGroups (specSource src)
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val) ctx q.pos.val
        (Full.modifierGroupsReply (specSource src) q.depth.val Full.driverRules
          (ctx.enter .parameterModifiers) q.pos.val))) next t ⦄ := by
  have empty (answer : Initial.Reply Full.Node) : Initial.prependReply {} answer = answer := by
    cases answer <;> rfl
  have ready := request_spec src s t q ⟨s.log.live, none, q.pos⟩ ctx none {}
    (hm.trans (congrArg specMode ext.1.symm)) hc h h32 ih ext (by simp [ht])
    ⟨rfl, rfl, by simp⟩
  rw [empty] at ready
  rw [hit]
  exact ready

theorem after_groups_some (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (items : full.Items) (v : Initial.Items Full.Node)
    (tr : Initial.Derivation) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ tr.tokens)
    (rel : full.ItemsRel (specSource src) t items v items.span.stop.val)
    (hit : Full.modifierGroupsReply (specSource src) q.depth.val Full.driverRules
      (ctx.enter .parameterModifiers) q.pos.val = .hit v items.span.stop.val tr) :
    after_groups src t ⟨s.log.live, q, .Parameter⟩ (some items) ⦃ next => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.parameterAfterGroups (specSource src)
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val) ctx q.pos.val
        (Full.modifierGroupsReply (specSource src) q.depth.val Full.driverRules
          (ctx.enter .parameterModifiers) q.pos.val))) next t ⦄ := by
  have mode := hm.trans (congrArg specMode ext.1.symm)
  simp only [after_groups, hit, Full.parameterAfterGroups, Full.formalModifiersReply]
  apply WP.spec_bind (scanner.scan_correct src items.span.stop .Normal t.mode)
  intro item hs
  simp only [specGoal, ← mode] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, WP.spec_ok]
    exact Delivers.done ⟨ext, rfl⟩
  | Ok x =>
    have test : lead q.context x.kind = ok (Full.formalLead ctx (specTokenKind x.kind)) := by
      rw [hc, lead_eq]
    simp only [specScan, test, Std.bind_ok, show (specToken x).kind = specTokenKind x.kind by rfl]
    by_cases accept : Full.formalLead ctx (specTokenKind x.kind) = true
    case neg =>
      simp only [ite_eq_right accept, kind_eq, Std.bind_ok, decide_eq_true_eq, beq_iff_eq,
        show specTokenKind .Eof = .eof by rfl]
      by_cases eof : specTokenKind x.kind = .eof
      · simp [eof, failed, rel.span]
        exact Delivers.done ⟨ext, rfl⟩
      · simp [eof, failed]
        exact Delivers.done ⟨ext, rfl⟩
    simp only [ite_eq_left accept]
    obtain ⟨p, head, bound⟩ := Full.modifierGroupsReply_head hit
    apply WP.spec_bind (start_byte_spec rel head)
    intro k hk
    let front : Front := ⟨s.log.live, some items, k⟩
    have valid : Front.Valid (specSource src) s t front (some v) items.span.stop.val := by
      refine ⟨rfl, ?_, ?_⟩
      · change full.resolveOptionalItems (specSource src)
          (full.decode (specSource src) t.nodes.val) (some items) = some (some v)
        rw [full.resolveOptionalItems, rel.2]
        rfl
      · intro w hw
        cases hw
        exact ⟨head.trans (congrArg some hk.symm), Nat.le_trans (Nat.le_of_eq hk) bound⟩
    let first := { tr with marks := ⟨.parameter, "modifiers", q.pos.val, items.span.stop.val⟩ :: tr.marks }
    exact request_spec src s t { q with pos := items.span.stop } front ctx (some v) first
      mode hc h h32 ih ext ht valid

end seedbed_typescript.parser.driver.parameter
