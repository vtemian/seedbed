import Proofs.TypeScript.Parser.DriverObjectGroups
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.object_entry

open Spec.TypeScript

theorem get_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val) :
    accessor src s q true ⦃ next u => Nodes src s q
      (Full.Read.run (Full.incremental Full.driverRules) src.spec (q.depth.val + 1)
        .get_accessor ctx q.pos.val) next u ⦄ := by
  have ready : Ready src s s q ctx {} := ⟨hm, hc, h, h32, ih, .refl h, by simp [groups.recorded]⟩
  rw [accessor, Full.run_incremental_get_accessor _ rfl]
  exact begin_spec (o := .Accessor true) ready trivial

theorem set_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val) :
    accessor src s q false ⦃ next u => Nodes src s q
      (Full.Read.run (Full.incremental Full.driverRules) src.spec (q.depth.val + 1)
        .set_accessor ctx q.pos.val) next u ⦄ := by
  have ready : Ready src s s q ctx {} := ⟨hm, hc, h, h32, ih, .refl h, by simp [groups.recorded]⟩
  rw [accessor, Full.run_incremental_set_accessor _ rfl]
  exact begin_spec (o := .Accessor false) ready trivial

theorem method_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val) :
    method src s q ⦃ next u => Nodes src s q
      (Full.Read.run (Full.incremental Full.driverRules) src.spec (q.depth.val + 1)
        .method_declaration ctx q.pos.val) next u ⦄ := by
  have ready : Ready src s s q ctx {} := ⟨hm, hc, h, h32, ih, .refl h, by simp [groups.recorded]⟩
  rw [method, Full.run_incremental_method_declaration _ rfl rfl, Full.methodReply]
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok x =>
    exact begin_spec (o := .Method x.span.start) ready ⟨x, hs.symm, rfl⟩

theorem data_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val) :
    data src s q ⦃ next u => Data src s q q.pos.val
      (Full.dataReply src.spec ctx q.pos.val q.depth.val Full.driverRules) next u ⦄ := by
  have ready : Ready src s s q ctx {} := ⟨hm, hc, h, h32, ih, .refl h, by simp [groups.recorded]⟩
  rw [data, Full.dataReply]
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok x =>
    exact begin_spec (o := .Data x.span.start) ready ⟨x, hs.symm, rfl⟩

end seedbed_typescript.parser.driver.object_entry
