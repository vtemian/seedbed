import Proofs.TypeScript.Parser.DriverJsxPair
import Proofs.TypeScript.Parser.DriverJsxList
import Proofs.TypeScript.Parser.DriverJsxOpen
import Proofs.TypeScript.Parser.DriverJsxAttribute
import Proofs.TypeScript.Parser.DriverJsxChoice
import Proofs.TypeScript.Parser.DriverJsxBox
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver

open Spec.TypeScript

theorem jsx_element_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode)
    (hc : EntryContext src.spec s .jsx_element q.context ctx)
    (h : s.log.Valid) (wide : U32.max < Usize.max) (ih : Children src q.depth.val) :
    begin_jsx src s q .Element ⦃ next u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules)
        src.spec (q.depth.val + 1) .jsx_element ctx q.pos.val)) next u ⦄ := by
  rw [Full.run_incremental_jsx_element _ rfl]
  cases mode : s.mode
  · have ts : ctx.mode = .ts := hm.trans (congrArg specMode mode)
    have back : { s with mode := .Ts } = s := by rw [← mode]
    simp [begin_jsx, mode, ts, failed, back]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  have tsx : ctx.mode = .tsx := hm.trans (congrArg specMode mode)
  have back : { s with mode := .Tsx } = s := by rw [← mode]
  simp [begin_jsx, mode, back, tsx]
  apply WP.spec_bind (jsx_pair.element_spec src s q ctx false hm hc h wide ih)
  intro k good
  rw [WP.spec_ok]
  exact Delivers.tagged _ _ _ good

theorem jsx_fragment_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode)
    (hc : EntryContext src.spec s .jsx_fragment q.context ctx)
    (h : s.log.Valid) (wide : U32.max < Usize.max) (ih : Children src q.depth.val) :
    begin_jsx src s q .Fragment ⦃ next u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules)
        src.spec (q.depth.val + 1) .jsx_fragment ctx q.pos.val)) next u ⦄ := by
  rw [Full.run_incremental_jsx_fragment _ rfl]
  cases mode : s.mode
  · have ts : ctx.mode = .ts := hm.trans (congrArg specMode mode)
    have back : { s with mode := .Ts } = s := by rw [← mode]
    simp [begin_jsx, mode, ts, failed, back]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  have tsx : ctx.mode = .tsx := hm.trans (congrArg specMode mode)
  have back : { s with mode := .Tsx } = s := by rw [← mode]
  simp [begin_jsx, mode, back, tsx]
  apply WP.spec_bind (jsx_pair.fragment_spec src s q ctx hm hc h wide ih)
  intro k good
  rw [WP.spec_ok]
  exact Delivers.tagged _ _ _ good

theorem jsx_opening_element_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode)
    (hc : EntryContext src.spec s .jsx_opening_element q.context ctx)
    (h : s.log.Valid) (wide : U32.max < Usize.max) (ih : Children src q.depth.val) :
    begin_jsx src s q .Opening ⦃ next u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules)
        src.spec (q.depth.val + 1) .jsx_opening_element ctx q.pos.val)) next u ⦄ := by
  rw [Full.run_incremental_jsx_opening_element _ rfl]
  cases mode : s.mode
  · have ts : ctx.mode = .ts := hm.trans (congrArg specMode mode)
    have back : { s with mode := .Ts } = s := by rw [← mode]
    simp [begin_jsx, mode, ts, failed, back]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  have tsx : ctx.mode = .tsx := hm.trans (congrArg specMode mode)
  have back : { s with mode := .Tsx } = s := by rw [← mode]
  simp [begin_jsx, mode, back, tsx]
  exact jsx_open.start_spec src s q ctx hm hc h wide ih

theorem jsx_self_closing_element_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode)
    (hc : EntryContext src.spec s .jsx_self_closing_element q.context ctx)
    (h : s.log.Valid) (wide : U32.max < Usize.max) (ih : Children src q.depth.val) :
    begin_jsx src s q .Single ⦃ next u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules)
        src.spec (q.depth.val + 1) .jsx_self_closing_element ctx q.pos.val)) next u ⦄ := by
  rw [Full.run_incremental_jsx_self_closing_element _ rfl]
  cases mode : s.mode
  · have ts : ctx.mode = .ts := hm.trans (congrArg specMode mode)
    have back : { s with mode := .Ts } = s := by rw [← mode]
    simp [begin_jsx, mode, ts, failed, back]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  have tsx : ctx.mode = .tsx := hm.trans (congrArg specMode mode)
  have back : { s with mode := .Tsx } = s := by rw [← mode]
  simp [begin_jsx, mode, back, tsx]
  apply WP.spec_bind (jsx_pair.element_spec src s q ctx true hm hc h wide ih)
  intro k good
  rw [WP.spec_ok]
  exact Delivers.tagged _ _ _ good

theorem jsx_child_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode)
    (hc : EntryContext src.spec s .jsx_child q.context ctx)
    (h : s.log.Valid) (wide : U32.max < Usize.max) (ih : Children src q.depth.val) :
    begin_jsx src s q .Child ⦃ next u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules)
        src.spec (q.depth.val + 1) .jsx_child ctx q.pos.val)) next u ⦄ := by
  rw [Full.run_incremental_jsx_child _ rfl]
  cases mode : s.mode
  · have ts : ctx.mode = .ts := hm.trans (congrArg specMode mode)
    have back : { s with mode := .Ts } = s := by rw [← mode]
    simp [begin_jsx, mode, ts, failed, back]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  have tsx : ctx.mode = .tsx := hm.trans (congrArg specMode mode)
  have back : { s with mode := .Tsx } = s := by rw [← mode]
  simp [begin_jsx, mode, back, tsx]
  exact jsx_choice.child_spec src s q ctx hm hc h wide ih

theorem jsx_children_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode)
    (hc : EntryContext src.spec s .jsx_children q.context ctx)
    (h : s.log.Valid) (wide : U32.max < Usize.max) (ih : Children src q.depth.val) :
    begin_jsx src s q .Children ⦃ next u => Delivers src (q.depth.val + 1)
      (relatedPost (dispatch.ItemsValue src.spec) s (Full.Read.run (Full.incremental Full.driverRules)
        src.spec (q.depth.val + 1) .jsx_children ctx q.pos.val)) next u ⦄ := by
  rw [Full.run_incremental_jsx_children _ rfl]
  cases mode : s.mode
  · have ts : ctx.mode = .ts := hm.trans (congrArg specMode mode)
    have back : { s with mode := .Ts } = s := by rw [← mode]
    simp [begin_jsx, mode, ts, failed, back]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  have tsx : ctx.mode = .tsx := hm.trans (congrArg specMode mode)
  have back : { s with mode := .Tsx } = s := by rw [← mode]
  simp [begin_jsx, mode, back, tsx]
  apply WP.spec_mono (jsx_list.start_spec src s q ctx false hm tsx hc h wide ih)
  rintro ⟨step, t⟩ go
  exact Delivers.tagged _ _ _ go

theorem jsx_attribute_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode)
    (hc : EntryContext src.spec s .jsx_attribute q.context ctx)
    (h : s.log.Valid) (wide : U32.max < Usize.max) (ih : Children src q.depth.val) :
    begin_jsx src s q .Attribute ⦃ next u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules)
        src.spec (q.depth.val + 1) .jsx_attribute ctx q.pos.val)) next u ⦄ := by
  rw [Full.run_incremental_jsx_attribute _ rfl]
  cases mode : s.mode
  · have ts : ctx.mode = .ts := hm.trans (congrArg specMode mode)
    have back : { s with mode := .Ts } = s := by rw [← mode]
    simp [begin_jsx, mode, ts, failed, back]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  have tsx : ctx.mode = .tsx := hm.trans (congrArg specMode mode)
  have back : { s with mode := .Tsx } = s := by rw [← mode]
  simp [begin_jsx, mode, back, tsx]
  rw [trace.Trace.checkpoint, Std.bind_ok, WP.spec_ok]
  exact jsx_attribute.start_spec src s q ctx hm hc h wide ih

theorem jsx_attributes_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode)
    (hc : EntryContext src.spec s .jsx_attributes q.context ctx)
    (h : s.log.Valid) (wide : U32.max < Usize.max) (ih : Children src q.depth.val) :
    begin_jsx src s q .Attributes ⦃ next u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules)
        src.spec (q.depth.val + 1) .jsx_attributes ctx q.pos.val)) next u ⦄ := by
  rw [Full.run_incremental_jsx_attributes _ rfl]
  cases mode : s.mode
  · have ts : ctx.mode = .ts := hm.trans (congrArg specMode mode)
    have back : { s with mode := .Ts } = s := by rw [← mode]
    simp [begin_jsx, mode, ts, failed, back]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  have tsx : ctx.mode = .tsx := hm.trans (congrArg specMode mode)
  have back : { s with mode := .Tsx } = s := by rw [← mode]
  simp [begin_jsx, mode, back, tsx]
  apply WP.spec_mono (jsx_list.start_spec src s q ctx true hm tsx hc h wide ih)
  rintro ⟨step, t⟩ go
  exact Delivers.tagged _ _ _ go

theorem jsx_attribute_value_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode)
    (hc : EntryContext src.spec s .jsx_attribute_value q.context ctx)
    (h : s.log.Valid) (wide : U32.max < Usize.max) (ih : Children src q.depth.val) :
    begin_jsx src s q .Value ⦃ next u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules)
        src.spec (q.depth.val + 1) .jsx_attribute_value ctx q.pos.val)) next u ⦄ := by
  rw [Full.run_incremental_jsx_attribute_value _ rfl]
  cases mode : s.mode
  · have ts : ctx.mode = .ts := hm.trans (congrArg specMode mode)
    have back : { s with mode := .Ts } = s := by rw [← mode]
    simp [begin_jsx, mode, ts, failed, back]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  have tsx : ctx.mode = .tsx := hm.trans (congrArg specMode mode)
  have back : { s with mode := .Tsx } = s := by rw [← mode]
  simp [begin_jsx, mode, back, tsx]
  exact jsx_choice.value_spec src s q ctx hm hc h wide ih

theorem jsx_expression_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode)
    (hc : EntryContext src.spec s .jsx_expression q.context ctx)
    (h : s.log.Valid) (wide : U32.max < Usize.max) (ih : Children src q.depth.val) :
    begin_jsx src s q .Expression ⦃ next u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules)
        src.spec (q.depth.val + 1) .jsx_expression ctx q.pos.val)) next u ⦄ := by
  rw [Full.run_incremental_jsx_expression _ rfl]
  cases mode : s.mode
  · have ts : ctx.mode = .ts := hm.trans (congrArg specMode mode)
    have back : { s with mode := .Ts } = s := by rw [← mode]
    simp [begin_jsx, mode, ts, failed, back]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  have tsx : ctx.mode = .tsx := hm.trans (congrArg specMode mode)
  have back : { s with mode := .Tsx } = s := by rw [← mode]
  simp [begin_jsx, mode, back, tsx]
  apply WP.spec_mono (jsx_box.start_spec src s q .Container ctx hm hc h wide ih)
  rintro ⟨step, t⟩ go
  exact Delivers.tagged _ _ _ go

theorem jsx_spread_attribute_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode)
    (hc : EntryContext src.spec s .jsx_spread_attribute q.context ctx)
    (h : s.log.Valid) (wide : U32.max < Usize.max) (ih : Children src q.depth.val) :
    begin_jsx src s q .SpreadAttribute ⦃ next u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules)
        src.spec (q.depth.val + 1) .jsx_spread_attribute ctx q.pos.val)) next u ⦄ := by
  rw [Full.run_incremental_jsx_spread_attribute _ rfl]
  cases mode : s.mode
  · have ts : ctx.mode = .ts := hm.trans (congrArg specMode mode)
    have back : { s with mode := .Ts } = s := by rw [← mode]
    simp [begin_jsx, mode, ts, failed, back]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  have tsx : ctx.mode = .tsx := hm.trans (congrArg specMode mode)
  have back : { s with mode := .Tsx } = s := by rw [← mode]
  simp [begin_jsx, mode, back, tsx]
  apply WP.spec_mono (jsx_box.start_spec src s q .Attribute ctx hm hc h wide ih)
  rintro ⟨step, t⟩ go
  exact Delivers.tagged _ _ _ go

theorem jsx_spread_child_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode)
    (hc : EntryContext src.spec s .jsx_spread_child q.context ctx)
    (h : s.log.Valid) (wide : U32.max < Usize.max) (ih : Children src q.depth.val) :
    begin_jsx src s q .SpreadChild ⦃ next u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules)
        src.spec (q.depth.val + 1) .jsx_spread_child ctx q.pos.val)) next u ⦄ := by
  rw [Full.run_incremental_jsx_spread_child _ rfl]
  cases mode : s.mode
  · have ts : ctx.mode = .ts := hm.trans (congrArg specMode mode)
    have back : { s with mode := .Ts } = s := by rw [← mode]
    simp [begin_jsx, mode, ts, failed, back]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  have tsx : ctx.mode = .tsx := hm.trans (congrArg specMode mode)
  have back : { s with mode := .Tsx } = s := by rw [← mode]
  simp [begin_jsx, mode, back, tsx]
  apply WP.spec_mono (jsx_box.start_spec src s q .Child ctx hm hc h wide ih)
  rintro ⟨step, t⟩ go
  exact Delivers.tagged _ _ _ go

end seedbed_typescript.parser.driver
