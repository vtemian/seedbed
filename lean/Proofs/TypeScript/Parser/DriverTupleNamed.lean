import Proofs.TypeScript.Parser.DriverCut
import Proofs.TypeScript.Parser.DriverTuplePrefix
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.tuple_label

open Spec.TypeScript

theorem element_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    element src s q ⦃ next => Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .tuple_element ctx q.pos.val)) next s ⦄ := by
  rw [Full.run_incremental_tuple_element _ rfl, Full.tupleElementReply, element]
  step with read_spec src s.mode ctx q.pos true hm as ⟨r, hr⟩
  cases r with
  | Err err =>
    have miss : ∃ why, Full.readTupleLabel (specSource src) ctx q.pos.val true =
        .error why := by
      cases err <;> first | exact ⟨_, hr⟩ | exact False.elim hr
    obtain ⟨_, eq⟩ := miss
    rw [eq, WP.spec_ok]
    exact Delivers.forward (ih s q (.Node .TupleElementType) ctx rfl hm hc h)
  | Ok l =>
    simp only [trace.Trace.checkpoint, Std.bind_ok, hr.1, WP.spec_ok]
    apply Delivers.tagged
    exact Delivers.cut_here h (ih s q (.Node .NamedTupleMember) ctx rfl hm hc h)

private theorem active_eq (d : Usize) : (d != 0#usize) = decide (d.val ≠ 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, decide_eq_true_iff]
  constructor <;> intro <;> scalar_tac

theorem named_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    named src s q ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .named_tuple_member ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_named_tuple_member _ rfl, Full.namedTupleReply, named, active_eq]
  step with read_spec src s.mode ctx q.pos (decide (q.depth.val ≠ 0)) hm as ⟨r, hr⟩
  cases r with
  | Err err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    refine ⟨.refl h, ?_⟩
    cases err <;> simp only [LabelResult] at hr <;> first | contradiction | rw [hr]
    case Miss => exact ⟨rfl, rfl⟩
    all_goals rfl
  | Ok l =>
    rw [hr.1]
    step with prefix_spec src s q ctx l hr.2 hm hc h h32 ih as ⟨r, t, hp⟩
    rcases hp with ⟨rfl, ext, size⟩ | ⟨head, rfl, inner, rule, ready⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨ext, size⟩
    have result := ready.operand_spec
    simp only [tuple.read, inner, rule] at result
    exact result

end seedbed_typescript.parser.driver.tuple_label
