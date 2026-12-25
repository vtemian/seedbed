import Proofs.TypeScript.Parser.DriverCut
import Proofs.TypeScript.Parser.DriverTuplePrefix
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.tuple_label

open Spec.TypeScript

theorem element_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    element src s q ⦃ next => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .tuple_element ctx q.pos.val)) next s ⦄ := by
  rw [Full.run_incremental_tuple_element _ rfl, Full.tupleElementReply, element]
  step with read_spec src s.mode ctx q.pos true hm as ⟨r, hr⟩
  cases r with
  | Err err =>
    have miss : ∃ why, Full.readTupleLabel src.spec ctx q.pos.val true =
        .error why := by
      cases err <;> first | exact ⟨_, hr⟩ | exact False.elim hr
    obtain ⟨_, eq⟩ := miss
    rw [eq, WP.spec_ok]
    exact Delivers.forward (ih s q (.Node .TupleElementType) ctx rfl hm hc h)
  | Ok l =>
    simp only [trace.Trace.checkpoint, Std.bind_ok, hr.1, WP.spec_ok]
    refine Delivers.tagged _ _ _ ?_
    exact Delivers.cut_here h (ih s q (.Node .NamedTupleMember) ctx rfl hm hc h)

private theorem active_eq (d : Usize) : (d != 0#usize) = decide (d.val ≠ 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, decide_eq_true_iff]
  constructor <;> intro <;> scalar_tac

private theorem question_lower {src : Full.Read.Input} {ctx : Initial.Context}
    {dots : Option Token} {ident : Token} {label : Full.TupleLabel}
    (hit : Full.tupleQuestion src ctx dots ident = .ok label) :
    ident.span.stop ≤ label.colon.span.stop := by
  rw [Full.tupleQuestion] at hit
  cases hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes ident.span.stop .normal with
  | error => rw [hs] at hit; cases hit
  | ok t =>
    rw [hs] at hit
    have le := (reader.scan_valid hs).1.1.bounds.1
    by_cases q : t.kind = .question
    · simp only [ite_eq_left q, Full.tupleColon] at hit
      cases hc : Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
      | error => rw [hc] at hit; cases hit
      | ok x =>
        simp only [hc] at hit
        split at hit
        · cases hit
          exact le.trans (reader.scan_valid hc).1.1.bounds.1
        · contradiction
    simp only [ite_eq_right q] at hit
    split at hit
    · cases hit
      exact le
    · contradiction

private theorem label_lower {src : Full.Read.Input} {ctx : Initial.Context} {pos : Nat}
    {dots : Option Token} {label : Full.TupleLabel}
    (hit : Full.tupleLabelAt src ctx pos dots = .ok label) : pos ≤ label.colon.span.stop := by
  rw [Full.tupleLabelAt] at hit
  cases hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rw [hs] at hit; cases hit
  | ok x =>
    simp only [hs] at hit
    split at hit
    · exact (reader.scan_valid hs).1.1.bounds.1.trans (question_lower hit)
    · contradiction

private theorem read_lower {src : Full.Read.Input} {ctx : Initial.Context} {pos : Nat}
    {active : Bool} {label : Full.TupleLabel}
    (hit : Full.readTupleLabel src ctx pos active = .ok label) : pos ≤ label.colon.span.stop := by
  rw [Full.readTupleLabel] at hit
  cases hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rw [hs] at hit; cases hit
  | ok x =>
    simp only [hs] at hit
    split at hit
    · split at hit
      · exact (reader.scan_valid hs).1.1.bounds.1.trans (label_lower hit)
      · exact label_lower hit
    · contradiction

theorem named_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    named src s q ⦃ next t => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .named_tuple_member ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_named_tuple_member _ rfl, Full.namedTupleReply, named, active_eq]
  step with read_spec src s.mode ctx q.pos (decide (q.depth.val ≠ 0)) hm as ⟨r, hr⟩
  cases r with
  | Err err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    refine ⟨.refl h, ?_⟩
    cases err <;> simp only [LabelResult] at hr <;> rw [hr]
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
    apply WP.spec_mono result
    rintro ⟨next, u⟩ started
    exact started.weaken_cursor (read_lower hr.1)

end seedbed_typescript.parser.driver.tuple_label
