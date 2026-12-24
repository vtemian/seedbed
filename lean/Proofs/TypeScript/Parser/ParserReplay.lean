import Proofs.TypeScript.Parser.ParserTraceMove
import Proofs.TypeScript.Parser.ParserRecover
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.reader

open Spec.TypeScript

variable {base log out : trace.Trace} {pre rest : Full.HintReport}
  {r : core.result.Result Unit error.ParseError}

theorem Committed.prepend (h : Committed log rest r out)
    (extendsLog : base.entries <+: log.entries)
    (seen : log.observed = base.observed ++ pre) :
    Committed base (pre ++ rest) r out := by
  obtain ⟨valid, more, done⟩ := h
  refine ⟨valid, extendsLog.trans more, ?_⟩
  rcases done with large | ⟨ok, eq⟩
  · exact .inl large
  · exact .inr ⟨ok, by rw [eq, seen, trace.View.assoc]⟩

private theorem append_loop_spec (src : Slice U8) (m : token.Mode) (s : trace.Trace)
    (tail : alloc.vec.Vec trace.Slot) (i : Usize) (h : s.Valid)
    (stable : trace.Replays (specSource src) (specMode m) (tail.val.drop i.val)) :
    append_tail_loop src m s tail i ⦃ r t =>
      Committed s (trace.physical (specSource src) (specMode m) (tail.val.drop i.val)) r t ⦄ := by
  unfold append_tail_loop
  dsimp only
  split
  · have hi : i.val < tail.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons hi] at stable
    obtain ⟨openSlot, preserved⟩ := stable _ (List.mem_cons_self ..)
    have rest : trace.Replays (specSource src) (specMode m) (tail.val.drop (i.val + 1)) :=
      fun x hx => stable x (List.mem_cons_of_mem _ hx)
    rw [List.drop_eq_getElem_cons hi, trace.physical_cons]
    step as ⟨x, back, eq, restore⟩
    step with trace.take_slot_spec x as ⟨item, blank, same⟩
    rw [same, eq]
    apply WP.spec_bind (append_item_spec src m s tail.val[i.val] h openSlot preserved)
    rintro ⟨reply, stage⟩ ⟨valid, more, (⟨rfl, size⟩ | ⟨rfl, seen⟩)⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨valid, more, Or.inl ⟨rfl, size⟩⟩
    step as ⟨cf, hcf⟩
    subst cf
    step as ⟨j, hj⟩
    apply WP.spec_mono (append_loop_spec src m stage (back blank) j valid (by
      rw [restore, alloc.vec.Vec.set_val_eq, hj, trace.after_set]; exact rest))
    rintro ⟨reply, out⟩ post
    rw [restore, alloc.vec.Vec.set_val_eq, hj, trace.after_set] at post
    exact post.prepend more seen
  · rw [WP.spec_ok, List.drop_eq_nil_of_le (by scalar_tac)]
    exact ⟨h, by simp, Or.inr ⟨rfl, by simp [trace.physical_empty]⟩⟩
termination_by tail.val.length - i.val
decreasing_by simp only [restore, alloc.vec.Vec.set_val_eq, List.length_set]; scalar_decr_tac

theorem append_tail_spec (src : Slice U8) (m : token.Mode) (s : trace.Trace)
    (tail : alloc.vec.Vec trace.Slot) (h : s.Valid)
    (stable : trace.Replays (specSource src) (specMode m) tail.val) :
    append_tail src m s tail ⦃ r t => Committed s (trace.physical (specSource src) (specMode m) tail.val) r t ⦄ :=
  append_loop_spec src m s tail 0#usize h (by simpa using stable)

end seedbed_typescript.parser.reader
