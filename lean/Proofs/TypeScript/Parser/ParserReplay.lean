import Proofs.TypeScript.Parser.ParserTraceMove
import Proofs.TypeScript.Parser.ParserRecover
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.reader

open Spec.TypeScript

def physical (src : Slice U8) (m : token.Mode) (xs : List token.Token) : List Token :=
  (xs.map specToken).flatMap (Initial.Doc.expandToken (specSource src) (specMode m))

theorem physical_cons (src : Slice U8) (m : token.Mode) (t : token.Token)
    (xs : List token.Token) :
    physical src m (t :: xs) =
      Initial.Doc.expandToken (specSource src) (specMode m) (specToken t) ++ physical src m xs := by
  simp only [physical, List.map_cons, List.flatMap_cons]

variable {base log out : trace.Trace} {pre rest : List Token}
  {r : core.result.Result Unit error.ParseError}

theorem Committed.prepend (h : Committed log rest r out)
    (extendsLog : base.tokens <+: log.tokens)
    (seen : log.tokens.map specToken = base.tokens.map specToken ++ pre) :
    Committed base (pre ++ rest) r out := by
  obtain ⟨valid, more, done⟩ := h
  refine ⟨valid, extendsLog.trans more, ?_⟩
  rcases done with large | ⟨ok, eq⟩
  · exact .inl large
  · exact .inr ⟨ok, by rw [eq, seen, List.append_assoc]⟩

private theorem append_loop_spec (src : Slice U8) (m : token.Mode) (s : trace.Trace)
    (tail : alloc.vec.Vec token.Token) (i : Usize) (h : s.Valid) :
    append_tail_loop src m s tail i ⦃ r t =>
      Committed s (physical src m (tail.val.drop i.val)) r t ⦄ := by
  unfold append_tail_loop
  dsimp only
  split
  · have hi : i.val < tail.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons hi, physical_cons]
    step as ⟨x, back, eq, restore⟩
    step with trace.take_token_spec x as ⟨item, blank, same⟩
    rw [same, eq]
    apply WP.spec_bind (append_item_spec src m s tail.val[i.val] h)
    rintro ⟨reply, stage⟩ ⟨valid, more, (⟨rfl, size⟩ | ⟨rfl, seen⟩)⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨valid, more, Or.inl ⟨rfl, size⟩⟩
    step as ⟨cf, hcf⟩
    subst cf
    step as ⟨j, hj⟩
    apply WP.spec_mono (append_loop_spec src m stage (back blank) j valid)
    rintro ⟨reply, out⟩ post
    rw [restore, alloc.vec.Vec.set_val_eq, hj, trace.after_set] at post
    exact post.prepend more seen
  · rw [WP.spec_ok, List.drop_eq_nil_of_le (by scalar_tac)]
    exact ⟨h, by simp, Or.inr ⟨rfl, by simp [physical]⟩⟩
termination_by tail.val.length - i.val
decreasing_by simp only [restore, alloc.vec.Vec.set_val_eq, List.length_set]; scalar_decr_tac

theorem append_tail_spec (src : Slice U8) (m : token.Mode) (s : trace.Trace)
    (tail : alloc.vec.Vec token.Token) (h : s.Valid) :
    append_tail src m s tail ⦃ r t => Committed s (physical src m tail.val) r t ⦄ :=
  append_loop_spec src m s tail 0#usize h

end seedbed_typescript.parser.reader
