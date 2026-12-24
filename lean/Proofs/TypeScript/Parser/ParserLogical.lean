import Proofs.TypeScript.Parser.ParserReader
import Spec.TypeScript.Full.ReadBounds
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.reader

open Spec.TypeScript

private theorem join_loop_spec (a : alloc.vec.Vec token.Trivia) (b : Slice token.Trivia) (i : Usize)
    (room : a.val.length + (b.val.length - i.val) ≤ Usize.max) :
    join_loop a b i ⦃ out => out.val = a.val ++ b.val.drop i.val ⦄ := by
  unfold join_loop
  dsimp only
  split
  · have hi : i.val < b.val.length := by scalar_tac
    have space := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt hi)) room
    step as ⟨x, hx⟩
    step with alloc.vec.Vec.push_spec a x space as ⟨values, eq⟩
    step as ⟨j, hj⟩
    have room' : values.val.length + (b.val.length - j.val) ≤ Usize.max := by
      rw [eq, List.length_append, List.length_singleton]
      scalar_tac
    apply WP.spec_mono (join_loop_spec values b j room')
    intro out ids
    rw [ids, List.drop_eq_getElem_cons hi, ← hx]
    simp [eq, hj]
  · rw [List.drop_eq_nil_of_le (by scalar_tac)]
    simp
termination_by b.val.length - i.val
decreasing_by scalar_decr_tac

private theorem join_spec (a : alloc.vec.Vec token.Trivia) (b : Slice token.Trivia)
    (room : a.val.length + b.val.length ≤ Usize.max) :
    join a b ⦃ out => out.val = a.val ++ b.val ⦄ := by
  unfold join
  exact join_loop_spec a b 0#usize (by simpa using room)

private theorem logical_spec (p : Packet) (h : p.logical.leading.length ≤ Usize.max) :
    logical p ⦃ t => specToken t = p.logical ⦄ := by
  rcases p with ⟨_ | pre, t⟩
  · rw [logical, WP.spec_ok]
    rfl
  have room : pre.leading.val.length + t.leading.val.length ≤ Usize.max := by
    simpa [Packet.logical, Packet.spec, Initial.Doc.Packet.logical, Initial.withAsterisk,
      specToken] using h
  unfold logical
  have deref : (alloc.vec.Vec.deref t.leading).val = t.leading.val := by simp [alloc.vec.Vec.deref]
  step with join_spec pre.leading (alloc.vec.Vec.deref t.leading) (by rw [deref]; exact room) as ⟨leading, eq⟩
  rw [deref] at eq
  rw [WP.spec_ok]
  simp [Packet.logical, Packet.spec, Initial.Doc.Packet.logical, Initial.withAsterisk,
    specToken, eq]

@[step]
theorem scan_spec (src : Input) (pos : Usize) (goal : token.Goal) (mode : token.Mode) :
    scan src pos goal mode ⦃ out =>
      specScan out = Full.Read.scan src.spec pos.val (specGoal goal) (specMode mode) ⦄ := by
  unfold scan Full.Read.scan Initial.Doc.Reader.scan
  step with Reader.read_spec ⟨mode, src.entry⟩ src.src pos goal as ⟨got, h⟩
  change _ = Initial.Doc.Reader.read ⟨specMode mode, src.spec.entry⟩
    src.spec.bytes pos.val (specGoal goal) at h
  rw [← h]
  cases got with
  | Err =>
    rw [WP.spec_ok]
    rfl
  | Ok p =>
    have bound := Initial.Doc.Reader.leading_bound (x := p.spec) h.symm
    step with logical_spec p (bound.trans src.length_bound) as ⟨t, ht⟩
    rw [WP.spec_ok]
    exact congrArg ScanResult.ok ht

theorem scan_plain_spec (src : Slice U8) (pos : Usize) (goal : token.Goal) (mode : token.Mode) :
    scan ⟨src, none⟩ pos goal mode ⦃ out =>
      specScan out = Initial.scan (specSource src) pos.val (specGoal goal) (specMode mode) ⦄ := by
  simpa only [Input.scan_plain] using scan_spec ⟨src, none⟩ pos goal mode

theorem scanned_bounds {src : Source} {pos : Nat} {g : Goal} {d : Initial.Doc.Reader}
    {x : token.Token} (hi : d.scan src pos g = .ok (specToken x)) :
    x.span.start.val ≤ x.span.stop.val ∧ x.span.stop.val ≤ src.length :=
  Initial.Doc.Reader.scanned_bounds hi

end seedbed_typescript.parser.reader
