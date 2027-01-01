import Proofs.TypeScript.Parser.ParserReader
import Spec.TypeScript.Full.ReadBounds
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.reader

open Spec.TypeScript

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
  simp [Packet.logical, Packet.spec, Initial.Doc.Packet.logical, Initial.withAsterisk,
    specToken, eq]

@[step]
theorem scan_spec (src : Input) [src.Fresh] (pos : Usize) (goal : token.Goal) (mode : token.Mode) :
    scan src pos goal mode ⦃ out =>
      specScan out = Full.Read.scan src.spec pos.val (specGoal goal) (specMode mode) ⦄ := by
  unfold scan Full.Read.scan Initial.Doc.Reader.scan
  step with Reader.read_spec ⟨mode, src.entry⟩ src pos goal as ⟨got, h⟩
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
    exact congrArg ScanResult.ok ht

theorem scan_plain_spec (src : Slice U8) (pos : Usize) (goal : token.Goal) (mode : token.Mode) :
    scan ⟨src, none, none, none⟩ pos goal mode ⦃ out =>
      specScan out = Initial.scan (specSource src) pos.val (specGoal goal) (specMode mode) ⦄ := by
  simpa only [Input.scan_plain] using scan_spec ⟨src, none, none, none⟩ pos goal mode

theorem scanned_bounds {src : Source} {pos : Nat} {g : Goal} {d : Initial.Doc.Reader}
    {x : token.Token} (hi : d.scan src pos g = .ok (specToken x)) :
    x.span.start.val ≤ x.span.stop.val ∧ x.span.stop.val ≤ src.length :=
  Initial.Doc.Reader.scanned_bounds hi

end seedbed_typescript.parser.reader
