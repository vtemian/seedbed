import Proofs.TypeScript.Parser.FullSignalRows
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_module

open Spec.TypeScript
open Spec.TypeScript.Full.FileSignal hiding Flow Row Tag inspect select

private theorem scan_steps (sound : InspectSpec) (total : InspectTotal)
    (src : Slice U8) (s : Parser) (vec : alloc.vec.Vec Stored) (i : Usize)
    (h : Ready src s.nodes.val ⟨vec⟩ i) :
    scan_loop src s.nodes vec i ⦃ rows =>
      Valid (specSource src) (decode (specSource src) s.nodes.val) ⟨rows⟩
        (decode (specSource src) s.nodes.val) ⦄ := by
  unfold scan_loop
  simp only []
  split
  · have hi : i.val < s.nodes.val.length := by scalar_tac
    have room : vec.val.length < Usize.max := by
      have size : vec.val.length = i.val := h.size
      scalar_tac
    step as ⟨n, hn⟩
    rw [hn]
    step with h.next hi sound total as ⟨row, good⟩
    obtain ⟨stored, hp, back⟩ := pack_restore row
    rw [hp, Std.bind_ok]
    step with alloc.vec.Vec.push_spec vec stored room as ⟨rows, entry⟩
    step as ⟨j, hj⟩
    exact scan_steps sound total src s rows j (h.advance hi hj entry (by rw [back]; exact good))
  · rw [WP.spec_ok]
    exact h.done (by scalar_tac)
termination_by s.nodes.val.length - i.val
decreasing_by scalar_decr_tac

theorem scan_spec (sound : InspectSpec) (total : InspectTotal) (src : Slice U8) (s : Parser) :
    scan src s ⦃ t => Valid (specSource src) (decode (specSource src) s.nodes.val) t
      (decode (specSource src) s.nodes.val) ⦄ := by
  unfold scan alloc.vec.Vec.with_capacity
  apply WP.spec_bind (scan_steps sound total src s (alloc.vec.Vec.new Stored) 0#usize
    (Ready.initial src s.nodes.val))
  intro rows valid
  rw [WP.spec_ok]
  exact valid

end seedbed_typescript.parser.full.file_module
