import Proofs.TypeScript.Parser.DriverCursorRead

namespace seedbed_typescript.parser.driver.cursor

open Spec.TypeScript

variable {src : Source} {pos start stop : Nat} {s t : full.Parser} {v value : Full.Node}
    {item : Read} {node : full.Parsed}

theorem Read.Valid.normalized (h : item.Valid src pos s v stop) :
    item.Valid src pos s v item.stop.val :=
  ⟨rfl, h.node_rel, h.lo, h.gap, h.bound⟩

theorem Read.Valid.replace (h : item.Valid src pos s v stop)
    (lo : start ≤ pos) (rel : full.NodeRel src t node value item.node.span.stop.val) :
    Read.Valid src start t ⟨node, item.stop⟩ value stop :=
  ⟨h.end_eq, ⟨rfl, rel.2⟩, (lo.trans h.lo).trans rel.1.le, rel.1.ge.trans h.gap, h.bound⟩

theorem Read.Valid.start_le (h : item.Valid src pos s v stop) :
    item.node.span.start.val ≤ item.stop.val := by
  have bound := h.node_rel.2.2.bounds.1
  rw [h.node_rel.2.1] at bound
  exact bound.trans h.gap

end seedbed_typescript.parser.driver.cursor
