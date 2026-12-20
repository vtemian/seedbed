import Proofs.TypeScript.Parser.BinaryForms
import Proofs.TypeScript.Parser.NodeBody

namespace seedbed_typescript.parser

open Spec.TypeScript Spec.TypeScript.Initial

theorem NodeRel.grow {src : Source} {s t : Parser} {p : Parsed} {v : Node}
    (h : NodeRel src s p v) (ha : s.arena.nodes.val <+: t.arena.nodes.val) :
    NodeRel src t p v :=
  ⟨h.1, h.2.grow ha⟩

namespace binary

theorem binary_node {src : Source} {s : Parser} {left op right : Parsed} {x y : Node}
    {tok : Token} {l : Level} (hx : NodeRel src s left x)
    (hop : NodeRel src s op (.mk tok.span l.shape)) (hy : NodeRel src s right y)
    (hlt : left.span.stop.val < right.span.stop.val) :
    decodeNode src (decode src s.arena.nodes.val) ⟨{ left.span with stop := right.span.stop },
      .BinaryExpression left.id op.id right.id⟩ = some (binaryNode l x (tok, y)) := by
  have hlo := hx.bounds.1.trans hlt.le
  have hhi := hy.bounds.2
  obtain ⟨hl, hx⟩ := hx
  obtain ⟨hr, hy⟩ := hy
  have ho := hop.2
  unfold Means at hx ho hy
  simp [decodeNode, decodeKind, hlo, hhi, hx, ho, hy, binaryNode, hl, hr, specSpan]

end binary

end seedbed_typescript.parser
