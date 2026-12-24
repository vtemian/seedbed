import Proofs.TypeScript.Parser.DriverListComma
import Proofs.TypeScript.Parser.DriverCursorRead
import Spec.TypeScript.Full.JSDocListRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsdoc_parameters

open Spec.TypeScript

abbrev trimmed (head : list.Head) (stop : Usize) : full.Items :=
  { head.items with span := ⟨head.items.span.start, stop⟩ }

structure Closing (src : Source) (s : full.Parser) (head : list.Head)
    (xs : Initial.Items Full.Node) (stop : Usize) : Prop where
  rel : full.ItemsRel src s (trimmed head stop) (Full.jsdocItems xs) stop.val
  lo : head.start.val ≤ head.items.span.start.val
  hi : stop.val ≤ head.items.span.stop.val
  bound : head.items.span.stop.val ≤ src.length

variable {src : Full.Read.Input} {s t u w : full.Parser} {head next : list.Head}
    {xs ys : Initial.Items Full.Node} {stop right : Usize} {item : cursor.Read}
    {v : Full.Node} {ctx : Initial.Context} {p q lastPos : Nat} {tr : Initial.Derivation}

theorem Closing.miss (valid : head.Valid src.bytes s xs)
    (ready : xs.values = [] ∨ xs.trailingComma = true) :
    Closing src.bytes s head xs head.items.span.stop := by
  refine ⟨?_, valid.lo, Nat.le_refl _, valid.rel.bounds.2⟩
  rw [Full.jsdocItems_initial ready]
  exact valid.rel

theorem Closing.last (valid : head.Valid src.bytes s xs)
    (child : item.Valid src.bytes head.items.span.stop.val t v p)
    (after : item.stop.val ≤ q) (hi : q ≤ src.bytes.length)
    (hit : Full.commaAfterReply src ctx xs v q = .hit ys lastPos tr)
    (comma : list.CommaRel src.bytes head u next ys lastPos)
    (done : ys.trailingComma = false) :
    Closing src.bytes u next ys item.node.span.stop := by
  obtain ⟨_, _, _, _, flag, cursor, ok⟩ := comma
  obtain ⟨span, le, _⟩ := Full.commaAfterReply_bounds hi hit
  rw [ok.rel.span, valid.rel.span] at span
  have eq : next.items.span.start.val = head.items.span.start.val := congrArg Span.start span
  have lo : next.items.span.start.val ≤ item.node.span.stop.val := by
    rw [eq]
    exact valid.rel.bounds.1.trans child.lo
  have endEq : ys.span.stop = next.items.span.stop.val := congrArg Span.stop ok.rel.span
  have top : item.node.span.stop.val ≤ next.items.span.stop.val := by
    rw [← endEq, cursor]
    exact child.gap.trans (after.trans le)
  refine ⟨?_, ok.lo, top, ok.rel.bounds.2⟩
  rw [Full.jsdocItems_after hit done, ok.rel.span, child.node_rel.2.1]
  change full.ItemsRel src.bytes u (trimmed next item.node.span.stop)
    ⟨⟨next.items.span.start.val, item.node.span.stop.val⟩, ys.values, ys.trailingComma⟩ _
  rw [← flag]
  exact ok.ids.toItems (items := trimmed next item.node.span.stop) lo (top.trans ok.rel.bounds.2)

theorem Closing.result (ready : Closing src.bytes s head xs stop)
    (ext : full.Extends s w) (le : head.items.span.stop.val ≤ right.val)
    (hi : right.val ≤ src.bytes.length) :
    full.DelimitedRel src.bytes w ⟨head.start, right⟩ (trimmed head stop)
      ⟨⟨head.start.val, right.val⟩, Full.jsdocItems xs⟩ right.val :=
  ⟨rfl, rfl, ready.lo, ready.hi.trans le, hi, ready.rel.grow ext.2.2.1⟩

end seedbed_typescript.parser.driver.jsdoc_parameters
