import Proofs.TypeScript.Parser.DriverScan
import Proofs.TypeScript.Parser.DriverPublish
import Spec.TypeScript.Full.AssignmentOperator
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.binary

open Spec.TypeScript

variable {src : Source} {s : full.Parser}

theorem record_operator_spec {src : Full.Read.Input} (ctx : Initial.Context) (op : Full.BinaryOp)
    {pos : Nat} {x : token.Token} (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (scan : Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok (specToken x))
    (kind : specTokenKind x.kind = op.token) :
    primary.record s (full.project ctx) x (.Operator x.kind) ⦃ r out =>
      full.NodePost src s r out
        (.hit (op.node ctx (specSpan x.span)) x.span.stop.val ⟨[specToken x], []⟩) ⦄ := by
  have found : Full.BinaryOp.all.find? (fun y => specTokenKind x.kind == y.token) = some op :=
    (Full.findToken_some Full.BinaryOp.distinct.1).mpr ⟨Full.BinaryOp.complete _, kind⟩
  refine primary.record_spec (v := op.node ctx (specSpan x.span)) h h32 ?_ rfl
  rw [full.decodeNode, ite_eq_left (reader.scanned_bounds (x := x) scan)]
  simp only [found]
  rfl

theorem push_binary_spec (ctx : Initial.Context) {l o r : full.Parsed} {a b c : Full.Node}
    {i j k : Nat} (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (left : full.NodeRel src s l a i) (operator : full.NodeRel src s o b j)
    (right : full.NodeRel src s r c k) (lo : l.span.start.val ≤ k) :
    full.Parser.push s ⟨⟨l.span.start, r.span.stop⟩, full.project ctx,
      .BinaryExpression l.id o.id r.id⟩ ⦃ result out =>
      full.Extends s out ∧ out.log = s.log ∧
        ((result = .Err .TooLarge ∧ U32.max < out.nodes.val.length) ∨
          ∃ item, result = .Ok item ∧
            full.NodeRel src out item (Full.Node.binaryWithToken ctx a b c) k) ⦄ := by
  obtain ⟨_, ls, lm⟩ := left
  obtain ⟨_, _, om⟩ := operator
  obtain ⟨rfl, rs, rm⟩ := right
  have hi := rm.bounds.2
  rw [rs] at hi
  have bounds : l.span.start.val ≤ r.span.stop.val ∧ r.span.stop.val ≤ src.length := ⟨lo, hi⟩
  refine driver.push_spec h h32 ?_ ?_
  · unfold full.Means at lm om rm
    rw [full.decodeNode, ite_eq_left bounds]
    simp only [lm, om, rm, Full.Node.binaryWithToken, ls, rs]
    rfl
  · rw [Full.Node.binaryWithToken, ls, rs]
    rfl

end seedbed_typescript.parser.driver.binary
