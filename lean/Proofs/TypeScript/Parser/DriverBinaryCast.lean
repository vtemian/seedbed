import Proofs.TypeScript.Parser.DriverBinaryAfter
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.binary

open Spec.TypeScript

def encodeAssertion : Full.Assertion → Assertion
  | .asType => .As
  | .satisfies => .Satisfies

private def assertionNode (kind : Full.Assertion) (left value : full.NodeId) : full.Kind :=
  match kind with
  | .asType => .AsExpression left value
  | .satisfies => .SatisfiesExpression left value

private theorem cast_eq (src : reader.Input) [src.Fresh] (s : full.Parser) (head : Head) (left : full.Parsed)
    (kind : Full.Assertion) (pos : Usize) (x : dispatch.Value) (p : cursor.Read)
    (unpacked : cursor.unpack x = ok (some p)) :
    binary.cast src s ⟨head, left, encodeAssertion kind, pos⟩ (.Ok x) = (do
      let (r, u) ← full.Parser.push s ⟨⟨left.span.start, p.node.span.stop⟩, head.context,
        assertionNode kind left.id p.node.id⟩
      match r with
      | .Ok node => after_type src u head ⟨node, p.stop⟩
      | .Err e =>
        let next ← failed e
        ok (next, u)) := by
  cases kind <;> simp only [binary.cast, unpacked, encodeAssertion, Std.bind_ok, assertionNode] <;> congr 1

private theorem push_assertion_spec {src : Source} {s : full.Parser}
    (ctx : Initial.Context) (kind : Full.Assertion) {left p : full.Parsed} {a ty : Full.Node}
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (rel : full.NodeRel src s left a left.span.stop.val)
    (rhs : full.NodeRel src s p ty p.span.stop.val) (lo : left.span.start.val ≤ p.span.stop.val) :
    full.Parser.push s ⟨⟨left.span.start, p.span.stop⟩, full.project ctx,
      assertionNode kind left.id p.id⟩ ⦃ r out =>
      full.Extends s out ∧ out.log = s.log ∧
        ((r = .Err .TooLarge ∧ U32.max < out.nodes.val.length) ∨
          ∃ node, r = .Ok node ∧
            full.NodeRel src out node (kind.build ctx a ty) p.span.stop.val) ⦄ := by
  obtain ⟨_, ls, lm⟩ := rel
  obtain ⟨_, rs, rm⟩ := rhs
  have hi := rm.bounds.2
  rw [rs] at hi
  have bounds : left.span.start.val ≤ p.span.stop.val ∧ p.span.stop.val ≤ src.length := ⟨lo, hi⟩
  refine driver.push_spec h h32 ?_ ?_
  · unfold full.Means at lm rm
    rw [full.decodeNode, ite_eq_left bounds]
    cases kind <;> simp only [assertionNode, lm, rm, Full.Assertion.build, ls, rs] <;> rfl
  · cases kind <;> rw [Full.Assertion.build, ls, rs] <;> rfl

theorem cast_hit (src : reader.Input) [src.Fresh] (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (left : full.Parsed) (a : Full.Node) (kind : Full.Assertion) (pos : Usize)
    (x : dispatch.Value) (p : cursor.Read) (ty : Full.Node) (trace : Initial.Derivation)
    (start depth outer : Nat) (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src depth)
    (hm : ctx.mode = specMode s.mode) (hc : head.context = full.project ctx)
    (hd : head.depth.val = depth) (saved : head.saved = s.log.live)
    (ext : full.Extends s t) (rel : full.NodeRel src.spec t left a left.span.stop.val)
    (unpacked : cursor.unpack x = ok (some p))
    (rhs : p.Valid src.spec pos.val t ty p.stop.val)
    (lo : left.span.start.val ≤ p.node.span.stop.val) (root : start ≤ pos.val)
    (ht : seedbed_typescript.trace.view t.log.entries = seedbed_typescript.trace.view s.log.entries ++ trace.observed)
    (main : src.spec.bytes.length - p.stop.val < outer)
    (nextTail : OuterTail src s head ctx start depth outer) :
    binary.cast src t ⟨head, left, encodeAssertion kind, pos⟩ (.Ok x) ⦃ next u =>
      Delivers src (depth + 1) (cursorPost src start s (Initial.prependReply trace
        (Full.afterTypeRest src.spec ctx
          (Full.Read.run (Full.incremental Full.driverRules) src.spec depth)
          (kind.build ctx a ty) p.stop.val (src.spec.bytes.length - p.stop.val + 1)
          (fun v q => Full.operatorRest src.spec ctx depth (head.level.ops ctx)
            (nodeRun src.spec depth head.level.operand ctx) v q outer)))) next u ⦄ := by
  rw [cast_eq _ _ _ _ _ _ _ _ unpacked, hc]
  step with push_assertion_spec ctx kind ext.2.1 h32 rel rhs.node_rel lo
    as ⟨r, out, bigger, same, built⟩
  rcases built with ⟨rfl, size⟩ | ⟨node, rfl, valid⟩
  · simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨ext.trans bigger, Or.inl size⟩
  exact after_type_spec src s out head ctx ⟨node, p.stop⟩ (kind.build ctx a ty) trace start
    depth outer (src.spec.bytes.length - p.stop.val + 1) h h32 ih hm hc hd saved
    (ext.trans bigger) (rhs.replace root valid) (by rw [same, ht]) (Nat.lt_succ_self _)
    main nextTail

end seedbed_typescript.parser.driver.binary
