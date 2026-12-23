import Proofs.TypeScript.Parser.DriverCompoundClose
import Proofs.TypeScript.Parser.DriverCut
import Proofs.TypeScript.Parser.DriverList
import Proofs.TypeScript.Parser.DriverTypeAhead
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.compound

open Spec.TypeScript

private theorem element_spec (src : Slice U8) (s t : full.Parser) (head : list.Head)
    (ctx : Initial.Context) (first : Initial.Derivation) (depth : Nat)
    (h : s.log.Valid) (ih : Children src depth) (hm : ctx.mode = specMode t.mode)
    (hc : head.context = full.project ctx) (hd : head.depth.val = depth)
    (saved : head.saved = s.log.live) (ext : full.Extends s t)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    Delivers src (depth + 1) (nodePost src s
      (Initial.prependReply first (.fail (Full.tuplePending depth))))
      (.Call (.Node .TupleElement) ⟨head.items.span.stop, head.depth, head.context⟩
        (.Cut head.saved head.items.span.stop)) t := by
  let q : full.Request := ⟨head.items.span.stop, head.depth, head.context⟩
  have blocked : Initial.cutReply head.items.span.stop.val (Initial.run
      (Full.incremental Full.driverRules) (specSource src) head.depth.val .tuple_element ctx
        head.items.span.stop.val) = .fail (Full.tuplePending depth) := by
    rw [Full.tuplePending_run rfl, hd]
    cases depth <;> rfl
  rw [← blocked, saved, ← hd]
  exact Delivers.cut first h ext ht (ih t q (.Node .TupleElement) ctx hd hm hc ext.2.1)

theorem tuple_spec (src : Slice U8) (s t : full.Parser) (head : list.Head) (ctx : Initial.Context)
    (items : Initial.Items Full.Node) (first : Initial.Derivation) (depth fuel : Nat)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src depth)
    (hm : ctx.mode = specMode s.mode) (hc : head.context = full.project ctx)
    (hd : head.depth.val = depth) (saved : head.saved = s.log.live) (ext : full.Extends s t)
    (valid : head.Valid (specSource src) t items)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (bound : (specSource src).length - items.span.stop < fuel) :
    tuple src t head ⦃ next u => Delivers src (depth + 1) (nodePost src s
      (Initial.prependReply first (Full.tupleTail (specSource src) ctx depth
        head.start.val items fuel))) next u ⦄ := by
  induction fuel generalizing t head items first with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel recur =>
    have mode := hm.trans (congrArg specMode ext.1.symm)
    have cursor : items.span.stop = head.items.span.stop.val := congrArg Span.stop valid.rel.span
    rw [cursor] at bound
    rw [tuple, tuple_loop, Full.tupleTail_succ, Full.tupleSlot, cursor]
    apply WP.spec_bind (scanner.scan_correct src head.items.span.stop .Normal t.mode)
    intro item hs
    simp only [specGoal, ← mode] at hs
    rw [← hs]
    cases item with
    | Err e =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨ext, rfl⟩
    | Ok x =>
      have scan : Initial.scan (specSource src) head.items.span.stop.val .normal ctx.mode =
          .ok (specToken x) := hs.symm
      simp only [specScan, kind_ne, Std.bind_ok,
        show (specToken x).kind = specTokenKind x.kind by rfl,
        show specTokenKind .Comma = .comma by rfl]
      by_cases hk : specTokenKind x.kind = .comma
      case neg =>
        simp only [ite_eq_right hk, ↓reduceIte]
        have look := type_ahead.ahead_spec src t.mode ctx x mode (Initial.scan_valid scan).1.1.bounds.2
        rw [← hc] at look
        apply WP.spec_bind look
        rintro ahead rfl
        cases Full.typeAheadAt (specSource src) ctx (specToken x) with
        | true =>
          simp only [↓reduceIte, WP.spec_ok]
          exact element_spec src s t head ctx first depth h ih mode hc hd saved ext ht
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply WP.spec_mono (close_spec src t .Tuple head.context head.start head.items ctx mode hc
            ext.2.1 h32 (valid.lo.trans valid.rel.bounds.1) valid.rel)
          rintro ⟨next, u⟩ ⟨result, rfl, closed⟩
          apply Delivers.done
          exact dispatch.StagePost.prepend ext ht Full.compoundClose_committed
            Full.compoundClose_settled closed
      have probe : head.context.type_probe = ctx.flags.typeProbe := by rw [hc]; rfl
      simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte, probe]
      cases ctx.flags.typeProbe with
      | false =>
        simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨ext, rfl⟩
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Full.prependReply_append]
        have advance := Initial.scan_progress scan (by
          change specTokenKind x.kind ≠ .eof
          rw [hk]
          decide)
        have remaining := Nat.lt_of_lt_of_le
          (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le advance.1 advance.2) advance.1)
          (Nat.le_of_lt_succ bound)
        let pos := head.items.span.stop
        let hole : full.Node := ⟨⟨pos, pos⟩, head.context, .MissingTypeReference⟩
        have decode : full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val)
            hole = some (Full.Node.missingType ctx pos.val) := by
          rw [full.decodeNode, ite_eq_left (And.intro (Nat.le_refl _) valid.rel.bounds.2)]
          simp only [hole, hc]
          rfl
        apply WP.spec_bind (driver.push_spec ext.2.1 h32 decode rfl)
        rintro ⟨r, u⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨v, rfl, rel⟩)⟩
        · simp only [failed, Std.bind_ok, WP.spec_ok]
          exact Delivers.done ⟨ext.trans more, Or.inl size⟩
        step with trace.Trace.trace_push_spec u.log x more.2.1 as ⟨r, log, hp⟩
        rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, added⟩
        · simp only [failed, Std.bind_ok, WP.spec_ok]
          exact Delivers.done ⟨ext.trans more,
            Or.inr (hmax ▸ (show u.log.live.val ≤ u.log.slots.val.length from more.2.1))⟩
        let w := { u with log }
        have logged : full.Extends u w := full.Extends.append_log hv added
        step with list.append_spec src w head v x.span.stop true (valid.grow (more.trans logged))
          (value := Full.Node.missingType ctx pos.val) rel.2.2 advance.1 advance.2
          as ⟨after, saved', start', depth', context', _, ok⟩
        rw [← start']
        exact recur w after _ (first.append {tokens := [specToken x]}) (context'.trans hc)
          ((congrArg UScalar.val depth').trans hd) (saved'.trans saved) (ext.trans (more.trans logged))
          ok (by simp [w, added, same, ht, Initial.Derivation.append]) remaining

end seedbed_typescript.parser.driver.compound
