import Proofs.TypeScript.Parser.DriverCompoundClose
import Proofs.TypeScript.Parser.DriverListComma
import Proofs.TypeScript.Parser.DriverCursorRead
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.compound

open Spec.TypeScript

abbrev tupleChild (src : Slice U8) (ctx : Initial.Context) (depth : Nat) :=
  Initial.run (Full.incremental Full.driverRules) (specSource src) depth .tuple_element ctx

private theorem close_items (src : Slice U8) (s t : full.Parser) (head : list.Head)
    (ctx : Initial.Context) (items : Initial.Items Full.Node) (first : Initial.Derivation)
    (depth : Nat) (hm : ctx.mode = specMode t.mode) (hc : head.context = full.project ctx)
    (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (valid : head.Valid (specSource src) t items)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    close src t (.Tuple, head.context) head.start head.items ⦃ next u =>
      Delivers src (depth + 1) (nodePost src s (Initial.prependReply first
        (Full.compoundClose .tuple (specSource src) ctx head.start.val items items.span.stop)))
        next u ⦄ := by
  rw [show items.span.stop = head.items.span.stop.val from congrArg Span.stop valid.rel.span]
  apply WP.spec_mono (close_spec src t .Tuple head.context head.start head.items ctx hm hc
    ext.2.1 h32 (valid.lo.trans valid.rel.bounds.1) valid.rel)
  rintro ⟨next, u⟩ ⟨result, rfl, closed⟩
  apply Delivers.done
  exact dispatch.StagePost.prepend ext ht Full.compoundClose_committed
    Full.compoundClose_settled closed

def TupleLoop (src : Slice U8) (s : full.Parser) (ctx : Initial.Context)
    (depth fuel : Nat) : Prop :=
  ∀ (t : full.Parser) (head : list.Head) (items : Initial.Items Full.Node)
    (first : Initial.Derivation), head.context = full.project ctx → head.depth.val = depth →
    head.saved = s.log.live → full.Extends s t → head.Valid (specSource src) t items →
    t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens →
    (specSource src).length - items.span.stop < fuel →
    tuple src t head ⦃ next u => Delivers src (depth + 1) (nodePost src s
      (Initial.prependReply first (Full.tupleTail (specSource src) ctx (tupleChild src ctx depth)
        head.start.val items))) next u ⦄

theorem element_spec (src : Slice U8) (s t : full.Parser) (head : list.Head)
    (ctx : Initial.Context) (items : Initial.Items Full.Node) (first : Initial.Derivation)
    (depth fuel : Nat) (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src depth)
    (hm : ctx.mode = specMode t.mode) (hc : head.context = full.project ctx)
    (hd : head.depth.val = depth) (saved : head.saved = s.log.live) (ext : full.Extends s t)
    (valid : head.Valid (specSource src) t items)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (bound : (specSource src).length - items.span.stop < fuel + 1)
    (recur : TupleLoop src s ctx depth fuel) :
    Delivers src (depth + 1) (nodePost src s (Initial.prependReply first
      (Initial.bindReply (Full.tupleRead (specSource src) ctx (tupleChild src ctx depth) items)
        (Full.compoundClose .tuple (specSource src) ctx head.start.val))))
      (.Call (.Node .TupleElement) ⟨head.items.span.stop, head.depth, head.context⟩
        (.Types (.TupleItem head))) t := by
  let q : full.Request := ⟨head.items.span.stop, head.depth, head.context⟩
  have cursor : items.span.stop = head.items.span.stop.val := congrArg Span.stop valid.rel.span
  have hi : items.span.stop ≤ (specSource src).length := by rw [cursor]; exact valid.rel.bounds.2
  have progress : Full.ArrayProgress (specSource src) (tupleChild src ctx depth) :=
    Full.tupleElementProgress
  have room : q.depth.val < depth + 1 := Nat.lt_succ_of_le hd.le
  apply Delivers.call room (ih t q (.Node .TupleElement) ctx hd hm hc ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue (specSource src) head.items.span.stop.val) t r u
    (tupleChild src ctx head.depth.val head.items.span.stop.val) at post
  rw [hd, ← cursor] at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  have mode := hm.trans (congrArg specMode more.1.symm)
  rw [resume, resume_type, Full.tupleRead]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_item, saved]
      exact pending_spec h grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        rw [reply.2]
        simp only [after_item, Initial.bindReply_pure]
        exact close_items src s u head ctx items first depth mode hc h32 grow (valid.grow more)
          (by rw [reply.1]; exact ht)
      all_goals
        simp only [after_item, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨value, stop, tr, hit, rel, tokens⟩ := reply
    have step := progress hi hit
    obtain ⟨item, unpack, data⟩ := driver.cursor.unpack_spec rel step.1.le
    rw [data.end_eq] at hit step
    simp only [hit, after_item, unpack, Std.bind_ok, Full.tupleAfter, Full.bind_prepend]
    step with list.comma_at_spec src u head item.node item.stop ctx mode grow.2.1
      (valid.grow more) data.node_rel (cursor ▸ step.1) data.bound as ⟨result, out, answer⟩
    obtain ⟨advanced, post⟩ := answer
    have ext' := grow.trans advanced
    cases result with
    | Err e =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      refine ⟨ext', ?_⟩
      cases e
      case Miss => exact False.elim (Full.commaAfterReply_committed post.2)
      case TooLarge => exact post
      all_goals rw [post]; rfl
    | Ok after =>
      obtain ⟨next, last, marks, entry,
        ⟨saved', start', depth', context', trailing, stop', ok⟩, log⟩ := post
      have remaining := Full.commaEntry_remaining progress hi bound hit entry
      have history : out.log.tokens.map specToken =
          s.log.tokens.map specToken ++ (first.append (tr.append marks)).tokens := by
        simp [log, tokens, ht, Initial.Derivation.append]
      have probe : after.context.type_probe = ctx.flags.typeProbe := by rw [context', hc]; rfl
      rw [entry]
      simp only [Full.bind_prepend, Full.prependReply_append, trailing, probe]
      rw [← start']
      have again := recur out after next (first.append (tr.append marks)) (context'.trans hc)
        ((congrArg UScalar.val depth').trans hd) (saved'.trans saved) ext' ok history
        (by rw [stop']; exact remaining)
      have endNow := close_items src s out after ctx next (first.append (tr.append marks)) depth
        (mode.trans (congrArg specMode advanced.1.symm)) (context'.trans hc) h32 ext' ok history
      cases next.trailingComma <;> cases ctx.flags.typeProbe <;>
        simp only [Bool.false_or, Bool.true_or, ↓reduceIte, Bool.false_eq_true,
          Initial.bindReply_pure] <;> first | exact again | exact endNow

end seedbed_typescript.parser.driver.compound
