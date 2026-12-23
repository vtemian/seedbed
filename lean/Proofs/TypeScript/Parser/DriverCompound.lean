import Proofs.TypeScript.Parser.DriverCompoundTuple
import Proofs.TypeScript.Parser.DriverCut
import Proofs.TypeScript.Parser.DriverNodeRun
import Proofs.TypeScript.Parser.DriverPending
import Proofs.TypeScript.Parser.DriverYieldLex
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.compound

open Spec.TypeScript

def Form.rule : Form → rule.NodeRule
  | .Tuple => .TupleType
  | .Literal => .TypeLiteral

private def openToken : Form → token.TokenKind
  | .Tuple => .LeftBracket
  | .Literal => .LeftBrace

private def innerRun (f : Form) (src : Source) (d : Nat) (ctx : Initial.Context) :
    Nat → Initial.Reply (Initial.Items Full.Node) :=
  match f with
  | .Tuple => fun p => Full.tupleList src ctx
      (Initial.run (Full.incremental Full.driverRules) src d .tuple_element ctx) (Full.emptyArrayItems p)
  | .Literal => Initial.run (Full.incremental Full.driverRules) src d .type_member_list ctx

private theorem opening_eq (f : Form) : opening f = ok (openToken f) := by
  cases f <;> rfl

private theorem openToken_eq (f : Form) : specTokenKind (openToken f) = f.target.opening := by
  cases f <;> rfl

private theorem run_compound {src : Source} {pos : Nat} {ctx : Initial.Context} (f : Form) (d : Nat) :
    nodeRun src (d + 1) f.rule ctx pos =
      Full.compoundReply f.target src ctx pos (innerRun f src d ctx) := by
  cases f with
  | Tuple => exact Full.run_incremental_tuple_type (extra := Full.driverRules) (ctx := ctx) d rfl
  | Literal => exact Full.run_incremental_type_literal (extra := Full.driverRules) (ctx := ctx) d rfl

private theorem members_spec (src : Slice U8) (s t u : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (left : token.Token) (r : Reply)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (ht : t.log.tokens = s.log.tokens ++ [left]) (lo : left.span.start.val ≤ left.span.stop.val)
    (bound : left.span.stop.val ≤ (specSource src).length)
    (post : dispatch.StagePost (dispatch.MembersValue (specSource src)) t r u
      (innerRun .Literal (specSource src) q.depth.val ctx left.span.stop.val)) :
    members src u (s.log.live, left.span) q.context r ⦃ next out =>
      Delivers src (q.depth.val + 1) (nodePost src s
        (Initial.prependReply {tokens := [specToken left]}
          (Initial.bindReply (Initial.cutReply left.span.stop.val
            (innerRun .Literal (specSource src) q.depth.val ctx left.span.stop.val))
            (Full.compoundClose .literal (specSource src) ctx left.span.start.val)))) next out ⦄ := by
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [members]
      exact pending_spec h grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [members, failed, Std.bind_ok] <;> erw [WP.spec_ok] <;>
        apply Delivers.done <;> refine ⟨grow, ?_⟩
      case Miss => rw [reply.2]; rfl
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨v, stop, tr, hit, ⟨items, rfl, listed⟩, tokens⟩ := reply
    have span := Full.incremental_type_member_list_span (extra := Full.driverRules)
      (src := specSource src) (ctx := ctx) (pos := left.span.stop.val) (d := q.depth.val) hit
    have rel := listed.bounded (by rw [span]; exact bound)
    have start : left.span.stop.val = items.span.start.val :=
      (congrArg Span.start span).symm.trans (congrArg Span.start rel.span)
    have lower : left.span.start.val ≤ items.span.stop.val := by
      apply Nat.le_trans lo
      rw [start]
      exact rel.bounds.1
    rw [hit, rel.1]
    simp only [Initial.cutReply, Full.compoundBindHit, Full.prependReply_append]
    apply WP.spec_mono (close_spec src u .Literal q.context left.span.start items ctx (v := v)
      (hm.trans (congrArg specMode grow.1.symm)) hc grow.2.1 h32 lower ⟨rfl, rel.2⟩)
    rintro ⟨next, out⟩ ⟨result, rfl, closed⟩
    apply Delivers.done
    refine dispatch.StagePost.prepend grow ?_ Full.compoundClose_committed
      Full.compoundClose_settled closed
    simp [tokens, ht, Initial.Derivation.append]

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (f : Form)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q f ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (nodeRun (specSource src) (q.depth.val + 1) f.rule ctx q.pos.val)) next t ⦄ := by
  rw [run_compound f q.depth.val, Full.compoundReply]
  unfold start
  apply WP.spec_bind (scanner.scan_correct src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok left =>
    have bounds := primary.scanned_bounds (x := left) hs.symm
    simp only [specScan, opening_eq, Std.bind_ok, kind_ne, openToken_eq,
      show (specToken left).kind = specTokenKind left.kind by rfl,
      show (specToken left).span.stop = left.span.stop.val by rfl]
    by_cases hl : specTokenKind left.kind = f.target.opening
    case neg =>
      simp only [ite_eq_right hl, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left hl, Bool.false_eq_true, ↓reduceIte, trace.Trace.checkpoint, Std.bind_ok]
    step with trace.Trace.trace_push_spec s.log left h as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    have ext := full.Extends.append_log (s := s) hv ht
    let t := { s with log }
    cases f with
    | Tuple =>
      let head : list.Head := ⟨s.log.live, left.span.start, q.depth, q.context,
        ⟨⟨left.span.stop, left.span.stop⟩, alloc.vec.Vec.new full.NodeId, false⟩⟩
      have valid := list.Head.Valid.initial (specSource src) t s.log.live left.span.start q.depth
        q.context left.span.stop bounds.1 bounds.2
      have tail := tuple_spec src s t head ctx (Full.emptyArrayItems left.span.stop.val)
        {tokens := [specToken left]} q.depth.val ((specSource src).length - left.span.stop.val + 1)
        h h32 ih hm hc rfl rfl ext valid (by simp [t, ht]) (Nat.lt_succ_self _)
      simp only [list.begin_eq, Std.bind_ok, innerRun, Form.target]
      apply WP.spec_mono tail
      rintro ⟨k, u⟩ started
      apply Delivers.tagged
      rw [Full.tupleTail_cut]
      exact started
    | Literal =>
      let child := { q with pos := left.span.stop }
      rw [WP.spec_ok]
      apply Delivers.tagged
      apply Delivers.call (Nat.lt_succ_self _)
        (ih t child (.Items .TypeMemberList) ctx rfl hm hc hv)
      intro reply u post
      rw [resume, resume_type]
      exact members_spec src s t u q ctx left reply hm hc h h32 ext ht bounds.1 bounds.2 post

end seedbed_typescript.parser.driver.compound
