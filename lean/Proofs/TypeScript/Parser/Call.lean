import Proofs.TypeScript.Parser.BindCut
import Proofs.TypeScript.Parser.BindOptional
import Proofs.TypeScript.Parser.Bounds
import Proofs.TypeScript.Parser.CallHead
import Proofs.TypeScript.Parser.Committed
import Proofs.TypeScript.Parser.ExpressionStep
import Proofs.TypeScript.Parser.Suffix
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.postfix

open Spec.TypeScript Spec.TypeScript.Initial

private theorem call_head_bounds {src : Source} {depth pos q : Nat} {ctx : Context}
    {v : Option Initial.Delimited × Token} {tr : Derivation} (hp : pos ≤ src.length)
    (h : eval src (run grammar src depth) ctx pos Initial.callHead = .hit v q tr) :
    pos < q ∧ q ≤ src.length := by
  rw [Initial.callHead, eval] at h
  split at h
  · contradiction
  · obtain ⟨_, _, _, ha, ht⟩ := seq_hit h
    rw [eval_opt, eval_ref] at ha
    obtain ⟨_, _, hlt, hq⟩ := tok_bounds ht
    exact ⟨Nat.lt_of_le_of_lt (opt_run_bounds hp ha).1 hlt, hq⟩

private theorem close_call (src : Slice U8) (s : Parser) (base : Parsed) (depth : Usize)
    (types : Option tree.Items) (args : tree.Items) (v : Node) (ts : Option Initial.Delimited)
    (vs : Initial.Items Node) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (hb : NodeRel (specSource src) s base v) (ht : OptionalItemsRel (specSource src) s types ts)
    (ha : ItemsRel (specSource src) s args vs) (hlt : base.span.stop.val < args.span.stop.val) :
    (do
      let (r, t) ← s.take src args.span.stop .Normal .RightParen
      let r' ← error.cut r args.span.stop
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r'
      match cf with
      | .Continue right =>
        t.node { right with start := base.span.start } (.CallExpression base.id types args)
      | .Break residual =>
        let e ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Parsed (core.convert.FromSame error.ParseError) residual
        ok (e, t)) ⦃ r out => SuffixPost (specSource src) false v s r out
      (bindReply (cutReply args.span.stop.val (eval (owner := .left_hand_side) (specSource src)
        (run grammar (specSource src) depth.val) (.root (specMode s.mode)) args.span.stop.val
        (tok .rightParen))) fun right last =>
          .hit (fun x => .mk ⟨x.span.start, right.span.stop⟩
            (.callExpression x (ts.map Initial.Delimited.items) vs)) last {}) ⦄ := by
  apply Post.bindCut args.span.stop (Parser.parser_take_spec s src args.span.stop .Normal
    .RightParen h .left_hand_side (run grammar (specSource src) depth.val))
  · intro e t
    cases e <;> simp [error.cut, cutError, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro right t _ _ _ vt hp _ ⟨hs, hgt, hhi⟩
  have hn := hb.2.grow (b := t.arena) hp
  have htypes := ht.grow (t := t) hp
  have hargs := ha.grow (t := t) hp
  have hstart := hb.bounds.1.trans (hlt.trans hgt).le
  unfold Means at hn
  unfold OptionalItemsRel at htypes
  unfold ItemsRel at hargs
  simp [error.cut, core.result.Result.Insts.CoreOpsTry.branch]
  apply suffix_node _ _ _ _ _ _ h32 vt
  · rw [hb.1]
    exact hlt.trans hgt
  · simp [decodeNode, decodeKind, specSpan, hstart, hhi, hs, hb.1, hn, htypes, hargs]

theorem call_spec (src : Slice U8) (s : Parser) (base : Parsed) (depth : Usize)
    (v : Node) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (hb : NodeRel (specSource src) s base v) (ih : ExpressionSpec src depth) :
    call src s base depth ⦃ r out => SuffixPost (specSource src) true v s r out
      (callReply (specSource src) (.root (specMode s.mode)) depth.val base.span.stop.val) ⦄ := by
  unfold call callReply
  apply Post.bindCommitted (head.call_head_spec src s base.span.stop depth h h32)
  · intro x q
    apply bindReply_ne_miss (opt_ne_miss _ _)
    intro value stop
    apply bindReply_ne_miss (cut_ne_miss _ _)
    intro right last
    simp
  · intro e t
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro p t x _ ht vt a he ⟨hts, hl⟩
  have hq := call_head_bounds hb.bounds.2 he
  simp [core.result.Result.Insts.CoreOpsTry.branch, ← ht, hl, specSpan]
  apply Post.bindOptional (ih t p.left.stop vt)
  · intro e u hne
    cases e <;> first | contradiction | rfl
  · intro u hu vu b
    rw [← hu]
    apply close_call src u base depth p.types
      ⟨⟨p.left.stop, p.left.stop⟩, alloc.vec.Vec.new _, false⟩ v x.1
      ⟨⟨p.left.stop.val, p.left.stop.val⟩, [], false⟩ vu h32
      ⟨hb.1, hb.2.grow (a.trans b)⟩ (hts.grow b) _ hq.1
    simp [ItemsRel, decodeItems, specSpan, hq.2]
  rintro arg u value tr hu vu b hr ⟨_, hx⟩
  have hstop := (run_safe grammar (specSource src) depth.val .expression (.root (specMode t.mode))
    p.left.stop.val hq.2 value _ tr hr).bounds
  rw [← hu]
  step as ⟨ids, hid⟩
  apply close_call src u base depth p.types ⟨⟨p.left.stop, arg.span.stop⟩, ids, false⟩ v x.1
    ⟨⟨p.left.stop.val, arg.span.stop.val⟩, [value], false⟩ vu h32
    ⟨hb.1, hb.2.grow (a.trans b)⟩ (hts.grow b) _ (Nat.lt_of_lt_of_le hq.1 hstop.1)
  unfold Means at hx
  simp [ItemsRel, decodeItems, specSpan, hid, hx, hstop]

end seedbed_typescript.parser.postfix
