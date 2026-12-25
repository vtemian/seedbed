import Proofs.TypeScript.Parser.DriverCommaTail
import Proofs.TypeScript.Parser.DriverImportToken
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.heritage_clause

open Spec.TypeScript

abbrev entries (src : reader.Input) (ctx : Initial.Context) (depth : Nat) :=
  Full.Read.run (Full.incremental Full.driverRules) src.spec depth .heritage_element ctx

private theorem contents_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (isExtends : Bool) (left : text.Span) (tr : Initial.Derivation)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (lo : left.start.val ≤ left.stop.val)
    (hi : left.stop.val ≤ src.spec.bytes.length)
    (ht : trace.view t.log.entries = trace.view s.log.entries ++ tr.observed) :
    contents src t q s.log.live (isExtends, left) ⦃ k => Delivers src (q.depth.val + 1)
      (nodePost src s (Initial.prependReply tr (Full.commaCollect src.spec ctx
        (Full.emptyArrayItems left.stop.val) (entries src ctx q.depth.val)
          (Full.heritageFinish isExtends src.spec ctx left.start.val)))) k t ⦄ := by
  simp only [contents, list.begin_eq, Std.bind_ok]
  let head : list.Head := ⟨s.log.live, left.start, q.depth, q.context,
    ⟨⟨left.stop, left.stop⟩, alloc.vec.Vec.new full.NodeId, false⟩⟩
  have valid := list.Head.Valid.initial src.spec t s.log.live left.start q.depth
    q.context left.stop lo hi
  exact comma.tail_spec src s t (.Heritage isExtends) head ctx
    (Full.emptyArrayItems left.stop.val) tr q.depth.val
    (src.spec.bytes.length - left.stop.val + 1) h ih hm hc rfl rfl ext valid ht
    (Nat.lt_succ_self _) h32

private theorem second_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    second src s q ⦃ k u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.heritagePartReply src.spec ctx
        q.pos.val (entries src ctx q.depth.val) false)) k u ⦄ := by
  simp only [second, trace.Trace.checkpoint, Std.bind_ok, Full.heritagePartReply]
  apply WP.spec_bind (import_token.take_spec src s q.pos .KwImplements (.Word q.context) ctx hm h hc)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  simp only [import_token.Mode.read,
    show specTokenKind .KwImplements = Full.heritageWord false by rfl] at post
  cases r with
  | Err e =>
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases e
    case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok span =>
    obtain ⟨_, _, tr, hit, ⟨spanEq, rfl, lo, _, hi⟩, seen⟩ := post
    rw [hit, Full.import_bind_hit, spanEq]
    apply WP.spec_bind (contents_spec src s t q ctx false span tr hm hc h h32 ih ext lo hi seen)
    intro next result
    rw [WP.spec_ok]
    exact result.tagged _ _ _

private theorem first_hit {src : Full.Read.Input} {ctx : Initial.Context} {pos stop : Nat}
    {read : Nat → Initial.Reply Full.Node} {word : Token} {tr : Initial.Derivation}
    (hit : Full.importWord src ctx pos (Full.heritageWord true) = .hit word stop tr) :
    Full.heritageClauseReply src ctx pos read =
      Initial.markReply .heritage_clause (Full.heritageLabel true).val pos
        (Initial.prependReply tr (Full.commaCollect src ctx (Full.emptyArrayItems stop) read
          (Full.heritageFinish true src ctx word.span.start))) := by
  rw [Full.heritageClauseReply, Full.heritagePartReply, hit, Full.import_bind_hit]
  cases h : Full.commaCollect src ctx (Full.emptyArrayItems stop) read
          (Full.heritageFinish true src ctx word.span.start) with
  | hit => rfl
  | fail why => cases why <;> first | rfl | exact False.elim (Full.heritageCollect_committed h)

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ k u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .heritage_clause ctx q.pos.val)) k u ⦄ := by
  rw [Full.run_incremental_heritage_clause _ rfl]
  simp only [start, trace.Trace.checkpoint, Std.bind_ok]
  apply WP.spec_bind (import_token.take_spec src s q.pos .KwExtends (.Word q.context) ctx hm h hc)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  simp only [import_token.Mode.read,
    show specTokenKind .KwExtends = Full.heritageWord true by rfl] at post
  cases r with
  | Err e =>
    rw [Full.heritageClauseReply, Full.heritagePartReply]
    cases e
    case Miss =>
      rw [post.2]
      apply WP.spec_mono (second_spec src t q ctx (hm.trans (congrArg specMode ext.1.symm))
        hc ext.2.1 h32 ih)
      rintro ⟨next, u⟩ result
      exact result.mono fun _ _ hp => dispatch.StagePost.retry ext post.1 hp
    all_goals
      simp only [failed, Std.bind_ok]
      erw [WP.spec_ok]
      apply Delivers.done
      refine ⟨ext, ?_⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok span =>
    obtain ⟨_, _, tr, hit, ⟨spanEq, rfl, lo, _, hi⟩, seen⟩ := post
    rw [first_hit hit, spanEq]
    apply WP.spec_bind (contents_spec src s t q ctx true span tr hm hc h h32 ih ext lo hi seen)
    intro next result
    rw [WP.spec_ok]
    exact result.tagged _ _ _

end seedbed_typescript.parser.driver.heritage_clause
