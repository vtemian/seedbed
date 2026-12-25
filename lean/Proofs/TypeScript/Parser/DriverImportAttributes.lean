import Proofs.TypeScript.Parser.DriverAttributeContents
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.import_attributes

open Spec.TypeScript

private theorem legacy_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    legacy src s q ⦃ k u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.attributeClauseReply src.spec ctx
        (entries src ctx q.depth.val) q.pos.val true)) k u ⦄ := by
  simp only [legacy, trace.Trace.checkpoint, Std.bind_ok, Full.attributeClauseReply]
  apply WP.spec_bind (import_token.take_spec src s q.pos .KwAssert (.Word q.context) ctx hm h hc)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  simp only [import_token.Mode.read,
    show specTokenKind .KwAssert = Full.attributeWord true by rfl] at post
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
    obtain ⟨_, _, tr, hit, ⟨_, rfl, _⟩, seen⟩ := post
    rw [hit, Full.import_bind_hit]
    apply WP.spec_mono (colon_spec src s t q ctx true span.stop tr hm hc h h32 ih ext seen)
    rintro ⟨next, u⟩ result
    exact result.tagged _ _ _

private theorem first_hit {src : Full.Read.Input} {ctx : Initial.Context} {pos stop : Nat}
    {read : Nat → Initial.Reply Full.Node} {word : Token} {tr : Initial.Derivation}
    (hit : Full.importWord src ctx pos (Full.attributeWord false) = .hit word stop tr) :
    Full.importAttributesReply src ctx pos read =
      Initial.markReply .import_attributes (Full.attributeLabel false).val pos
        (Initial.prependReply tr (Full.attributeColon src ctx read false stop)) := by
  rw [Full.importAttributesReply, Full.attributeClauseReply, hit, Full.import_bind_hit]
  cases h : Full.attributeColon src ctx read false stop with
  | hit => rfl
  | fail why => cases why <;> first | rfl | exact False.elim (Full.attributeColon_committed _ _ h)

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ k u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .import_attributes ctx q.pos.val)) k u ⦄ := by
  rw [Full.run_incremental_import_attributes _ rfl]
  simp only [start, trace.Trace.checkpoint, Std.bind_ok]
  apply WP.spec_bind (import_token.take_spec src s q.pos .KwWith (.Word q.context) ctx hm h hc)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  simp only [import_token.Mode.read,
    show specTokenKind .KwWith = Full.attributeWord false by rfl] at post
  cases r with
  | Err e =>
    rw [Full.importAttributesReply, Full.attributeClauseReply]
    cases e
    case Miss =>
      rw [post.2]
      apply WP.spec_mono (legacy_spec src t q ctx (hm.trans (congrArg specMode ext.1.symm))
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
    obtain ⟨_, _, tr, hit, ⟨_, rfl, _⟩, seen⟩ := post
    rw [first_hit hit]
    apply WP.spec_mono (colon_spec src s t q ctx false span.stop tr hm hc h h32 ih ext seen)
    rintro ⟨next, u⟩ result
    exact result.tagged _ _ _

end seedbed_typescript.parser.driver.import_attributes
