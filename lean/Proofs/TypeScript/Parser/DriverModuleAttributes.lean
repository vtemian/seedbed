import Proofs.TypeScript.Parser.DriverImportAttributes
import Proofs.TypeScript.Parser.DriverAttributeEntry
import Spec.TypeScript.Full.ModuleAttributesRun
import Spec.TypeScript.Full.ModuleSpecifierRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.module_attributes

open Spec.TypeScript


open import_attributes

private theorem block_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (a : Bool) (kw : text.Span) (tr : Initial.Derivation)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (lo : kw.start.val ≤ kw.stop.val)
    (ht : trace.view t.log.entries = trace.view s.log.entries ++ tr.observed) :
    block src t q (s.log.live, a) kw ⦃ k u => Delivers src (q.depth.val + 1)
      (nodePost src s (Initial.prependReply tr (Full.moduleAttributeBlock src.spec ctx
        (entries src ctx q.depth.val) a kw.start.val kw.stop.val))) k u ⦄ := by
  unfold block Full.moduleAttributeBlock
  apply WP.spec_bind (import_token.take_spec src t kw.stop .LeftBrace .Required ctx
    (hm.trans (congrArg specMode ext.1.symm)) ext.2.1 True.intro)
  rintro ⟨r, u⟩ ⟨more, post⟩
  simp only [import_token.Mode.read, show specTokenKind .LeftBrace = .leftBrace by rfl] at post
  have grow := ext.trans more
  cases r with
  | Err e =>
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    apply Delivers.done
    refine ⟨grow, ?_⟩
    cases e
    case Miss => exact False.elim (Full.import_required_noMiss post.2)
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok left =>
    obtain ⟨_, _, last, hit, ⟨_, rfl, _, le, hi⟩, seen⟩ := post
    rw [hit, Full.import_bind_hit, Full.prependReply_append]
    apply WP.spec_bind (contents_spec src s u q ctx a ⟨kw.start, left.stop⟩ (tr.append last)
      hm hc h h32 ih grow (lo.trans le) hi (by simp [seen, ht]))
    intro next started
    rw [WP.spec_ok]
    exact started

theorem assertion_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    assertion src s q ⦃ k u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .assert_clause ctx q.pos.val)) k u ⦄ := by
  rw [Full.run_incremental_assert_clause _ rfl, Full.moduleAttributeReply]
  simp only [assertion, trace.Trace.checkpoint, Std.bind_ok]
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
    obtain ⟨_, _, tr, hit, ⟨eq, rfl, lo, _⟩, seen⟩ := post
    rw [hit, Full.import_bind_hit, eq]
    apply WP.spec_mono (block_spec src s t q ctx true span tr hm hc h h32 ih ext lo seen)
    rintro ⟨next, u⟩ result
    exact result.tagged _ _ _

private theorem first_hit {src : Full.Read.Input} {ctx : Initial.Context} {pos stop : Nat}
    {call : Initial.Call Full.Value} {word : Token} {tr : Initial.Derivation}
    (hit : Full.importWord src ctx pos (Full.attributeWord false) = .hit word stop tr) :
    Full.moduleAttributesReply src ctx pos call =
      Initial.markReply .module_attributes "with" pos
        (Initial.prependReply tr (Full.moduleAttributeBlock src ctx (call .attribute_entry ctx)
          false word.span.start stop)) := by
  rw [Full.moduleAttributesReply, Full.moduleAttributeReply, hit, Full.import_bind_hit]
  cases h : Full.moduleAttributeBlock src ctx (call .attribute_entry ctx) false word.span.start stop with
  | hit => rfl
  | fail why => cases why <;> first | rfl | exact False.elim (Full.moduleAttributeBlock_committed _ h)

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ k u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .module_attributes ctx q.pos.val)) k u ⦄ := by
  rw [Full.run_incremental_module_attributes _ rfl]
  simp only [start, trace.Trace.checkpoint, Std.bind_ok]
  apply WP.spec_bind (import_token.take_spec src s q.pos .KwWith (.Word q.context) ctx hm h hc)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  simp only [import_token.Mode.read,
    show specTokenKind .KwWith = Full.attributeWord false by rfl] at post
  cases r with
  | Err e =>
    rw [Full.moduleAttributesReply, Full.moduleAttributeReply]
    cases e
    case Miss =>
      rw [post.2, Initial.bindReply, Initial.markReply, Initial.choiceReply]
      erw [WP.spec_ok]
      apply Delivers.mono (Delivers.forward (owner := .module_attributes) (label := "assert")
        (ih.node (q := q) .AssertClause rfl (hm.trans (congrArg specMode ext.1.symm)) hc ext.2.1))
      exact fun _ _ hp => dispatch.StagePost.retry ext post.1 hp
    all_goals
      simp only [failed, Std.bind_ok]
      erw [WP.spec_ok]
      apply Delivers.done
      refine ⟨ext, ?_⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok span =>
    obtain ⟨_, _, tr, hit, ⟨eq, rfl, lo, _⟩, seen⟩ := post
    rw [first_hit hit, eq]
    apply WP.spec_mono (block_spec src s t q ctx false span tr hm hc h h32 ih ext lo seen)
    rintro ⟨next, u⟩ result
    exact result.tagged _ _ _

end seedbed_typescript.parser.driver.module_attributes
