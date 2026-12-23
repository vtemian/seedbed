import Proofs.TypeScript.Parser.DriverImportOperand
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.import_body

open Spec.TypeScript

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ k u => Delivers src (q.depth.val + 1)
      (nodePost src s (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .import_type_body ctx q.pos.val)) k u ⦄ := by
  rw [Full.run_incremental_import_type_body _ rfl, Full.importBodyReply, Full.importTypeHeadReply]
  simp only [start, trace.Trace.checkpoint, Std.bind_ok]
  apply WP.spec_bind (import_token.take_spec src s q.pos .KwImport (.Word q.context) ctx hm h hc)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  simp only [import_token.Mode.read, show specTokenKind .KwImport = .kwImport by rfl] at post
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
  | Ok kw =>
    obtain ⟨word, _, first, hit, ⟨span, rfl, lo, _⟩, seen⟩ := post
    rw [hit, Full.import_bind_hit]
    apply WP.spec_bind (import_token.take_spec src t kw.stop .LeftParen .Required ctx
      (hm.trans (congrArg specMode ext.1.symm)) ext.2.1 True.intro)
    rintro ⟨r, u⟩ ⟨more, post⟩
    have grow := ext.trans more
    simp only [import_token.Mode.read, show specTokenKind .LeftParen = .leftParen by rfl] at post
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
      obtain ⟨_, _, tr, hit', ⟨_, rfl, _, le, hi⟩, last⟩ := post
      rw [hit', Full.import_bind_hit, Full.prependReply_append]
      erw [WP.spec_ok]
      let lead : Lead := ⟨s.log.live, { q with pos := left.stop }, kw.start⟩
      have ready : Ready src s u lead ctx word (first.append tr) left.stop :=
        ⟨hm.trans (congrArg specMode grow.1.symm), hc, h, h32, ih, rfl, grow,
          congrArg Span.start span, ⟨lo.trans le, hi⟩,
          by simp [last, seen, Initial.Derivation.append]⟩
      exact ready.operand_spec q.pos.val

end seedbed_typescript.parser.driver.import_body
