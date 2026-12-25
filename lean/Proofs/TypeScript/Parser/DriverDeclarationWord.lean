import Proofs.TypeScript.Parser.DriverDeclarationContents
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.declarations

open Spec.TypeScript

theorem word_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (kind : full.DeclarationKind) (key : token.TokenKind) :
    word src s q kind key ⦃ k u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.variableWord src.spec ctx (entries src ctx q.depth.val)
        kind.spec q.pos.val (specTokenKind key))) k u ⦄ := by
  simp only [word, trace.Trace.checkpoint, Std.bind_ok, Full.variableWord]
  apply WP.spec_bind (import_token.take_spec src s q.pos key (.Word q.context) ctx hm h hc)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  simp only [import_token.Mode.read] at post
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
    obtain ⟨_, _, tr, hit, ⟨start, rfl, lo, _, hi⟩, seen⟩ := post
    rw [hit, Full.import_bind_hit, start]
    exact contents_spec src s t q ctx kind span tr hm hc h h32 ih ext lo hi seen

theorem using_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    using_declaration src s q ⦃ k u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .using_declaration ctx q.pos.val)) k u ⦄ := by
  rw [Full.run_incremental_using_declaration _ rfl, using_declaration]
  apply WP.spec_mono (word_spec src s q ctx hm hc h h32 ih .Using .KwUsing)
  rintro ⟨k, u⟩ result
  exact result.tagged _ _ _

theorem await_using_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    await_using src s q ⦃ k u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .await_using_declaration ctx q.pos.val)) k u ⦄ := by
  rw [Full.run_incremental_await_using_declaration _ rfl]
  simp only [await_using, trace.Trace.checkpoint, Std.bind_ok]
  apply WP.spec_bind (import_token.take_spec src s q.pos .KwAwait (.Word q.context) ctx hm h hc)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  simp only [import_token.Mode.read, show specTokenKind .KwAwait = .kwAwait by rfl] at post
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
  | Ok first =>
    obtain ⟨_, _, tr, hit, ⟨start, rfl, lo, _, _⟩, seen⟩ := post
    rw [hit, Full.import_bind_hit, start]
    apply WP.spec_bind (import_token.take_spec src t first.stop .KwUsing (.Word q.context) ctx
      (hm.trans (congrArg specMode ext.1.symm)) ext.2.1 hc)
    rintro ⟨a, u⟩ ⟨more, next⟩
    simp only [import_token.Mode.read, show specTokenKind .KwUsing = .kwUsing by rfl] at next
    have grow := ext.trans more
    cases a with
    | Err e =>
      cases e
      case Miss =>
        apply WP.spec_bind (trace.Trace.rollback_entries h grow.2.1 grow.2.2.2)
        rintro log ⟨valid, _, tokens⟩
        simp only [failed, Std.bind_ok, WP.spec_ok]
        apply Delivers.done
        exact ⟨⟨grow.1, valid, grow.2.2.1, by simp [tokens]⟩, tokens, by rw [next.2]; rfl⟩
      all_goals
        simp only [failed, Std.bind_ok]
        erw [WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact next
      all_goals rw [next]; rfl
    | Ok second =>
      obtain ⟨_, _, tr', hit', ⟨_, rfl, _, step, hi⟩, seen'⟩ := next
      rw [hit', Full.import_bind_hit, Full.prependReply_append]
      apply WP.spec_mono (contents_spec src s u q ctx .AwaitUsing ⟨first.start, second.stop⟩
        (tr.append tr') hm hc h h32 ih grow (lo.trans step) hi
        (by simp [seen', seen, Initial.Derivation.append]))
      rintro ⟨k, out⟩ result
      exact result.tagged _ _ _

end seedbed_typescript.parser.driver.declarations
