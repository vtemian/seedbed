import Proofs.TypeScript.Parser.DriverFunctionAhead
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.functions

open Spec.TypeScript


open function_signature

theorem asynchronous_spec (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (same : t.log.tokens = s.log.tokens) :
    asynchronous src t q s.log.live ⦃ next u => delivers src s q
      (Full.functionRoute (specSource src) ctx q.pos.val q.depth.val (calls src q) true true
        (Full.functionAsyncStart (specSource src) (ctx.enter .expression) q.pos.val)) next u ⦄ := by
  rw [asynchronous, async_ahead_eq src _ _ (ctx.enter .expression) hm, Std.bind_ok,
    Full.functionRoute, Full.functionAsyncStart]
  cases ahead : Full.functionAsyncAhead (specSource src) (ctx.enter .expression) q.pos.val with
  | false =>
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨ext, same, rfl⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Initial.bindReply_assoc,
      Initial.bindReply_pure]
    apply WP.spec_bind (import_token.take_spec src t q.pos .KwAsync (.Word q.context) ctx
      hm ext.2.1 hc)
    rintro ⟨r, u⟩ ⟨more, post⟩
    have grow := ext.trans more
    simp only [import_token.Mode.read, show specTokenKind .KwAsync = .kwAsync by rfl] at post
    have a1 (p : Nat) (k : TokenKind) :
        Full.importWord (specSource src) (ctx.enter .expression) p k =
        Full.importWord (specSource src) ctx p k := rfl
    simp only [a1]
    cases r with
    | Err e =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      refine ⟨grow, ?_⟩
      cases e
      case Miss => exact ⟨post.1.trans same, by rw [post.2]; rfl⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl
    | Ok kw =>
      obtain ⟨word, _, first, hit, ⟨span, rfl, lo, _⟩, seen⟩ := post
      rw [hit, Full.import_bind_hit]
      apply WP.spec_bind (import_token.take_spec src u kw.stop .KwFunction (.Word q.context) ctx
        (hm.trans (congrArg specMode more.1.symm)) more.2.1 hc)
      rintro ⟨r, v⟩ ⟨last, post⟩
      have total := grow.trans last
      simp only [import_token.Mode.read, show specTokenKind .KwFunction = .kwFunction by rfl] at post
      cases r with
      | Err e =>
        simp only [failed, Std.bind_ok, WP.spec_ok]
        apply Delivers.done
        refine ⟨total, ?_⟩
        cases e
        case Miss =>
          exact False.elim (async_word_committed (ctx := ctx) ahead hit post.2)
        case TooLarge => exact post
        all_goals rw [post]; rfl
      | Ok function =>
        obtain ⟨_, _, tr, hit2, ⟨_, rfl, _, le, _⟩, tokens⟩ := post
        rw [hit2, Full.import_bind_hit, Full.prependReply_append]
        let lead : Lead := ⟨q, s.log.live, kw.start, true, some kw⟩
        have ready : Ready src s v lead ctx function.stop (first.append tr) :=
          ⟨hm.trans (congrArg specMode (more.trans last).1.symm), hc, h, h32, ih, rfl, total,
            lo.trans le, by simp [tokens, seen, same, Initial.Derivation.append],
            by simp [Initial.Derivation.append, word_unmarked hit, word_unmarked hit2]⟩
        simp only [Full.functionAsyncMods, span]
        exact star_spec ready

end seedbed_typescript.parser.driver.functions
