import Proofs.TypeScript.Parser.DriverFunctionAsync
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.functions

open Spec.TypeScript

theorem declaration_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q false ⦃ k u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .function_declaration ctx q.pos.val)) k u ⦄ := by
  rw [Full.run_incremental_function_declaration _ rfl, Full.functionDeclarationReply]
  simp only [start, trace.Trace.checkpoint, Std.bind_ok]
  apply WP.spec_bind (import_token.take_spec src s q.pos .KwFunction (.Word q.context) ctx hm h hc)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  simp only [import_token.Mode.read, show specTokenKind .KwFunction = .kwFunction by rfl] at post
  cases r with
  | Err e =>
    cases e
    case Miss =>
      rw [post.2]
      simp only [Bool.false_eq_true, ↓reduceIte, failed, Std.bind_ok]
      erw [WP.spec_ok]
      exact Delivers.done ⟨ext, post.1, rfl⟩
    all_goals
      simp only [failed, Std.bind_ok]
      erw [WP.spec_ok]
      apply Delivers.done
      refine ⟨ext, ?_⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok kw =>
    obtain ⟨word, _, first, hit, ⟨span, rfl, lo, _⟩, seen⟩ := post
    let l : Lead := ⟨q, s.log.live, kw.start, false, none⟩
    have ready : Ready src s t l ctx kw.stop first :=
      ⟨hm.trans (congrArg specMode ext.1.symm), hc, h, h32, ih, rfl, ext, lo, seen,
        word_unmarked hit⟩
    rw [hit, Full.import_bind_hit, span]
    have asyncEq : ctx.flags.asyncModifier = l.isAsync := by
      simp only [l, Lead.isAsync, hc, Bool.false_eq_true, ↓reduceIte]
      rfl
    rw [asyncEq]
    exact star_spec ready

theorem expression_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q true ⦃ k u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .function_expression ctx q.pos.val)) k u ⦄ := by
  rw [Full.run_incremental_function_expression _ rfl, Full.functionExpressionReply]
  have eq : Full.importWord src.spec (ctx.enter .expression) q.pos.val .kwFunction =
      Full.importWord src.spec ctx q.pos.val .kwFunction := rfl
  rw [eq]
  simp only [start, trace.Trace.checkpoint, Std.bind_ok]
  apply WP.spec_bind (import_token.take_spec src s q.pos .KwFunction (.Word q.context) ctx hm h hc)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  simp only [import_token.Mode.read, show specTokenKind .KwFunction = .kwFunction by rfl] at post
  cases r with
  | Err e =>
    cases e
    case Miss =>
      rw [post.2]
      simp only [↓reduceIte]
      exact asynchronous_spec src s t q ctx (hm.trans (congrArg specMode ext.1.symm)) hc h h32 ih ext post.1
    all_goals
      simp only [failed, Std.bind_ok]
      erw [WP.spec_ok]
      apply Delivers.done
      refine ⟨ext, ?_⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok kw =>
    obtain ⟨word, _, first, hit, ⟨span, rfl, lo, _⟩, seen⟩ := post
    let l : Lead := ⟨q, s.log.live, kw.start, true, none⟩
    have ready : Ready src s t l ctx kw.stop first :=
      ⟨hm.trans (congrArg specMode ext.1.symm), hc, h, h32, ih, rfl, ext, lo, seen,
        word_unmarked hit⟩
    simp only [hit, span]
    exact star_spec ready

end seedbed_typescript.parser.driver.functions
