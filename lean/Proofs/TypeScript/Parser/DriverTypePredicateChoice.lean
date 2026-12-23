import Proofs.TypeScript.Parser.DriverChain
import Proofs.TypeScript.Parser.TokenEq
import Spec.TypeScript.Full.PrimaryTypeRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_primary

open Spec.TypeScript

private def suffix : List ChoiceRow :=
  [(.AssertsPredicate, "asserts"), (.ThisType, "this"), (.TypeQuery, "query"),
    (.ImportType, "import"), (.JsdocAllType, "all"), (.JsdocQuestionType, "question"),
    (.JsdocNonNullableType, "bang"), (.JsdocFunctionType, "jsdoc_function")]

private theorem suffix_chain (q : full.Request) :
    Chain q (.Call (.Node .AssertsPredicate) q (.Retry q (.TypePrimary .This))) suffix := by
  exact .more rfl rfl (.more rfl rfl (.more rfl rfl (.more rfl rfl (.more rfl rfl
    (.more rfl rfl (.more rfl rfl (.last rfl)))))))

private theorem this_chain (q : full.Request) :
    Chain q (.Call (.Node .TypePredicate) q (.Retry q (.TypePrimary .Asserts)))
      ((.TypePredicate, "this_predicate") :: suffix) :=
  .more rfl rfl (suffix_chain q)

private theorem predicate_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    predicate src s.mode q ⦃ next => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.primaryTypePredicate (specSource src)
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val)
        ctx q.pos.val)) next s ⦄ := by
  unfold predicate Full.primaryTypePredicate Full.primaryTypeThis
  apply WP.spec_bind (scanner.scan_correct src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok x =>
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .KwThis = .kwThis by rfl]
    by_cases ht : specTokenKind x.kind = .kwThis
    · simp only [ite_eq_left ht, candidate, WP.spec_ok]
      exact (this_chain q).delivers .primary_type ih hm hc h
    · simp only [ite_eq_right ht, retry, candidate, WP.spec_ok]
      exact (suffix_chain q).delivers .primary_type ih hm hc h

private theorem keep_keyword {src : Slice U8} {t : full.Parser} {q : full.Request} {r : Reply}
    (hne : r ≠ .Err (.Parse .Miss)) : resume src t (.Types (.Keyword q)) r = ok (.Done r, t) := by
  cases r with
  | Ok => simp only [resume, resume_type, after_keyword, Std.bind_ok]
  | Err err =>
    cases err with
    | Pending => simp only [resume, resume_type, after_keyword, Std.bind_ok]
    | Parse e => cases e <;> first | exact False.elim (hne rfl) | simp only [resume, resume_type, after_keyword, Std.bind_ok]

theorem keyword_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.choiceReply (Initial.markReply .primary_type "keyword" q.pos.val
        (nodeRun (specSource src) q.depth.val .KeywordType ctx q.pos.val))
        (Full.primaryTypePredicate (specSource src)
          (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val)
          ctx q.pos.val))) (.Call (.Node .KeywordType) q (.Types (.Keyword q))) s := by
  apply Delivers.call (Nat.lt_succ_self _) (ih.node .KeywordType rfl hm hc h)
  intro r t post
  by_cases miss : r = .Err (.Parse .Miss)
  · subst r
    obtain ⟨ext, tokens, hit⟩ := post
    rw [hit]
    simp only [resume, resume_type, after_keyword, Initial.markReply, Initial.choiceReply]
    apply WP.spec_bind (predicate_spec src t q ctx
      (hm.trans (congrArg specMode ext.1.symm)) hc ext.2.1 ih)
    intro result tail
    rw [WP.spec_ok]
    exact tail.mono fun _ _ result => dispatch.StagePost.retry ext tokens result
  · rw [keep_keyword miss, WP.spec_ok]
    exact Delivers.done ((dispatch.StagePost.tagged post .primary_type "keyword" q.pos.val).keep
      miss _)

end seedbed_typescript.parser.driver.type_primary
