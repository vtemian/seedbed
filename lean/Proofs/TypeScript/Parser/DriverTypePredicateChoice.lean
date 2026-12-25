import Proofs.TypeScript.Parser.DriverTypeFallback
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_primary

open Spec.TypeScript

private inductive Ends (q : full.Request) : Step → List ChoiceRow → Prop where
  | last : Ends q (.Call (.Node .JsdocFunctionType) q (.Types (.PrimaryReference q)))
      [(.JsdocFunctionType, "jsdoc_function")]
  | more {k label next tail rest} (plain : nodeLike k = true)
      (jump : driver.retry q next = ok tail) (path : Ends q tail rest) :
      Ends q (.Call (.Node k) q (.Retry q next)) ((k, label) :: rest)

private def readSuffix (src : reader.Input) (q : full.Request) (ctx : Initial.Context)
    (entries : List ChoiceRow) : Initial.Reply Full.Node :=
  entries.foldr (fun row rest => Initial.choiceReply
    (Initial.markReply .primary_type row.2 q.pos.val
      (nodeRun src.spec q.depth.val row.1 ctx q.pos.val)) rest)
    (Full.primaryReferenceReply src.spec ctx q.pos.val (type_fallback.calls src q))

private theorem keep_function {src : reader.Input} {t : full.Parser} {q : full.Request} {r : Reply}
    (hne : r ≠ .Err (.Parse .Miss)) : resume src t (.Types (.PrimaryReference q)) r =
      ok (.Done r, t) := by
  cases r with
  | Ok => rfl
  | Err err =>
    cases err with
    | Pending => rfl
    | Parse e => cases e <;> first | rfl | exact False.elim (hne rfl)

private theorem Ends.delivers {src : reader.Input} [src.Fresh] {s : full.Parser} {q : full.Request}
    {ctx : Initial.Context} {step : Step} {entries : List ChoiceRow}
    (p : Ends q step entries) (ih : Children src q.depth.val)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s (readSuffix src q ctx entries))
      step s := by
  induction p generalizing s with
  | last =>
    rw [readSuffix, List.foldr_cons, List.foldr_nil]
    apply Delivers.call (Nat.lt_succ_self _) (ih.cursorNode .JsdocFunctionType rfl hm hc h)
    intro r t post
    by_cases miss : r = .Err (.Parse .Miss)
    · subst r
      obtain ⟨ext, tokens, hit⟩ := post
      rw [hit]
      simp only [resume, resume_type, type_fallback.after_function, Initial.markReply, Initial.choiceReply]
      apply WP.spec_mono (type_fallback.start_spec src t q ctx
        (hm.trans (congrArg specMode ext.1.symm)) hc ext.2.1 h32 ih)
      rintro ⟨next, u⟩ go
      exact go.mono fun _ _ result => dispatch.StagePost.retry ext tokens result
    · rw [keep_function miss, WP.spec_ok]
      exact Delivers.done ((dispatch.StagePost.tagged post .primary_type "jsdoc_function"
        q.pos.val).keep miss _)
  | more plain jump _ recurs =>
    rw [readSuffix, List.foldr_cons]
    refine Delivers.choice (ih.cursorNode _ plain hm hc h) ?_
    intro t ext _
    rw [jump, WP.spec_ok]
    exact recurs (hm.trans (congrArg specMode ext.1.symm)) ext.2.1

private def suffix : List ChoiceRow :=
  [(.AssertsPredicate, "asserts"), (.ThisType, "this"), (.TypeQuery, "query"),
    (.ImportType, "import"), (.JsdocAllType, "all"), (.JsdocQuestionType, "question"),
    (.JsdocNonNullableType, "bang"), (.JsdocFunctionType, "jsdoc_function")]

private theorem suffix_chain (q : full.Request) :
    Ends q (.Call (.Node .AssertsPredicate) q (.Retry q (.TypePrimary .This))) suffix := by
  exact .more rfl rfl (.more rfl rfl (.more rfl rfl (.more rfl rfl (.more rfl rfl
    (.more rfl rfl (.more rfl rfl .last))))))

private theorem this_chain (q : full.Request) :
    Ends q (.Call (.Node .TypePredicate) q (.Retry q (.TypePrimary .Asserts)))
      ((.TypePredicate, "this_predicate") :: suffix) :=
  .more rfl rfl (suffix_chain q)

private theorem predicate_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    predicate src s.mode q ⦃ next => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Full.primaryTypePredicate src.spec
        (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val)
        ctx q.pos.val)) next s ⦄ := by
  unfold predicate Full.primaryTypePredicate Full.primaryTypeThis
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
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
      exact (this_chain q).delivers ih hm hc h h32
    · simp only [ite_eq_right ht, retry, candidate, WP.spec_ok]
      exact (suffix_chain q).delivers ih hm hc h h32

private theorem keep_keyword {src : reader.Input} [src.Fresh] {t : full.Parser} {q : full.Request} {r : Reply}
    (hne : r ≠ .Err (.Parse .Miss)) : resume src t (.Types (.Keyword q)) r = ok (.Done r, t) := by
  cases r with
  | Ok => simp only [resume, resume_type, after_keyword, Std.bind_ok]
  | Err err =>
    cases err with
    | Pending => simp only [resume, resume_type, after_keyword, Std.bind_ok]
    | Parse e => cases e <;> first | exact False.elim (hne rfl) | simp only [resume, resume_type, after_keyword, Std.bind_ok]

theorem keyword_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Initial.choiceReply (Initial.markReply .primary_type "keyword" q.pos.val
        (nodeRun src.spec q.depth.val .KeywordType ctx q.pos.val))
        (Full.primaryTypePredicate src.spec
          (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val)
          ctx q.pos.val))) (.Call (.Node .KeywordType) q (.Types (.Keyword q))) s := by
  apply Delivers.call (Nat.lt_succ_self _) (ih.cursorNode .KeywordType rfl hm hc h)
  intro r t post
  by_cases miss : r = .Err (.Parse .Miss)
  · subst r
    obtain ⟨ext, tokens, hit⟩ := post
    rw [hit]
    simp only [resume, resume_type, after_keyword, Initial.markReply, Initial.choiceReply]
    apply WP.spec_bind (predicate_spec src t q ctx
      (hm.trans (congrArg specMode ext.1.symm)) hc ext.2.1 h32 ih)
    intro result tail
    rw [WP.spec_ok]
    exact tail.mono fun _ _ result => dispatch.StagePost.retry ext tokens result
  · rw [keep_keyword miss, WP.spec_ok]
    exact Delivers.done ((dispatch.StagePost.tagged post .primary_type "keyword" q.pos.val).keep
      miss _)

end seedbed_typescript.parser.driver.type_primary
