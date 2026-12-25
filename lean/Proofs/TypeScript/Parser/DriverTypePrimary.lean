import Proofs.TypeScript.Parser.DriverTypePredicateChoice
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_primary

open Spec.TypeScript

private inductive Path (q : full.Request) : Step → List ChoiceRow → Prop where
  | keyword : Path q (.Call (.Node .KeywordType) q (.Types (.Keyword q))) [(.KeywordType, "keyword")]
  | more {k label next tail rest} (plain : nodeLike k = true)
      (jump : driver.retry q next = ok tail) (path : Path q tail rest) :
      Path q (.Call (.Node k) q (.Retry q next)) ((k, label) :: rest)

private def rows : List ChoiceRow :=
  [(.ParenthesizedType, "group"), (.TupleType, "tuple"), (.MappedType, "mapped"),
    (.TypeLiteral, "object"), (.LiteralType, "literal"), (.TemplateLiteralType, "template"),
    (.KeywordType, "keyword")]

private theorem path (q : full.Request) :
    Path q (.Call (.Node .ParenthesizedType) q (.Retry q (.TypePrimary .Tuple))) rows :=
  .more rfl rfl (.more rfl rfl (.more rfl rfl (.more rfl rfl (.more rfl rfl
    (.more rfl rfl .keyword)))))

private def read (src : Full.Read.Input) (d : Nat) (ctx : Initial.Context)
    (pos : Nat) (entries : List ChoiceRow) : Initial.Reply Full.Node :=
  entries.foldr (fun row rest => Initial.choiceReply
    (Initial.markReply .primary_type row.2 pos (nodeRun src d row.1 ctx pos)) rest)
    (Full.primaryTypePredicate src (Full.Read.run (Full.incremental Full.driverRules) src d) ctx pos)

private theorem path_spec {src : reader.Input} [src.Fresh] {s : full.Parser} {q : full.Request}
    {ctx : Initial.Context} {step : Step} {entries : List ChoiceRow}
    (p : Path q step entries) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (read src.spec q.depth.val ctx q.pos.val entries)) step s := by
  induction p generalizing s with
  | keyword => exact keyword_spec src s q ctx hm hc h h32 ih
  | more plain jump _ recurs =>
    rw [read, List.foldr_cons]
    refine Delivers.choice (ih.cursorNode _ plain hm hc h) ?_
    intro t ext _
    rw [jump, WP.spec_ok]
    exact recurs (hm.trans (congrArg specMode ext.1.symm)) ext.2.1

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    (do let next ← start q; ok (next, s)) ⦃ next t => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .primary_type ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_primary_type _ rfl]
  simp only [start, candidate, Std.bind_ok, WP.spec_ok]
  exact path_spec (path q) hm hc h h32 ih

end seedbed_typescript.parser.driver.type_primary
