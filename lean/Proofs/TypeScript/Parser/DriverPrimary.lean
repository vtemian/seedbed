import Proofs.TypeScript.Parser.DriverChain
import Proofs.TypeScript.Parser.DriverGroupFinish
import Proofs.TypeScript.Parser.TokenEq
import Spec.TypeScript.Full.PrimaryRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.atom

open Spec.TypeScript

private def encode : Full.PrimaryRoute → Route
  | .newTarget => .NewTarget
  | .classHead => .ClassHead
  | .functionHead => .FunctionHead
  | .atom => .Atom

private theorem route_eq (k : token.TokenKind) :
    route k = ok (encode (Full.primaryRoute (specTokenKind k))) := by
  simp only [route, kind_eq, Std.bind_ok, decide_eq_true_eq]
  cases k <;> rfl

private def suffix : List ChoiceRow :=
  [(.Literal, "literal"), (.ThisExpression, "this"), (.SuperKeyword, "super"),
    (.PrivateName, "private"), (.IdentifierReference, "name")]

private def rows (path : Route) : List ChoiceRow :=
  (.ArrayLiteral, "array") :: (.ObjectLiteral, "object") :: (.TemplateExpression, "template") ::
    match path with
    | .NewTarget => (.MetaProperty, "new_target") :: (.NewExpression, "new") :: suffix
    | .ClassHead => (.NewExpression, "new") :: (.ClassExpression, "class") :: suffix
    | .FunctionHead => (.NewExpression, "new") :: (.FunctionExpression, "function") :: suffix
    | .Atom => (.NewExpression, "new") :: suffix

private theorem table_eq (src : Full.Read.Input) (d : Nat) (ctx : Initial.Context) (pos : Nat)
    (path : Full.PrimaryRoute) :
    Full.primaryTail (Full.Read.run (Full.incremental Full.driverRules) src d) ctx pos path =
      chainReply src d ctx .primary_expression pos (rows (encode path)) := by
  cases path <;> rfl

private def initial (q : full.Request) (path : Route) : Step :=
  .Call (.Node .ArrayLiteral) q (.Retry q (.Primary (.Object path)))

private theorem choices_eq (q : full.Request) (path : Route) :
    choices q path = ok (initial q path) := rfl

private theorem suffix_chain (q : full.Request) :
    Chain q (.Call (.Node .Literal) q (.Retry q (.Primary .This))) suffix := by
  exact .more rfl rfl (.more rfl rfl (.more rfl rfl (.more rfl rfl (.last rfl))))

private theorem rows_chain (q : full.Request) (path : Route) :
    Chain q (initial q path) (rows path) := by
  cases path
  case Atom =>
    exact .more rfl rfl (.more rfl rfl (.more rfl rfl (.more rfl rfl (suffix_chain q))))
  all_goals
    exact .more rfl rfl (.more rfl rfl (.more rfl rfl (.more rfl rfl (.more rfl rfl
      (suffix_chain q)))))

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .primary_expression ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_primary_expression _ rfl, Full.primaryReply]
  unfold start
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨.refl h, rfl⟩
  | Ok left =>
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
      show (specToken left).kind = specTokenKind left.kind by rfl,
      show specTokenKind .LeftParen = .leftParen by rfl]
    by_cases hl : specTokenKind left.kind = .leftParen
    · simp only [ite_eq_left hl, show (specToken left).span.stop = left.span.stop.val by rfl]
      exact group_spec src s q ctx left hm hc h h32 ih hs.symm
    · simp only [ite_eq_right hl, route_eq, choices_eq, Std.bind_ok, WP.spec_ok]
      rw [table_eq]
      exact (rows_chain q _).delivers .primary_expression ih hm hc h

end seedbed_typescript.parser.driver.atom
