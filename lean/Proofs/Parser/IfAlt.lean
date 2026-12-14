import Proofs.Parser.WhileAlt
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def ifAlt0 (kw : token.TokenKind) : Spec.Peg Spec.Rule :=
  .seq [.tok kw, .ref .named_expression, .tok .Colon, .ref .block, .ref .elif_stmt]

def ifAlt1 (kw : token.TokenKind) : Spec.Peg Spec.Rule :=
  .seq [.tok kw, .ref .named_expression, .tok .Colon, .ref .block, .opt (.ref .else_block)]

def ifChainFn (kw : token.TokenKind) : RuleFn := fun src s pos x => compound.if_chain src s pos x kw

theorem parse_if_stmt_eq : compound.parse_if_stmt = viaDescend (ifChainFn .KwIf) := by
  funext src s pos x
  unfold compound.parse_if_stmt viaDescend ifChainFn
  rfl

theorem parse_elif_stmt_eq : compound.parse_elif_stmt = viaDescend (ifChainFn .KwElif) := by
  funext src s pos x
  unfold compound.parse_elif_stmt viaDescend ifChainFn
  rfl

theorem if_actions (st : Spec.Stubs) (toks : List Spec.Tok) (R : Spec.Rule)
    (hR : R = .if_stmt ∨ R = .elif_stmt) (p q a b : Nat) (tv ev : Spec.Node) (bs os : List Spec.Node) :
    (Spec.grammar st).action src toks R p q
      (.alt 0 (.seq [.tok a, .val (.node tv), .tok b, .val (.nodes bs), .val (.node ev)])) =
        .node (.ifStmt tv bs [ev] (Spec.extra toks p q)) ∧
    (Spec.grammar st).action src toks R p q
      (.alt 1 (.seq [.tok a, .val (.node tv), .tok b, .val (.nodes bs), .opt none])) =
        .node (.ifStmt tv bs [] (Spec.extra toks p q)) ∧
    (Spec.grammar st).action src toks R p q
      (.alt 1 (.seq [.tok a, .val (.node tv), .tok b, .val (.nodes bs), .opt (some (.val (.nodes os)))])) =
        .node (.ifStmt tv bs os (Spec.extra toks p q)) := by
  rcases hR with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;>
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.ifStmtAction]

theorem if_body (st : Spec.Stubs) : (Spec.grammar st).body .if_stmt =
    .choice ([ifAlt0 .KwIf] ++ [ifAlt1 .KwIf]) := rfl

theorem elif_body (st : Spec.Stubs) : (Spec.grammar st).body .elif_stmt =
    .choice ([ifAlt0 .KwElif] ++ [ifAlt1 .KwElif]) := rfl

theorem if_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .if_stmt = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem elif_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .elif_stmt = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

end seedbed_python.parser
