import Proofs.TypeScript.Parser.FullCheckRoles
import Spec.TypeScript.Full.CheckOperatorRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.operator.nullish

open Spec.TypeScript
open parser.full.check_stack parser.full.check_view parser.full.source_file

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}

def Token.test (t : Token) (kind : Full.Kind) : Bool :=
  match t with
  | .Question => kind == .questionQuestionToken
  | .Or => kind == .barBarToken
  | .And => kind == .ampersandAmpersandToken
  | .Logical => kind == .barBarToken || kind == .ampersandAmpersandToken

theorem binary_eq (tag : Tag) : binary tag = ok (tag.view == .binaryExpression) := by
  cases tag <;> rfl

private theorem accepts_question (tag : Tag) :
    accepts tag .Question = ok (Token.Question.test tag.view) := by
  cases tag <;> rfl

private theorem accepts_and (tag : Tag) :
    accepts tag .And = ok (Token.And.test tag.view) := by
  cases tag <;> rfl

private theorem accepts_or (tag : Tag) :
    accepts tag .Or = ok (Token.Or.test tag.view) := by
  cases tag <;> rfl

private theorem accepts_logical (tag : Tag) :
    accepts tag .Logical = ok (Token.Logical.test tag.view) := by
  cases tag <;> rfl

private theorem accepts_eq (tag : Tag) (t : Token) :
    accepts tag t = ok (t.test tag.view) := by
  cases t with
  | Question => exact accepts_question tag
  | And => exact accepts_and tag
  | Or => exact accepts_or tag
  | Logical => exact accepts_logical tag

def Token.onNode (t : Token) (n : Full.Node) : Bool :=
  match t with
  | .Question => Full.OperatorCheck.symbol n .questionQuestionToken
  | .Or => Full.OperatorCheck.symbol n .barBarToken
  | .And => Full.OperatorCheck.symbol n .ampersandAmpersandToken
  | .Logical => Full.OperatorCheck.symbol n .barBarToken ||
      Full.OperatorCheck.symbol n .ampersandAmpersandToken

theorem symbol_spec (all : Complete src x) (incoming : At src x h n)
    (on : n.kind = .binaryExpression) (t : Token) :
    symbol x h t ⦃ r => r = t.onNode n ⦄ := by
  rw [symbol]
  apply WP.spec_bind (at_spec (k := 1#usize) (role := "operatorToken")
    all incoming (by rw [on]; rfl))
  intro item view
  unfold Token.onNode Full.OperatorCheck.symbol
  generalize n.atRole "operatorToken" = op at view ⊢
  cases view with
  | none => cases t <;> exact (WP.spec_ok _).mpr rfl
  | some present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, good⟩
    simp only [accepts_eq, good.tag]
    cases t <;> exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.check.operator.nullish
