import Proofs.TypeScript.Parser.DriverPending
import Proofs.TypeScript.Parser.TokenEq
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.unary

open Spec.TypeScript

def prefixKind (key : token.TokenKind) (id : full.NodeId) : full.Kind :=
  if specTokenKind key = .kwAwait then .AwaitExpression id
  else if specTokenKind key = .kwDelete then .DeleteExpression id
  else if specTokenKind key = .kwTypeof then .TypeOfExpression id
  else if specTokenKind key = .kwVoid then .VoidExpression id
  else .PrefixUnaryExpression key id

theorem prefix_kind_eq (key : token.TokenKind) (id : full.NodeId) :
    prefix_kind key id = ok (prefixKind key id) := by
  simp only [prefix_kind, kind_eq, Std.bind_ok, decide_eq_true_eq]
  cases key <;> rfl

def PrefixProjects (key : token.TokenKind) (kind : Full.Kind)
    (fields : Full.Node → Full.Fields Full.Node kind.layout) : Prop :=
  ∀ (src : Source) (table : full.Table) (ctx : Initial.Context) (span : text.Span)
    (id : full.NodeId) (value : Full.Node),
    span.start.val ≤ span.stop.val ∧ span.stop.val ≤ src.length →
    full.resolve table id = some value →
    full.decodeNode src table ⟨span, full.project ctx, prefixKind key id⟩ =
      some (Full.Node.inContext ctx (specSpan span) kind (fields value))

namespace PrefixProjects

variable {key : token.TokenKind}

theorem awaitExpression (hk : specTokenKind key = .kwAwait) :
    PrefixProjects key .awaitExpression (fun v => .child v .nil) := by
  intro src table ctx span id value bounds means
  have shape : prefixKind key id = .AwaitExpression id := by simp [prefixKind, hk]
  rw [full.decodeNode, ite_eq_left bounds]
  simp only [shape, means]
  rfl

theorem deleteExpression (hk : specTokenKind key = .kwDelete) :
    PrefixProjects key .deleteExpression (fun v => .child v .nil) := by
  intro src table ctx span id value bounds means
  have shape : prefixKind key id = .DeleteExpression id := by simp [prefixKind, hk]
  rw [full.decodeNode, ite_eq_left bounds]
  simp only [shape, means]
  rfl

theorem typeOfExpression (hk : specTokenKind key = .kwTypeof) :
    PrefixProjects key .typeOfExpression (fun v => .child v .nil) := by
  intro src table ctx span id value bounds means
  have shape : prefixKind key id = .TypeOfExpression id := by simp [prefixKind, hk]
  rw [full.decodeNode, ite_eq_left bounds]
  simp only [shape, means]
  rfl

theorem voidExpression (hk : specTokenKind key = .kwVoid) :
    PrefixProjects key .voidExpression (fun v => .child v .nil) := by
  intro src table ctx span id value bounds means
  have shape : prefixKind key id = .VoidExpression id := by simp [prefixKind, hk]
  rw [full.decodeNode, ite_eq_left bounds]
  simp only [shape, means]
  rfl

theorem symbol {op : TokenKind}
    (valid : op ∈ [TokenKind.increment, .decrement, .plus, .minus, .tilde, .bang])
    (hk : specTokenKind key = op) :
    PrefixProjects key .prefixUnaryExpression (fun v => .token op valid (.child v .nil)) := by
  intro src table ctx span id value bounds means
  have shape : prefixKind key id = .PrefixUnaryExpression key id := by
    unfold prefixKind
    rw [hk]
    simp at valid
    rcases valid with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [full.decodeNode, ite_eq_left bounds]
  simp only [shape, means]
  change full.decodeUnary key value (specSpan span) (full.fullFlags (full.project ctx)) = _
  rw [full.decodeUnary, hk, dite_eq_left valid]
  rfl

end PrefixProjects
end seedbed_typescript.parser.driver.unary
