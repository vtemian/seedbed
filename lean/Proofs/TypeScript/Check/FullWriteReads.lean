import Proofs.TypeScript.Check.FullSite
import Spec.TypeScript.Full.CheckWritePath
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.write

open Spec.TypeScript
open parser.full check_stack check_view source_file

private theorem any_eq (k : Full.Kind) :
    Full.WriteCheck.accepts .any k = ((k == .equalsToken) || Full.WriteCheck.accepts .compound k) := by
  unfold Full.WriteCheck.accepts
  by_cases eq : k = .equalsToken
  · subst k
    rfl
  · rw [beq_eq_false_iff_ne.mpr eq]
    cases Full.assignmentOps.any (·.kind == k) <;> rfl

def Test.view : Test → Full.WriteCheck.Test
  | .Any => .any
  | .Equal => .equal
  | .Compound => .compound

theorem binary_eq (t : Tag) : binary t = ok (t.view == .binaryExpression) := by
  cases t <;> rfl

private theorem equal_eq (t : Tag) : equal t = ok (t.view == .equalsToken) := by
  cases t <;> rfl

private theorem compound_eq (t : Tag) :
    compound t = ok (Full.WriteCheck.accepts .compound t.view) := by
  cases t <;> rfl

private theorem accepts_eq (q : Test) (t : Tag) :
    accepts q t = ok (Full.WriteCheck.accepts q.view t.view) := by
  cases q with
  | Equal => exact equal_eq t
  | Compound => exact compound_eq t
  | Any =>
    simp only [accepts, Test.view, equal_eq, compound_eq, Std.bind_ok, any_eq]
    cases t.view == .equalsToken <;> rfl

variable {src : Source} {file : SourceFile} {node : Handle} {n : Full.Node}

theorem symbol_spec (all : Complete src file) (incoming : At src file node n) (q : Test) :
    symbol file node q ⦃ r => r = Full.WriteCheck.symbol q.view n ⦄ := by
  rw [symbol, Full.WriteCheck.symbol]
  apply WP.spec_bind (roles.read_spec (key := 101#usize) (role := "operatorToken")
    all incoming rfl)
  intro got seen
  generalize n.atRole "operatorToken" = op at seen ⊢
  cases seen with
  | none => exact (WP.spec_ok _).mpr rfl
  | some hdr =>
    simp only [accepts_eq, hdr.tag]
    exact (WP.spec_ok _).mpr rfl

private theorem unary_eq (t : Tag) : unary t = ok (t.view == .prefixUnaryExpression) := by
  cases t <;> rfl

private theorem postfix_eq (t : Tag) : «postfix» t = ok (t.view == .postfixUnaryExpression) := by
  cases t <;> rfl

private theorem change_eq (t : token.TokenKind) : «change» (some t) =
    ok (specTokenKind t == .increment || specTokenKind t == .decrement) := by
  cases t <;> rfl

private theorem other (n : Full.Node) (ne : n.kind ≠ .prefixUnaryExpression) :
    n.writesOperand = (n.kind == .postfixUnaryExpression) := by
  obtain ⟨s, k, fs, f⟩ := n
  change k ≠ .prefixUnaryExpression at ne
  cases k <;> first | contradiction | rfl

theorem writes_spec (all : Complete src file) (incoming : At src file node n) {t : Tag}
    (ht : t.view = n.kind) :
    writes file node t ⦃ r => r = n.writesOperand ⦄ := by
  simp only [writes, unary_eq, postfix_eq, ht, Std.bind_ok, beq_iff_eq]
  split
  next eq =>
    obtain ⟨s, k, fs, f⟩ := n
    change k = .prefixUnaryExpression at eq
    subst k
    cases fs with
    | token op _ tail =>
      apply WP.spec_bind (site.token_spec (role := "operator") (k := op) all incoming rfl)
      rintro _ ⟨word, rfl, same⟩
      rw [change_eq, same]
      exact (WP.spec_ok _).mpr rfl
  next ne =>
    rw [other n ne]
    exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.check.write
