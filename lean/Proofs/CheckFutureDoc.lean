import Proofs.CheckFutureNode
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

open parser

theorem stmtViewOf_expr_inv {ns : List tree.Node} {id : tree.NodeId} {value : tree.NodeId}
    (h : stmtViewOf ns id = .Expression value) :
    ∃ nd, ns[id.val]? = some nd ∧ nd.kind = .Stmt (.Expr value) := by
  unfold stmtViewOf at h
  cases hn : ns[id.val]? with
  | none => simp [hn] at h
  | some nd =>
    rcases nd with ⟨kind, range⟩
    simp only [hn] at h
    cases kind <;> try (simp at h)
    rename_i st
    cases st <;> simp at h
    subst h
    exact ⟨_, rfl, rfl⟩

theorem stmtViewOf_from_inv {ns : List tree.Node} {id : tree.NodeId}
    {m : Option text.TextRange} {names : tree.NodeList} {lvl : Option U32}
    (h : stmtViewOf ns id = .FromImport m names lvl) :
    ∃ nd, ns[id.val]? = some nd ∧ nd.kind = .Stmt (.ImportFrom m names lvl) := by
  unfold stmtViewOf at h
  cases hn : ns[id.val]? with
  | none => simp [hn] at h
  | some nd =>
    rcases nd with ⟨kind, range⟩
    simp only [hn] at h
    cases kind <;> try (simp at h)
    rename_i st
    cases st <;> simp at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h1 h2 h3
    exact ⟨_, rfl, rfl⟩

theorem exprConstOf_inv {ns : List tree.Node} {id : tree.NodeId} {lit : tree.Literal}
    (h : exprConstOf ns id = some lit) :
    ∃ nd x, ns[id.val]? = some nd ∧ nd.kind = .Expr (.Constant lit x) := by
  unfold exprConstOf at h
  cases hn : ns[id.val]? with
  | none => simp [hn] at h
  | some nd =>
    rcases nd with ⟨kind, range⟩
    simp only [hn] at h
    cases kind <;> try (simp at h)
    rename_i ex
    cases ex <;> simp at h
    subst h
    exact ⟨_, _, rfl, rfl⟩

theorem exprConstOf_of {ns : List tree.Node} {id : tree.NodeId} {nd : tree.Node}
    {lit : tree.Literal} {x : Option tree.Literal} (hn : ns[id.val]? = some nd)
    (hk : nd.kind = .Expr (.Constant lit x)) : exprConstOf ns id = some lit := by
  rcases nd with ⟨kind, range⟩
  simp only at hk
  subst hk
  simp [exprConstOf, hn]

theorem meaning_pos {v : View} {k : Nat} {id : tree.NodeId} {n : Spec.Node}
    (h : meaning v k id = some n) : ∃ k', k = k' + 1 := by
  cases k with
  | zero => simp [meaning] at h
  | succ k' => exact ⟨k', rfl⟩

theorem isDocstring_false {n : Spec.Node} (h : ∀ e sp, n ≠ .expr e sp) :
    Spec.Check.isDocstring n = false := by
  cases n <;> first | rfl | exact absurd rfl (h _ _)

theorem isFutureFrom_false (src : List Nat) {n : Spec.Node}
    (h : ∀ m ns l sp, n ≠ .importFrom m ns l sp) : Spec.Check.isFutureFrom src n = false := by
  cases n <;> first | rfl | exact absurd rfl (h _ _ _ _)

theorem isDocstring_nonconst {arena : tree.Tree} {value : tree.NodeId} {k' : Nat} {e : Spec.Node}
    {sp : Spec.Span} {ev : check.ExprView}
    (hev : ∀ lit, ev = .Constant lit ↔ exprConstOf arena.nodes.val value = some lit)
    (he : meaning (treeView arena) (k' + 1) value = some e)
    (hne : ∀ lit, ev ≠ .Constant lit) : Spec.Check.isDocstring (.expr e sp) = false := by
  have h : ∀ c sp2, e ≠ .constant c sp2 := by
    intro c sp2 hc
    subst hc
    obtain ⟨nd, lit, x, hn, hk, -⟩ := meaning_const he
    exact hne lit ((hev lit).mpr (exprConstOf_of hn hk))
  cases e <;> first | rfl | exact absurd rfl (h _ _)

theorem is_docstring_eq (h32 : U32.max < Usize.max) (arena : tree.Tree) (id : tree.NodeId)
    (k : Nat) (n : Spec.Node) (hm : meaning (treeView arena) (k + 1) id = some n) :
    check.is_docstring arena id ⦃ r => r = Spec.Check.isDocstring n ⦄ := by
  unfold check.is_docstring
  step with stmt_view_eq h32 as ⟨sv, hsv⟩
  have hnodes : (treeView arena).nodes = arena.nodes.val := rfl
  cases hs : stmtViewOf arena.nodes.val id with
  | Expression value =>
    rw [hs] at hsv
    subst hsv
    obtain ⟨nd, hn, hk⟩ := stmtViewOf_expr_inv hs
    obtain ⟨e, sp, rfl, he⟩ := forward_expr (v := treeView arena) hn hk hm
    obtain ⟨k', rfl⟩ := meaning_pos he
    step with expr_view_eq h32 as ⟨ev, hev⟩
    cases ev with
    | Constant lit =>
      obtain ⟨nd2, x, hn2, hk2⟩ := exprConstOf_inv ((hev lit).mp rfl)
      obtain ⟨c, sp2, hc, rfl⟩ := forward_const (v := treeView arena) hn2 hk2 he
      cases hl : lit.kind <;> simp [check.is_string_kind, Spec.Check.isDocstring, constantOf, hl] at hc ⊢ <;>
        simp [← hc]
    | Negated x =>
      simp only [WP.spec_ok]
      exact (isDocstring_nonconst hev he (by intro lit h; cases h)).symm
    | Sum a b c =>
      simp only [WP.spec_ok]
      exact (isDocstring_nonconst hev he (by intro lit h; cases h)).symm
    | Other =>
      simp only [WP.spec_ok]
      exact (isDocstring_nonconst hev he (by intro lit h; cases h)).symm
  | FromImport m names lvl =>
    rw [hs] at hsv
    subst hsv
    simp only [WP.spec_ok]
    rw [isDocstring_false]
    intro e sp h
    subst h
    obtain ⟨nd, value, hn, hk, -⟩ := meaning_expr hm
    rw [stmtViewOf_expr (ns := arena.nodes.val) hn hk] at hs
    cases hs
  | Other =>
    rw [hs] at hsv
    subst hsv
    simp only [WP.spec_ok]
    rw [isDocstring_false]
    intro e sp h
    subst h
    obtain ⟨nd, value, hn, hk, -⟩ := meaning_expr hm
    rw [stmtViewOf_expr (ns := arena.nodes.val) hn hk] at hs
    cases hs

end seedbed_python.checkpass
