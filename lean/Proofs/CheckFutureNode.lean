import Proofs.CheckFutureMeaning
import Proofs.Parser.StringHelpers
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

open parser

theorem slice_some {α : Type} {l : List α} {s n : Nat} {xs : List α}
    (h : slice l s n = some xs) :
    xs.length = n ∧ (∀ i, i < n → xs[i]? = l[s + i]?) ∧ (0 < n → s + n ≤ l.length) := by
  unfold slice at h
  split at h
  next hl =>
    injection h with h
    subst h
    refine ⟨hl, ?_, ?_⟩
    · intro i hi
      rw [List.getElem?_take_of_lt hi, List.getElem?_drop]
    · intro hn
      simp only [List.length_take, List.length_drop] at hl
      scalar_tac
  next => simp at h

theorem kind_at_eq (h32 : U32.max < Usize.max) (arena : tree.Tree) (id : tree.NodeId) :
    check.kind_at arena id ⦃ r => r = (arena.nodes.val[id.val]?).map (·.kind) ⦄ := by
  unfold check.kind_at
  step with widen_spec h32 as ⟨i, hi⟩
  unfold check.kind_at_index
  dsimp only
  split
  next hlt =>
    have hlt' : i.val < arena.nodes.val.length := by simpa using hlt
    step as ⟨nd, hnd⟩
    have : arena.nodes.val[id.val]? = some nd := by
      rw [← hi, hnd, List.getElem?_eq_getElem hlt']
    simp [this]
  next hge =>
    have hge' : arena.nodes.val.length ≤ i.val := by simpa using hge
    simp [← hi, List.getElem?_eq_none hge']

theorem list_item_eq (h32 : U32.max < Usize.max) (arena : tree.Tree) (l : tree.NodeList)
    (off : Usize) (ids : List tree.NodeId)
    (hs : slice arena.lists.val l.start.val l.len.val = some ids) :
    check.list_item arena l off ⦃ r => r = ids[off.val]? ⦄ := by
  obtain ⟨hlen, hget, hfit⟩ := slice_some hs
  unfold check.list_item
  step with widen_spec h32 as ⟨i, hi⟩
  split
  next hge =>
    have : l.len.val ≤ off.val := by scalar_tac
    simp [List.getElem?_eq_none (by scalar_tac : ids.length ≤ off.val)]
  next hlt =>
    have hlt' : off.val < l.len.val := by scalar_tac
    step with widen_spec h32 as ⟨i1, hi1⟩
    have hfit' := hfit (by scalar_tac)
    have hb : arena.lists.val.length ≤ Usize.max := by scalar_tac
    step as ⟨at1, hat⟩
    split
    next hlt2 =>
      have hlt2' : at1.val < arena.lists.val.length := by simpa using hlt2
      step as ⟨ni, hni⟩
      rw [hget off.val hlt', show l.start.val + off.val = at1.val by scalar_tac,
        List.getElem?_eq_getElem hlt2', hni]
    next hge2 =>
      have : arena.lists.val.length ≤ at1.val := by simpa using hge2
      scalar_tac

def stmtViewOf (nodes : List tree.Node) (id : tree.NodeId) : check.StmtView :=
  match nodes[id.val]? with
  | some ⟨.Stmt (.Expr value), _⟩ => .Expression value
  | some ⟨.Stmt (.ImportFrom m names lvl), _⟩ => .FromImport m names lvl
  | _ => .Other

theorem stmt_view_eq (h32 : U32.max < Usize.max) (arena : tree.Tree) (id : tree.NodeId) :
    check.stmt_view arena id ⦃ sv => sv = stmtViewOf arena.nodes.val id ⦄ := by
  unfold check.stmt_view
  step with kind_at_eq h32 as ⟨o, ho⟩
  unfold stmtViewOf
  cases hn : arena.nodes.val[id.val]? with
  | none => simp [ho, hn]
  | some nd =>
    rcases nd with ⟨kind, range⟩
    simp only [hn, Option.map_some] at ho
    subst ho
    cases kind <;> try (simp; done)
    rename_i st
    simp only []
    unfold check.stmt_view_of
    cases st <;> simp

theorem stmtViewOf_expr {ns : List tree.Node} {id : tree.NodeId} {nd : tree.Node}
    {value : tree.NodeId} (hn : ns[id.val]? = some nd) (hk : nd.kind = .Stmt (.Expr value)) :
    stmtViewOf ns id = .Expression value := by
  rcases nd with ⟨kind, range⟩
  simp only at hk
  subst hk
  simp [stmtViewOf, hn]

theorem stmtViewOf_from {ns : List tree.Node} {id : tree.NodeId} {nd : tree.Node}
    {m : Option text.TextRange} {names : tree.NodeList} {lvl : Option U32}
    (hn : ns[id.val]? = some nd) (hk : nd.kind = .Stmt (.ImportFrom m names lvl)) :
    stmtViewOf ns id = .FromImport m names lvl := by
  rcases nd with ⟨kind, range⟩
  simp only at hk
  subst hk
  simp [stmtViewOf, hn]

theorem stmtViewOf_other {ns : List tree.Node} {id : tree.NodeId}
    (h : stmtViewOf ns id = .Other) :
    (∀ nd value, ns[id.val]? = some nd → nd.kind ≠ .Stmt (.Expr value)) ∧
    (∀ nd m names lvl, ns[id.val]? = some nd → nd.kind ≠ .Stmt (.ImportFrom m names lvl)) := by
  constructor
  · intro nd value hn hk
    rw [stmtViewOf_expr hn hk] at h
    cases h
  · intro nd m names lvl hn hk
    rw [stmtViewOf_from hn hk] at h
    cases h

theorem start_at_ok (h32 : U32.max < Usize.max) (arena : tree.Tree) (id : tree.NodeId) :
    check.start_at arena id ⦃ _ => True ⦄ := by
  unfold check.start_at
  step with widen_spec h32 as ⟨i, hi⟩
  split
  next hlt =>
    step as ⟨nd, hnd⟩
  next hge => simp [WP.spec_ok]

def exprConstOf (nodes : List tree.Node) (id : tree.NodeId) : Option tree.Literal :=
  match nodes[id.val]? with
  | some ⟨.Expr (.Constant lit _), _⟩ => some lit
  | _ => none

theorem expr_view_eq (h32 : U32.max < Usize.max) (arena : tree.Tree) (id : tree.NodeId) :
    check.expr_view arena id ⦃ ev =>
      ∀ lit, ev = .Constant lit ↔ exprConstOf arena.nodes.val id = some lit ⦄ := by
  unfold check.expr_view
  step with kind_at_eq h32 as ⟨o, ho⟩
  unfold exprConstOf
  cases hn : arena.nodes.val[id.val]? with
  | none => simp [ho, hn]
  | some nd =>
    rcases nd with ⟨kind, range⟩
    simp only [hn, Option.map_some] at ho
    subst ho
    cases kind <;> try (simp; done)
    rename_i ex
    simp only []
    step with start_at_ok h32 as ⟨st⟩
    unfold check.expr_view_of
    cases ex <;> try (simp; done)
    · rename_i l op r
      simp only []
      cases op <;> simp [check.is_add_or_subtract]
    · rename_i op e
      simp only []
      cases op <;> simp [check.is_negation]

end seedbed_python.checkpass
