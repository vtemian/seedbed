import Proofs.CheckComplexLeaf
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

open parser

theorem fwd_const_span {v : View} {k : Nat} {id : tree.NodeId} {nd : tree.Node} {lit : tree.Literal}
    {x : Option tree.Literal} {n : Spec.Node} (hn : v.nodes[id.val]? = some nd)
    (hk : nd.kind = .Expr (.Constant lit x)) (h : meaning v (k + 1) id = some n) :
    ∃ c, constantOf lit.kind = some c ∧ n = .constant c (specSpan nd.range) := by
  unfold meaning at h
  rw [hn] at h
  rcases nd with ⟨kind, range⟩
  simp only at hk h
  subst hk
  simp [Option.map_eq_some_iff] at h
  obtain ⟨c, h1, h2⟩ := h
  exact ⟨c, h1, h2.symm⟩

theorem bwd_const_span {v : View} {c : Spec.Constant} {sp : Spec.Span} {k : Nat} {id : tree.NodeId}
    (h : meaning v (k + 1) id = some (.constant c sp)) :
    ∃ nd lit x, v.nodes[id.val]? = some nd ∧ nd.kind = .Expr (.Constant lit x) ∧
      constantOf lit.kind = some c ∧ sp = specSpan nd.range := by
  unfold meaning at h
  cases hn : v.nodes[id.val]? with
  | none => simp [hn] at h
  | some nd =>
    rcases nd with ⟨kind, range⟩
    simp only [hn] at h
    cases kind <;> rename_i x <;> cases x <;> simp [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    exact ⟨_, _, _, rfl, rfl, h.1, h.2.symm⟩

theorem fwd_unary {v : View} {k : Nat} {id : tree.NodeId} {nd : tree.Node} {op : tree.UnaryOperator}
    {e : tree.NodeId} {n : Spec.Node} (hn : v.nodes[id.val]? = some nd)
    (hk : nd.kind = .Expr (.UnaryOp op e)) (h : meaning v (k + 1) id = some n) :
    ∃ en, meaning v k e = some en ∧ n = .unaryOp op en (specSpan nd.range) := by
  unfold meaning at h
  rw [hn] at h
  rcases nd with ⟨kind, range⟩
  simp only at hk h
  subst hk
  simp [Option.map_eq_some_iff] at h
  obtain ⟨c, h1, h2⟩ := h
  exact ⟨c, h1, h2.symm⟩

theorem bwd_unary {v : View} {op : tree.UnaryOperator} {en : Spec.Node} {sp : Spec.Span} {k : Nat}
    {id : tree.NodeId} (h : meaning v (k + 1) id = some (.unaryOp op en sp)) :
    ∃ nd e, v.nodes[id.val]? = some nd ∧ nd.kind = .Expr (.UnaryOp op e) ∧
      meaning v k e = some en ∧ sp = specSpan nd.range := by
  unfold meaning at h
  cases hn : v.nodes[id.val]? with
  | none => simp [hn] at h
  | some nd =>
    rcases nd with ⟨kind, range⟩
    simp only [hn] at h
    cases kind <;> rename_i x <;> cases x <;> simp [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h2
    exact ⟨_, _, rfl, rfl, h1, h3.symm⟩

theorem fwd_binop {v : View} {k : Nat} {id : tree.NodeId} {nd : tree.Node} {op : tree.Operator}
    {l r : tree.NodeId} {n : Spec.Node} (hn : v.nodes[id.val]? = some nd)
    (hk : nd.kind = .Expr (.BinOp l op r)) (h : meaning v (k + 1) id = some n) :
    ∃ ln rn, meaning v k l = some ln ∧ meaning v k r = some rn ∧
      n = .binOp ln op rn (specSpan nd.range) := by
  unfold meaning at h
  rw [hn] at h
  rcases nd with ⟨kind, range⟩
  simp only at hk h
  subst hk
  simp [Option.bind_eq_some_iff] at h
  obtain ⟨a, h1, b, h2, h3⟩ := h
  exact ⟨a, b, h1, h2, h3.symm⟩

theorem bwd_binop {v : View} {op : tree.Operator} {ln rn : Spec.Node} {sp : Spec.Span} {k : Nat}
    {id : tree.NodeId} (h : meaning v (k + 1) id = some (.binOp ln op rn sp)) :
    ∃ nd l r, v.nodes[id.val]? = some nd ∧ nd.kind = .Expr (.BinOp l op r) ∧
      meaning v k l = some ln ∧ meaning v k r = some rn ∧ sp = specSpan nd.range := by
  unfold meaning at h
  cases hn : v.nodes[id.val]? with
  | none => simp [hn] at h
  | some nd =>
    rcases nd with ⟨kind, range⟩
    simp only [hn] at h
    cases kind <;> rename_i x <;> cases x <;> simp [Option.bind_eq_some_iff] at h
    obtain ⟨a, h1, b, h2, h3⟩ := h
    subst b
    exact ⟨_, _, _, rfl, rfl, a, h1, rfl⟩

def evOf (nodes : List tree.Node) (id : tree.NodeId) (st : Usize) : check.ExprView :=
  match nodes[id.val]? with
  | some ⟨.Expr (.Constant lit _), _⟩ => .Constant lit
  | some ⟨.Expr (.UnaryOp .USub e), _⟩ => .Negated e
  | some ⟨.Expr (.BinOp l .Add r), _⟩ => .Sum l r st
  | some ⟨.Expr (.BinOp l .Sub r), _⟩ => .Sum l r st
  | _ => .Other

theorem expr_view_ev (h32 : U32.max < Usize.max) (arena : tree.Tree) (id : tree.NodeId) :
    check.expr_view arena id ⦃ ev => ∃ st, ev = evOf arena.nodes.val id st ⦄ := by
  unfold check.expr_view
  step with kind_at_eq h32 as ⟨o, ho⟩
  unfold evOf
  cases hn : arena.nodes.val[id.val]? with
  | none => simp only [ho, hn, Option.map_none, WP.spec_ok]; exact ⟨0#usize, by simp⟩
  | some nd =>
    rcases nd with ⟨kind, range⟩
    simp only [hn, Option.map_some] at ho
    subst ho
    cases kind <;> try (simp only [WP.spec_ok]; exact ⟨0#usize, by simp⟩)
    rename_i ex
    simp only []
    step with start_at_ok h32 as ⟨st⟩
    unfold check.expr_view_of
    cases ex <;> try (simp only [WP.spec_ok]; exact ⟨st, by simp⟩)
    · rename_i l op r
      simp only []
      cases op <;> simp [check.is_add_or_subtract]
    · rename_i op e
      simp only []
      cases op <;> simp [check.is_negation]

theorem is_number_kind_eq (kind : tree.LiteralKind) :
    check.is_number_kind kind ⦃ b => b = true ↔ constantOf kind = some .Number ⦄ := by
  cases kind <;> simp [check.is_number_kind, constantOf]

theorem range_at_eq (h32 : U32.max < Usize.max) (arena : tree.Tree) (id : tree.NodeId)
    (nd : tree.Node) (hn : arena.nodes.val[id.val]? = some nd) :
    check.range_at arena id ⦃ r => r = nd.range ⦄ := by
  unfold check.range_at
  step with widen_spec h32 as ⟨i, hi⟩
  split
  next hlt =>
    have hlt' : i.val < arena.nodes.val.length := by simpa using hlt
    step as ⟨x, hx⟩
    have hn' : arena.nodes.val[i.val]? = some nd := by rw [hi]; exact hn
    rw [List.getElem?_eq_getElem hlt'] at hn'
    rw [hx, Option.some.inj hn']
  next hge =>
    have hge' : arena.nodes.val.length ≤ i.val := by simpa using hge
    have hn' : arena.nodes.val[i.val]? = some nd := by rw [hi]; exact hn
    rw [List.getElem?_eq_none hge'] at hn'
    cases hn'

end seedbed_python.checkpass
