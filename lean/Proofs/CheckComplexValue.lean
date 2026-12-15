import Proofs.CheckComplexExpr
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

open parser

theorem evOf_const {nodes : List tree.Node} {id : tree.NodeId} {st : Usize} {lit : tree.Literal}
    (h : evOf nodes id st = .Constant lit) :
    ∃ nd x, nodes[id.val]? = some nd ∧ nd.kind = .Expr (.Constant lit x) := by
  unfold evOf at h
  split at h <;> simp at h
  rename_i x r hn
  subst h
  exact ⟨_, _, hn, rfl⟩

theorem evOf_neg {nodes : List tree.Node} {id : tree.NodeId} {st : Usize} {e : tree.NodeId}
    (h : evOf nodes id st = .Negated e) :
    ∃ nd, nodes[id.val]? = some nd ∧ nd.kind = .Expr (.UnaryOp .USub e) := by
  unfold evOf at h
  split at h <;> simp at h
  rename_i r hn
  subst h
  exact ⟨_, hn, rfl⟩

theorem evOf_sum {nodes : List tree.Node} {id : tree.NodeId} {st s : Usize} {l r : tree.NodeId}
    (h : evOf nodes id st = .Sum l r s) :
    ∃ nd op, nodes[id.val]? = some nd ∧ nd.kind = .Expr (.BinOp l op r) ∧
      Spec.Check.isAddOrSub op = true := by
  unfold evOf at h
  split at h <;> simp at h
  · rename_i l' r' x hn
    obtain ⟨rfl, rfl, -⟩ := h
    exact ⟨_, _, hn, rfl, rfl⟩
  · rename_i l' r' x hn
    obtain ⟨rfl, rfl, -⟩ := h
    exact ⟨_, _, hn, rfl, rfl⟩

theorem evOf_of_node {nodes : List tree.Node} {id : tree.NodeId} {nd : tree.Node} (st : Usize)
    (hn : nodes[id.val]? = some nd) :
    (∀ lit x, nd.kind = .Expr (.Constant lit x) → evOf nodes id st = .Constant lit) ∧
    (∀ e, nd.kind = .Expr (.UnaryOp .USub e) → evOf nodes id st = .Negated e) ∧
    (∀ l r op, nd.kind = .Expr (.BinOp l op r) → Spec.Check.isAddOrSub op = true →
      evOf nodes id st = .Sum l r st) ∧
    (∀ op e, nd.kind = .Expr (.UnaryOp op e) → op ≠ .USub → evOf nodes id st = .Other) := by
  rcases nd with ⟨kind, range⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lit x hk
    simp only at hk
    subst hk
    simp [evOf, hn]
  · intro e hk
    simp only at hk
    subst hk
    simp [evOf, hn]
  · intro l r op hk hop
    simp only at hk
    subst hk
    cases op <;> simp_all [evOf, Spec.Check.isAddOrSub]
  · intro op e hk hop
    simp only at hk
    subst hk
    cases op <;> simp_all [evOf]

theorem is_number_with_eq (h32 : U32.max < Usize.max) (source : Slice U8) (arena : tree.Tree)
    (id : tree.NodeId) (imag : Bool) (n : Spec.Node) (k : Nat)
    (hm : meaning (treeView arena) k id = some n) :
    check.is_number_with source arena id imag ⦃ b =>
      b = Spec.Check.isNumberWith (specSrc source) imag n ⦄ := by
  cases k with
  | zero => simp [meaning] at hm
  | succ k0 =>
  unfold check.is_number_with
  step with expr_view_ev h32 arena id as ⟨ev, st, hev⟩
  subst hev
  by_cases hc : ∃ c sp, n = .constant c sp
  · obtain ⟨c, sp, rfl⟩ := hc
    obtain ⟨nd, lit, x, hn, hk, hlc, hsp⟩ := bwd_const_span hm
    have hn' : arena.nodes.val[id.val]? = some nd := hn
    rw [(evOf_of_node st hn').1 lit x hk]
    dsimp only
    step with is_number_kind_eq lit.kind as ⟨b, hb⟩
    split
    next hbt =>
      subst hbt
      have hnum : c = .Number := by
        have := hb.1 rfl
        rw [hlc] at this
        exact (Option.some.inj this).symm.symm
      subst hnum
      step with range_at_eq h32 arena id nd hn' as ⟨r, hr⟩
      subst hr
      step with is_imaginary_eq source nd.range as ⟨b1, hb1⟩
      subst hsp
      simp only [Spec.Check.isNumberWith, hb1]
      generalize Spec.Check.isImaginary (specSrc source) (specSpan nd.range) = q
      cases imag <;> cases q <;> rfl
    next hbf =>
      have hbf' : b = false := by simpa using hbf
      subst hbf'
      have hne : c ≠ .Number := by
        intro hcn
        subst hcn
        have := hb.2 hlc
        cases this
      cases c <;> simp_all [Spec.Check.isNumberWith]
  · have hf : Spec.Check.isNumberWith (specSrc source) imag n = false := by
      cases n <;> simp_all [Spec.Check.isNumberWith]
    rw [hf]
    cases hev' : evOf arena.nodes.val id st with
    | Constant lit =>
      exfalso
      obtain ⟨nd, x, hn, hk⟩ := evOf_const hev'
      obtain ⟨c, -, hn2⟩ := fwd_const_span (v := treeView arena) hn hk hm
      exact hc ⟨c, _, hn2⟩
    | _ => simp

theorem is_real_part_eq (h32 : U32.max < Usize.max) (source : Slice U8) (arena : tree.Tree)
    (id : tree.NodeId) (n : Spec.Node) (k : Nat)
    (hm : meaning (treeView arena) k id = some n) :
    check.is_real_part source arena id ⦃ b =>
      b = Spec.Check.isRealPart (specSrc source) n ⦄ := by
  cases k with
  | zero => simp [meaning] at hm
  | succ k0 =>
  unfold check.is_real_part
  step with expr_view_ev h32 arena id as ⟨ev, st, hev⟩
  subst hev
  cases hev' : evOf arena.nodes.val id st with
  | Constant lit =>
    obtain ⟨nd, x, hn, hk⟩ := evOf_const hev'
    obtain ⟨c, -, hn2⟩ := fwd_const_span (v := treeView arena) hn hk hm
    subst hn2
    dsimp only
    step with is_number_with_eq h32 source arena id false _ _ hm as ⟨b, hb⟩
    simp [Spec.Check.isRealPart, hb]
  | Negated e =>
    obtain ⟨nd, hn, hk⟩ := evOf_neg hev'
    obtain ⟨en, hen, hn2⟩ := fwd_unary (v := treeView arena) hn hk hm
    subst hn2
    dsimp only
    step with is_number_with_eq h32 source arena e false _ _ hen as ⟨b, hb⟩
    simp [Spec.Check.isRealPart, hb]
  | Sum l r s =>
    obtain ⟨nd, op, hn, hk, hop⟩ := evOf_sum hev'
    obtain ⟨ln, rn, -, -, hn2⟩ := fwd_binop (v := treeView arena) hn hk hm
    subst hn2
    simp [Spec.Check.isRealPart, Spec.Check.isNumberWith]
  | Other =>
    simp only [WP.spec_ok]
    cases n with
    | constant c sp =>
      obtain ⟨nd, lit, x, hn, hk, -⟩ := bwd_const_span hm
      have hn' : arena.nodes.val[id.val]? = some nd := hn
      have := (evOf_of_node st hn').1 lit x hk
      rw [hev'] at this
      cases this
    | unaryOp op e sp =>
      obtain ⟨nd, e', hn, hk, hen, -⟩ := bwd_unary hm
      have hn' : arena.nodes.val[id.val]? = some nd := hn
      cases op
      · simp [Spec.Check.isRealPart, Spec.Check.isNumberWith]
      · simp [Spec.Check.isRealPart, Spec.Check.isNumberWith]
      · simp [Spec.Check.isRealPart, Spec.Check.isNumberWith]
      · have := (evOf_of_node st hn').2.1 e' hk
        rw [hev'] at this
        cases this
    | _ => simp [Spec.Check.isRealPart, Spec.Check.isNumberWith]

end seedbed_python.checkpass
