import Aeneas
import SeedbedPython.Funs
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def memoAt (row : MemoRow) : Memoized → Memo
  | .SimpleStmt => row.simple_stmt
  | .StarExpression => row.star_expression
  | .Expression => row.expression
  | .Disjunction => row.disjunction
  | .Conjunction => row.conjunction
  | .Inversion => row.inversion
  | .Factor => row.factor
  | .AwaitPrimary => row.await_primary
  | .BitwiseOr => row.bitwise_or
  | .BitwiseXor => row.bitwise_xor
  | .BitwiseAnd => row.bitwise_and
  | .ShiftExpr => row.shift_expr
  | .Sum => row.sum
  | .Term => row.term
  | .Primary => row.primary

def MemoFits (len count i : Nat) : Memo → Prop
  | .Matched node e => node.val < count ∧ i ≤ e.val ∧ e.val ≤ len
  | .NoMatch => True
  | .Unknown => True

def Room (toks : alloc.vec.Vec token.Token) : Prop :=
  U32.max < Usize.max ∧ toks.val.length + 2 ≤ Usize.max

def Good (toks : alloc.vec.Vec token.Token) (s : Parser) : Prop :=
  s.tokens = toks ∧ ∀ i (h : i < s.memo.val.length) rule,
    MemoFits toks.val.length s.arena.nodes.val.length i (memoAt s.memo.val[i] rule)

structure View where
  nodes : List tree.Node
  lists : List tree.NodeId
  ops : List tree.CmpOperator

def treeView (t : tree.Tree) : View := ⟨t.nodes.val, t.lists.val, t.cmp_operators.val⟩

def viewOf (s : Parser) : View := treeView s.arena

def View.push (v : View) (n : tree.Node) : View := ⟨v.nodes ++ [n], v.lists, v.ops⟩

def View.Sub (a b : View) : Prop := a.nodes <+: b.nodes ∧ a.lists <+: b.lists ∧ a.ops <+: b.ops

def View.Big (v : View) : Prop :=
  U32.max < v.nodes.length ∨ U32.max < v.lists.length ∨ U32.max < v.ops.length

theorem View.Sub.refl (v : View) : v.Sub v :=
  ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩

theorem View.Sub.trans {a b c : View} (h1 : a.Sub b) (h2 : b.Sub c) : a.Sub c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

theorem View.Sub.push (v : View) (n : tree.Node) : v.Sub (v.push n) :=
  ⟨List.prefix_append _ _, List.prefix_refl _, List.prefix_refl _⟩

def Grow (s s' : Parser) : Prop :=
  s'.memo.val.length = s.memo.val.length ∧ (viewOf s).Sub (viewOf s')

def HitOk (toks : alloc.vec.Vec token.Token) (pos : Usize) (s : Parser) :
    core.result.Result (Option (Hit tree.NodeId)) error.ParseError → Prop
  | .Ok (some hit) => pos.val ≤ hit.«end».val ∧ hit.«end».val ≤ toks.val.length ∧
    hit.value.val < s.arena.nodes.val.length
  | .Ok none => True
  | .Err _ => True

def HitEnd {T : Type} (toks : alloc.vec.Vec token.Token) (pos : Usize) :
    core.result.Result (Option (Hit T)) error.ParseError → Prop
  | .Ok (some hit) => pos.val ≤ hit.«end».val ∧ hit.«end».val ≤ toks.val.length
  | .Ok none => True
  | .Err _ => True

def Post (toks : alloc.vec.Vec token.Token) (pos : Usize) (s : Parser)
    (out : core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) : Prop :=
  Good toks out.2 ∧ Grow s out.2 ∧ HitOk toks pos out.2 out.1

theorem Grow.refl (s : Parser) : Grow s s := ⟨rfl, View.Sub.refl _⟩

theorem Grow.trans {s1 s2 s3 : Parser} (h1 : Grow s1 s2) (h2 : Grow s2 s3) : Grow s1 s3 :=
  ⟨h2.1.trans h1.1, h1.2.trans h2.2⟩

theorem HitOk.mono {toks : alloc.vec.Vec token.Token} {pos : Usize} {s s' : Parser}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (h : HitOk toks pos s r) (g : Grow s s') : HitOk toks pos s' r := by
  match r with
  | .Ok (some hit) => exact ⟨h.1, h.2.1, Nat.lt_of_lt_of_le h.2.2 g.2.1.length_le⟩
  | .Ok none => trivial
  | .Err _ => trivial

theorem HitOk.shift {toks : alloc.vec.Vec token.Token} {pos i : Usize} {s : Parser}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (h : HitOk toks i s r) (hp : pos.val ≤ i.val) : HitOk toks pos s r := by
  match r with
  | .Ok (some hit) => exact ⟨Nat.le_trans hp h.1, h.2⟩
  | .Ok none => trivial
  | .Err _ => trivial

theorem Post.stay {toks : alloc.vec.Vec token.Token} {pos : Usize} {s : Parser}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hg : Good toks s) (hr : HitOk toks pos s r) : Post toks pos s (r, s) :=
  ⟨hg, Grow.refl s, hr⟩

theorem Post.after {toks : alloc.vec.Vec token.Token} {pos : Usize} {s s1 : Parser}
    {out : core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser}
    (g : Grow s s1) (h : Post toks pos s1 out) : Post toks pos s out :=
  ⟨h.1, g.trans h.2.1, h.2.2⟩

theorem Post.keep {toks : alloc.vec.Vec token.Token} {pos : Usize} {s s1 : Parser}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    {r1 : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (h : Post toks pos s (r1, s1)) (hr : HitOk toks pos s1 r) : Post toks pos s (r, s1) :=
  ⟨h.1, h.2.1, hr⟩

@[step]
theorem at_spec (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (kind : token.TokenKind) (hg : Good toks s) :
    parser.«at» s pos kind ⦃ b => b = true → pos.val < toks.val.length ⦄ := by
  unfold parser.«at»
  dsimp only
  split
  · rename_i hlt
    step*
    simp only [token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq, WP.spec_ok]
    exact fun _ => by rw [← hg.1]; scalar_tac
  · simp

@[step]
theorem start_offset_spec (s : Parser) (pos : Usize) : start_offset s pos ⦃ _ => True ⦄ := by
  unfold start_offset
  dsimp only
  split
  · step*
  · simp

@[step]
theorem end_offset_spec (s : Parser) (start e : Usize) : end_offset s start e ⦃ _ => True ⦄ := by
  unfold end_offset
  split
  · dsimp only
    split
    · step*
    · step*
  · step*

@[step]
theorem descend_spec (s : Parser) (pos : Usize) (budget : Usize) :
    descend s pos budget ⦃ r => ∀ v, r = .Ok v → v.val + 1 = budget.val ⦄ := by
  unfold descend
  split
  · step*
  · step*

@[step]
theorem no_match_spec (T : Type) : no_match T ⦃ r => r = .Ok none ⦄ := by
  simp [no_match]

@[step]
theorem not_yet_spec (T : Type) : not_yet T ⦃ r => r = .Ok none ⦄ := by
  simp [not_yet, no_match]

@[step]
theorem matched_spec {T : Type} (value : T) (e : Usize) :
    matched value e ⦃ r => r = .Ok (some ⟨value, e⟩) ⦄ := by
  simp [matched]

@[step]
theorem memo_get_spec (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (rule : Memoized) (hg : Good toks s) :
    memo_get s pos rule ⦃ m => MemoFits toks.val.length s.arena.nodes.val.length pos.val m ⦄ := by
  unfold memo_get
  dsimp only
  split
  · step*
    rename_i h
    have := hg.2 pos.val (by scalar_tac) rule
    cases rule <;> simp_all [row_get, memoAt]
  · simp [MemoFits]

def memoRes : Memo → core.result.Result (Option (Hit tree.NodeId)) error.ParseError
  | .Matched node e => .Ok (some ⟨node, e⟩)
  | .NoMatch => .Ok none
  | .Unknown => .Ok none

@[step]
theorem memo_found_spec (e : Memo) : memo_found e ⦃ r => r = memoRes e ⦄ := by
  unfold memo_found
  cases e <;> simp [no_match, matched, memoRes]

theorem hitOk_memoRes {toks : alloc.vec.Vec token.Token} {pos : Usize} {s : Parser} {e : Memo}
    (h : MemoFits toks.val.length s.arena.nodes.val.length pos.val e) : HitOk toks pos s (memoRes e) := by
  cases e with
  | Matched node e => exact ⟨h.2.1, h.2.2, h.1⟩
  | NoMatch => trivial
  | Unknown => trivial

theorem MemoFits.mono {len count count' i : Nat} {e : Memo} (h : MemoFits len count i e)
    (hc : count ≤ count') : MemoFits len count' i e := by
  cases e with
  | Matched node e => exact ⟨Nat.lt_of_lt_of_le h.1 hc, h.2⟩
  | NoMatch => trivial
  | Unknown => trivial

theorem Good.more {toks : alloc.vec.Vec token.Token} {s s' : Parser} (h : Good toks s)
    (ht : s'.tokens = s.tokens) (hm : s'.memo = s.memo)
    (hn : s.arena.nodes.val.length ≤ s'.arena.nodes.val.length) : Good toks s' := by
  refine ⟨ht.trans h.1, ?_⟩
  intro i hi rule
  have hi' : i < s.memo.val.length := by rw [← hm]; exact hi
  have e : (s'.memo.val)[i]'hi = (s.memo.val)[i]'hi' := by simp only [hm]
  rw [e]
  exact (h.2 i hi' rule).mono hn

@[step]
theorem row_put_spec (P : Memo → Prop) (row : MemoRow) (rule : Memoized) (e : Memo)
    (hrow : ∀ r, P (memoAt row r)) (he : P e) :
    row_put row rule e ⦃ row' => ∀ r, P (memoAt row' r) ⦄ := by
  unfold row_put
  cases rule <;> simp only [WP.spec_ok] <;> intro r <;> cases r <;> simp_all [memoAt]
  all_goals first
    | exact hrow .SimpleStmt | exact hrow .StarExpression | exact hrow .Expression
    | exact hrow .Disjunction | exact hrow .Conjunction | exact hrow .Inversion
    | exact hrow .Factor | exact hrow .AwaitPrimary | exact hrow .BitwiseOr
    | exact hrow .BitwiseXor | exact hrow .BitwiseAnd | exact hrow .ShiftExpr
    | exact hrow .Sum | exact hrow .Term | exact hrow .Primary

@[step]
theorem memo_put_spec (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (rule : Memoized) (e : Memo) (hg : Good toks s)
    (he : MemoFits toks.val.length s.arena.nodes.val.length pos.val e) :
    memo_put s pos rule e ⦃ s' => Good toks s' ∧ Grow s s' ∧ s'.arena = s.arena ⦄ := by
  unfold memo_put
  dsimp only
  split
  · rename_i hlt
    step as ⟨mr, hmr⟩
    step with row_put_spec (MemoFits toks.val.length s.arena.nodes.val.length pos.val) mr rule e
      (by rw [hmr]; exact fun r => hg.2 pos.val (by scalar_tac) r) he as ⟨mr1, hmr1⟩
    step as ⟨x, back, hx, hback⟩
    subst hback
    refine ⟨⟨hg.1, ?_⟩, ⟨by simp, View.Sub.refl _⟩⟩
    intro i hi rule'
    simp only [alloc.vec.Vec.set_val_eq, List.length_set] at hi ⊢
    rw [List.getElem_set]
    split
    · rename_i heq
      subst heq
      exact hmr1 rule'
    · exact hg.2 i hi rule'
  · simp only [WP.spec_ok]
    exact ⟨hg, Grow.refl s, by trivial⟩

@[step]
theorem remember_spec (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (rule : Memoized) (found : Option (Hit tree.NodeId)) (hg : Good toks s)
    (hf : HitOk toks pos s (.Ok found)) :
    remember s pos rule found ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold remember
  cases found with
  | none =>
    step*
    · trivial
    · subst r_post
      exact ⟨state1_post, state1_post1, trivial⟩
  | some hit =>
    step*
    · exact ⟨hf.2.2, hf.1, hf.2.1⟩
    · subst r_post
      refine ⟨state1_post, state1_post1, ?_⟩
      simp only [HitOk]
      rw [state1_post2]
      exact hf

theorem treeView_nodes {t t' : tree.Tree} {n : tree.Node} (h : treeView t' = (treeView t).push n) :
    t'.nodes.val = t.nodes.val ++ [n] :=
  congrArg View.nodes h

theorem viewOf_nodes {s s' : Parser} {n : tree.Node} (h : viewOf s' = (viewOf s).push n) :
    s'.arena.nodes.val = s.arena.nodes.val ++ [n] :=
  congrArg View.nodes h

@[step]
theorem tree_push_spec (t : tree.Tree) (n : tree.Node) (h32 : U32.max < Usize.max) :
    tree.Tree.push t n ⦃ r t' => (r = .Err .TooLarge ∧ t' = t ∧ U32.max < t.nodes.val.length) ∨
      ∃ id, r = .Ok id ∧ id.val = t.nodes.val.length ∧ treeView t' = (treeView t).push n ⦄ := by
  unfold tree.Tree.push
  step as ⟨r, hr1, hr2⟩
  cases r with
  | Ok index =>
    simp only []
    have hle : t.nodes.len.val ≤ U32.max := by
      by_contra hc'
      have h2 := hr2 (by scalar_tac)
      cases h2
    obtain ⟨x, hx, hxv⟩ := hr1 hle
    injection hx with hx
    subst hx
    step as ⟨v, hv⟩
    refine Or.inr ⟨index, rfl, by scalar_tac, ?_⟩
    simp only [treeView, View.push, hv]
  | Err e =>
    simp only [WP.spec_ok]
    refine Or.inl ⟨rfl, rfl, ?_⟩
    by_contra hc'
    obtain ⟨x, hx, _⟩ := hr1 (by scalar_tac)
    cases hx

@[step]
theorem node_range_spec (s : Parser) (start e : Usize) : action.node_range s start e ⦃ _ => True ⦄ := by
  unfold action.node_range
  step*

theorem push_post (toks : alloc.vec.Vec token.Token) (s : Parser) (n : tree.Node) (hg : Good toks s)
    (r : core.result.Result tree.NodeId error.ParseError) (t' : tree.Tree)
    (h : (r = .Err .TooLarge ∧ t' = s.arena ∧ U32.max < s.arena.nodes.val.length) ∨
      ∃ id, r = .Ok id ∧ id.val = s.arena.nodes.val.length ∧ treeView t' = (treeView s.arena).push n) :
    Good toks { s with arena := t' } ∧ Grow s { s with arena := t' } ∧
      ∀ id, r = .Ok id → id.val < t'.nodes.val.length := by
  rcases h with ⟨rfl, rfl, _⟩ | ⟨id, rfl, hid, hv⟩
  · exact ⟨hg, Grow.refl s, fun id h => by cases h⟩
  · have hn := treeView_nodes hv
    refine ⟨Good.more hg rfl rfl (by simp [hn]), ⟨rfl, ?_⟩, ?_⟩
    · show View.Sub (treeView s.arena) (treeView t')
      rw [hv]
      exact View.Sub.push _ _
    · intro id' h
      injection h with h
      subst h
      simp [hn, hid]

@[step]
theorem add_node_spec (toks : alloc.vec.Vec token.Token) (s : Parser) (kind : tree.NodeKind)
    (start e : Usize) (hg : Good toks s) (hroom : Room toks) :
    action.add_node s kind start e ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ id, r = .Ok id → id.val < s'.arena.nodes.val.length ⦄ := by
  unfold action.add_node
  step as ⟨range⟩
  step with tree_push_spec s.arena _ hroom.1 as ⟨r, t', h⟩
  exact push_post toks s _ hg r t' h

def unbranch {T E : Type} :
    core.ops.control_flow.ControlFlow (core.result.Result Never E) T → core.result.Result T E
  | .Continue v => .Ok v
  | .Break (.Ok x) => nomatch x
  | .Break (.Err e) => .Err e

attribute [-step] core.result.Result.Insts.CoreOpsTry.branch.step_spec

@[step]
theorem branch_spec {T E : Type} (r : core.result.Result T E) :
    core.result.Result.Insts.CoreOpsTry.branch r ⦃ cf => r = unbranch cf ⦄ := by
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch, unbranch]

def resErr {E : Type} : core.result.Result Never E → E
  | .Ok x => nomatch x
  | .Err e => e

@[step]
theorem from_residual_spec (T : Type) {E : Type} (x : core.result.Result Never E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) x ⦃ r => r = .Err (resErr x) ⦄ := by
  cases x with
  | Ok x => exact nomatch x
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, resErr]

syntax "grow_chain" : tactic
macro_rules
  | `(tactic| grow_chain) => `(tactic| first
    | exact Grow.refl _
    | assumption
    | exact Grow.trans (by assumption) (by grow_chain))

macro "close_post" : tactic => `(tactic| (refine ⟨by assumption, by grow_chain, ?_⟩; first
  | assumption
  | exact HitOk.mono (by assumption) (by grow_chain)
  | exact HitOk.shift (by assumption) (by scalar_tac)
  | (simp_all [HitOk, HitEnd, unbranch, MemoFits, memoRes]; done)
  | (simp_all [HitOk, HitEnd, unbranch, MemoFits, memoRes]; and_intros <;> scalar_tac)
  | (intro q hq; simp_all [HitOk, HitEnd, unbranch, MemoFits, memoRes]; and_intros <;> scalar_tac)))

end seedbed_python.parser
