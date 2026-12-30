import Aeneas
import Proofs.Parser.MemoRead
import Proofs.Parser.MemoWrite
import Spec.Actions
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def MemoFits (len count i : Nat) : Memo → Prop
  | .Matched node e => node.val < count ∧ i ≤ e.val ∧ e.val ≤ len
  | .NoMatch => True
  | .Unknown => True

def Room (toks : alloc.vec.Vec token.Token) : Prop :=
  U32.max < Usize.max ∧ toks.val.length + 2 ≤ Usize.max ∧ 3 * toks.val.length ≤ U32.max

def Good (toks : alloc.vec.Vec token.Token) (s : Parser) : Prop :=
  s.tokens = toks ∧ (∀ i (h : i < s.memo.val.length) rule,
    MemoFits toks.val.length s.arena.nodes.val.length i (memoAt s.memo.val[i] rule)) ∧ StorageValid s

structure View where
  nodes : List tree.Node
  lists : List tree.NodeId
  ops : List tree.CmpOperator
  olists : List (Option tree.NodeId)
  ids : List text.TextRange

def treeView (t : tree.Tree) : View := ⟨t.nodes.val, t.lists.val, t.cmp_operators.val, t.optional_lists.val, t.identifiers.val⟩

def viewOf (s : Parser) : View := treeView s.arena

def View.push (v : View) (n : tree.Node) : View := ⟨v.nodes ++ [n], v.lists, v.ops, v.olists, v.ids⟩

def View.Sub (a b : View) : Prop := a.nodes <+: b.nodes ∧ a.lists <+: b.lists ∧ a.ops <+: b.ops ∧
  a.olists <+: b.olists ∧ a.ids <+: b.ids

def View.Big (v : View) : Prop :=
  U32.max < v.nodes.length ∨ U32.max < v.lists.length ∨ U32.max < v.ops.length ∨
    U32.max < v.olists.length ∨ U32.max < v.ids.length

theorem View.Sub.refl (v : View) : v.Sub v :=
  ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩

theorem View.Sub.trans {a b c : View} (h1 : a.Sub b) (h2 : b.Sub c) : a.Sub c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.trans h2.2.2.2.2⟩

theorem View.Sub.push (v : View) (n : tree.Node) : v.Sub (v.push n) :=
  ⟨List.prefix_append _ _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩

def NoPatternsIfFalse (t : tree.Tree) (patterns : Bool) : Prop :=
  patterns = false → ∀ nd ∈ t.nodes.val, ∀ p, nd.kind ≠ .Pattern p

def PatternSafe (s : Parser) : Prop := NoPatternsIfFalse s.arena s.patterns

theorem PatternSafe.transfer {s s' : Parser} (ha : s'.arena = s.arena)
    (hb : s'.patterns = s.patterns) : PatternSafe s → PatternSafe s' := by
  simp only [PatternSafe, ha, hb, imp_self]

structure Grow (s s' : Parser) : Prop where
  length : s'.memo.val.length = s.memo.val.length
  view : (viewOf s).Sub (viewOf s')
  preserve : PatternSafe s → PatternSafe s'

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

theorem Grow.refl (s : Parser) : Grow s s := ⟨rfl, View.Sub.refl _, id⟩

theorem Grow.trans {s1 s2 s3 : Parser} (h1 : Grow s1 s2) (h2 : Grow s2 s3) : Grow s1 s3 :=
  ⟨h2.1.trans h1.1, h1.2.trans h2.2, fun h => h2.preserve (h1.preserve h)⟩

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
theorem token_at_spec (s : Parser) (pos : Usize) (h : pos.val < s.tokens.val.length) :
    token_at s pos ⦃ t => t = s.tokens.val[pos.val] ⦄ := by
  unfold token_at
  step*

theorem at_discriminant_spec (s : Parser) (pos : Usize) (k : token.TokenKind) :
    parser.«at» s pos k ⦃ b => b = true ↔ ∃ h : pos.val < s.tokens.val.length,
      (s.tokens.val[pos.val]).kind.read_discriminant = k.read_discriminant ⦄ := by
  unfold parser.«at»
  dsimp only
  split
  · rename_i hlt
    step*
    subst_vars
    simp only [token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq, WP.spec_ok, decide_eq_true_eq]
    exact ⟨fun h => ⟨by scalar_tac, h⟩, fun ⟨_, h⟩ => h⟩
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_exists]
    intro h
    scalar_tac

theorem at_kind_spec (s : Parser) (pos : Usize) (k : token.TokenKind)
    (hk : ∀ k', k'.read_discriminant = k.read_discriminant ↔ k' = k) :
    parser.«at» s pos k ⦃ b => b = true ↔
      ∃ h : pos.val < s.tokens.val.length, (s.tokens.val[pos.val]).kind = k ⦄ := by
  simpa only [hk] using at_discriminant_spec s pos k

@[step]
theorem at_spec (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (kind : token.TokenKind) (hg : Good toks s) :
    parser.«at» s pos kind ⦃ b => b = true → pos.val < toks.val.length ⦄ := by
  apply WP.spec_mono (at_discriminant_spec s pos kind)
  intro b hb h
  obtain ⟨hlt, _⟩ := hb.mp h
  rw [← hg.1]
  exact hlt

@[step]
theorem start_offset_spec (s : Parser) (pos : Usize) : start_offset s pos ⦃ _ => True ⦄ := by
  unfold start_offset
  dsimp only
  split
  · step*
  · simp

def loopIdx (v : List token.Token) : Nat → Nat
  | 0 => 0
  | 1 => 1
  | m + 2 =>
    match v[m + 1]? with
    | some t => if Spec.isLayoutKind t.kind then loopIdx v (m + 1) else m + 2
    | none => loopIdx v (m + 1)

@[step]
theorem is_layout_spec (k : token.TokenKind) : is_layout k ⦃ b => b = Spec.isLayoutKind k ⦄ := by
  unfold is_layout
  cases k <;> simp [token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq, token.TokenKind.read_discriminant,
    Spec.isLayoutKind]

theorem last_solid_end_loop_spec (v : alloc.vec.Vec token.Token) (index : Usize)
    (h : index.val ≤ v.val.length) :
    last_solid_end_loop v index ⦃ r => r.val = loopIdx v.val index.val ⦄ := by
  unfold last_solid_end_loop
  split
  · rename_i hgt
    obtain ⟨m, hm⟩ : ∃ m, index.val = m + 2 := ⟨index.val - 2, by scalar_tac⟩
    step as ⟨i, hi⟩
    step as ⟨t, ht⟩
    step as ⟨b, hb⟩
    have hi' : i.val = m + 1 := by scalar_tac
    have hv : v.val[m + 1]? = some t := by
      rw [← hi', ht]
      exact List.getElem?_eq_getElem (by scalar_tac)
    have hlay : Spec.isLayoutKind t.kind = b := hb.symm
    by_cases hl : b = true
    · simp only [hl, ↓reduceIte]
      step with last_solid_end_loop_spec v i (by scalar_tac) as ⟨r, hr⟩
      rw [hr, hi', hm]
      simp only [loopIdx, hv, hlay, hl, ↓reduceIte]
    · have hf : b = false := by simpa using hl
      simp only [hf, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      rw [hm]
      simp only [loopIdx, hv, hlay, hf, Bool.false_eq_true, ↓reduceIte]
  · rename_i hle
    simp only [WP.spec_ok]
    have hm : index.val = 0 ∨ index.val = 1 := by scalar_tac
    rcases hm with hm | hm <;> simp [hm, loopIdx]
termination_by index.val
decreasing_by scalar_decr_tac

theorem start_offset_val (s : Parser) (pos : Usize) :
    start_offset s pos ⦃ v => v.val = (s.tokens.val[pos.val]?.map (fun t => t.range.start.val)).getD 0 ⦄ := by
  unfold start_offset
  dsimp only
  split
  · step*
    rename_i hlt
    have hlt' : pos.val < s.tokens.val.length := by scalar_tac
    simp [List.getElem?_eq_getElem hlt', t_post]
  · rename_i hn
    simp only [WP.spec_ok]
    have : s.tokens.val.length ≤ pos.val := by scalar_tac
    simp [List.getElem?_eq_none this]

theorem loopIdx_le (v : List token.Token) : ∀ q, loopIdx v q ≤ q
  | 0 => Nat.le_refl _
  | 1 => Nat.le_refl _
  | m + 2 => by
    unfold loopIdx
    split
    · split
      · exact Nat.le_succ_of_le (loopIdx_le v (m + 1))
      · exact Nat.le_refl _
    · exact Nat.le_succ_of_le (loopIdx_le v (m + 1))

def solidStop (v : List token.Token) (q start : Nat) : Nat :=
  if loopIdx v (min q v.length) = 0 then (v[start]?.map (fun t => t.range.start.val)).getD 0
  else (v[loopIdx v (min q v.length) - 1]?.map (fun t => t.range.«end».val)).getD 0

theorem last_solid_end_exact (s : Parser) (e start : Usize) :
    last_solid_end s e start ⦃ r => r.val = solidStop s.tokens.val e.val start.val ⦄ := by
  unfold last_solid_end
  have hl := alloc.vec.Vec.len_val s.tokens
  have hlen : s.tokens.length = s.tokens.val.length := rfl
  dsimp only
  rw [show (if e ≤ s.tokens.len then ok e else ok s.tokens.len : Result Usize) =
    ok (if e ≤ s.tokens.len then e else s.tokens.len) by split <;> rfl]
  have hmin : (if e ≤ s.tokens.len then e else s.tokens.len).val = min e.val s.tokens.val.length := by
    split <;> scalar_tac
  step with last_solid_end_loop_spec s.tokens _ (by rw [hmin]; scalar_tac) as ⟨i1, hi1⟩
  rw [hmin] at hi1
  split
  · rename_i hz
    have : i1.val = 0 := by scalar_tac
    step with start_offset_val s start as ⟨r, hr⟩
    simp only [solidStop, ← hi1, this, ↓reduceIte, hr]
  · rename_i hz
    have hnz : i1.val ≠ 0 := by scalar_tac
    have hlt : i1.val ≤ s.tokens.val.length := by
      have := loopIdx_le s.tokens.val (min e.val s.tokens.val.length)
      scalar_tac
    step as ⟨i2, hi2⟩
    step as ⟨t, ht⟩
    have hi2' : i2.val = i1.val - 1 := by scalar_tac
    have hlt2 : i1.val - 1 < s.tokens.val.length := by scalar_tac
    simp only [solidStop, ← hi1, hnz, ↓reduceIte]
    rw [← hi2', List.getElem?_eq_getElem (by rw [hi2']; exact hlt2)]
    simp [ht]

@[step]
theorem last_solid_end_spec (s : Parser) (e start : Usize) :
    last_solid_end s e start ⦃ _ => True ⦄ :=
  WP.spec_mono (last_solid_end_exact s e start) (fun _ _ => trivial)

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
theorem matched_spec {T : Type} (value : T) (e : Usize) :
    matched value e ⦃ r => r = .Ok (some ⟨value, e⟩) ⦄ := by
  simp [matched]

@[step]
theorem memo_get_spec (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (rule : Memoized) (hg : Good toks s) :
    memo_get s pos rule ⦃ m => MemoFits toks.val.length s.arena.nodes.val.length pos.val m ⦄ := by
  step with memo_get_exact as ⟨entry, h, hbad⟩
  by_cases hp : pos.val < s.memo.val.length
  · rw [h hp]
    exact hg.2.1 pos.val hp rule
  · rw [hbad (Nat.le_of_not_lt hp)]
    trivial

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
    (ht : s'.tokens = s.tokens) (ho : s'.openers = s.openers) (hm : s'.memo = s.memo)
    (hn : s.arena.nodes.val.length ≤ s'.arena.nodes.val.length) : Good toks s' := by
  refine ⟨ht.trans h.1, ?_, ⟨by rw [hm]; exact h.2.2.memo, by rw [ht, ho]; exact h.2.2.openers⟩⟩
  intro i hi rule
  have hi' : i < s.memo.val.length := by rw [← hm]; exact hi
  have e : (s'.memo.val)[i]'hi = (s.memo.val)[i]'hi' := by simp only [hm]
  rw [e]
  exact (h.2.1 i hi' rule).mono hn

theorem MemoFits.stored {len count i : Nat} {e : Memo} (h : MemoFits len count i e) :
    MemoFits len count i (seedbed_python.parser.stored e) := by
  cases e with
  | Unknown | NoMatch => trivial
  | Matched n e =>
    simp only [seedbed_python.parser.stored]
    split
    · exact h
    · trivial

@[step]
theorem memo_put_spec (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (rule : Memoized) (e : Memo) (hg : Good toks s)
    (he : MemoFits toks.val.length s.arena.nodes.val.length pos.val e) :
    memo_put s pos rule e ⦃ s' => Good toks s' ∧ Grow s s' ∧ s'.arena = s.arena ⦄ := by
  step with memo_put_stored s pos rule e hg.2.2 as ⟨s', ht, ha, hb, hv, hl, hu⟩
  refine ⟨⟨ht.trans hg.1, ?_, hv⟩, ⟨hl, ?_, PatternSafe.transfer ha hb⟩, ha⟩
  · intro i hi r
    rw [hu i hi r, ha]
    split
    · rename_i h
      rw [h.1]
      exact he.stored
    · exact hg.2.1 i _ r
  · rw [show viewOf s' = viewOf s by simp only [viewOf, ha]]
    exact View.Sub.refl _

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

def patternMark (old : Bool) (k : tree.NodeKind) : Bool :=
  match k with
  | .Pattern _ => true
  | _ => old

theorem track_pattern_eq (old : Bool) (k : tree.NodeKind) :
    action.track_pattern old k = ok (patternMark old k) := by
  cases k <;> simp [action.track_pattern, patternMark]

theorem patternMark_false {old : Bool} {k : tree.NodeKind} (h : patternMark old k = false) :
    old = false ∧ ∀ p, k ≠ .Pattern p := by
  cases k <;> simp_all [patternMark]

theorem push_post (toks : alloc.vec.Vec token.Token) (s : Parser) (n : tree.Node) (hg : Good toks s)
    (r : core.result.Result tree.NodeId error.ParseError) (t' : tree.Tree)
    (h : (r = .Err .TooLarge ∧ t' = s.arena ∧ U32.max < s.arena.nodes.val.length) ∨
      ∃ id, r = .Ok id ∧ id.val = s.arena.nodes.val.length ∧ treeView t' = (treeView s.arena).push n) :
    Good toks { s with arena := t', patterns := patternMark s.patterns n.kind } ∧
      Grow s { s with arena := t', patterns := patternMark s.patterns n.kind } ∧
      ∀ id, r = .Ok id → id.val < t'.nodes.val.length := by
  rcases h with ⟨rfl, rfl, _⟩ | ⟨id, rfl, hid, hv⟩
  · refine ⟨Good.more hg rfl rfl rfl (Nat.le_refl _), ⟨rfl, View.Sub.refl _, ?_⟩, fun id h => by cases h⟩
    intro safe hfalse
    exact safe (patternMark_false hfalse).1
  · have hn := treeView_nodes hv
    refine ⟨Good.more hg rfl rfl rfl (by simp [hn]), ⟨rfl, ?_, ?_⟩, ?_⟩
    · show View.Sub (treeView s.arena) (treeView t')
      rw [hv]
      exact View.Sub.push _ _
    · intro safe hfalse nd hnd
      obtain ⟨hold, hnew⟩ := patternMark_false hfalse
      change nd ∈ t'.nodes.val at hnd
      rw [hn, List.mem_append, List.mem_singleton] at hnd
      rcases hnd with hnd | rfl
      · exact safe hold nd hnd
      · exact hnew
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
  rw [track_pattern_eq, bind_ok]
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
