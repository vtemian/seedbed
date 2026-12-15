import Proofs.Parser.LiteralPatternMv
import Proofs.Parser.TokenAlt
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def QT (toks : alloc.vec.Vec token.Token) (mk : Spec.Span → Spec.Node) (pos : Usize) (hp : pos.val < toks.val.length) (k : token.TokenKind)
    (nodes : View) (t : Spec.PTree Spec.Value) (hit : Hit tree.NodeId) : Prop :=
  t = .seq [.tok pos.val] ∧ hit.«end».val = pos.val + 1 ∧ (toks.val[pos.val]).kind = k ∧
    Means nodes hit.value (mk (specSpan (toks.val[pos.val]).range))

theorem tok_one_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (k : token.TokenKind)
    (hk : ∀ k', k'.read_discriminant = k.read_discriminant ↔ k' = k)
    (hnl : Spec.isLayoutKind k = false) (prod : ProdFn) (mk : Spec.Span → Spec.Node) (f : Nat)
    (hr : Room toks) (hp : pos.val < toks.val.length) (hprod : ProdSpec toks mk prod) :
    AltSpec st toks src seeds pos (tokElse k prod noMatchFn) x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (.seq [.tok k])) f
      (QT toks mk pos hp k) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold tokElse
  step with at_kind_spec s pos k hk as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val k ht hlt hkk
    have hF : ∀ n, cx st (specSrc src) (specToks toks) pos.val n (.seq [.tok k]) =
        some (.ok (.seq [.tok pos.val]) (pos.val + 1)) := by
      intro n
      simp [cx, Spec.exec, Spec.execSeq, hk']
    step with hprod hr src s pos hp hg as ⟨r, s1, p1, p2, p3, p4⟩
    rcases p4 with ⟨rfl, hbig⟩ | ⟨id, e, rfl, he, hid, hmv⟩
    · exact ⟨p1, p2, trivial, trivial, trivial, hbig⟩
    · have hme : e.val ≤ toks.val.length := by scalar_tac
      have hkt : (toks.val[pos.val]).kind = k := by subst ht; exact hkk
      refine ⟨p1, p2, ⟨by scalar_tac, hme, hid⟩, ⟨by scalar_tac, by scalar_tac, ?_⟩,
        ⟨by rw [p3]; exact MemoCorrect.grow hm p2.2, by rw [p3]; exact hms⟩, .seq [.tok pos.val],
        eventually_const (fun n => by simp only [he, hF n]), rfl, he, ?_, ?_⟩
      · have hpe : e.val - 1 = pos.val := by scalar_tac
        simp only [hpe, hkt, hnl]
      · exact hkt
      · exact hmv
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val k ht (fun h => hb (hbb.mpr h))
    unfold noMatchFn
    step*
    subst_vars
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx, Spec.exec, Spec.execSeq, hk'])⟩

theorem match_singleton_means (l : View) (id : tree.NodeId) (lit : tree.Literal) (c : Spec.Constant)
    (range : text.TextRange) (hc : constantOf lit.kind = some c) (hid : id.val = l.nodes.length) :
    Means (l.push ⟨.Pattern (.MatchSingleton lit), range⟩) id (.matchSingleton c (specSpan range)) :=
  ⟨1, by simp [meaning, View.push, hid, hc]⟩

def sprod (which : pattern.Singleton) : ProdFn := fun _ s pos => do
  let i ← pos + 1#usize
  let tr ← action.node_range s pos i
  let lk ← pattern.singleton_kind which
  action.finish s (tree.NodeKind.Pattern (tree.Pattern.MatchSingleton { range := tr, kind := lk })) pos i

theorem sprod_spec (toks : alloc.vec.Vec token.Token) (which : pattern.Singleton) (lk : tree.LiteralKind)
    (c : Spec.Constant) (hl : pattern.singleton_kind which = ok lk) (hc : constantOf lk = some c) :
    ProdSpec toks (fun sp => .matchSingleton c sp) (sprod which) := by
  intro hr src s pos hp hg
  have ht := hg.1
  unfold sprod
  step as ⟨i, hi⟩
  step with node_range_exact s pos i (by rw [ht]; exact hp) hi as ⟨rg, hrg⟩
  rw [hl]
  simp only [bind_ok]
  step with finish_range toks s (.Pattern (.MatchSingleton ⟨rg, lk⟩)) pos i hg hr (by scalar_tac)
    (by scalar_tac) as ⟨r, s', f1, f2, f3, f4⟩
  rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, h1, h2, hv⟩
  · exact ⟨f1, f2, f3, Or.inl ⟨rfl, hlen⟩⟩
  · refine ⟨f1, f2, f3, Or.inr ⟨id, i, rfl, hi, ?_, ?_⟩⟩
    · rw [viewOf_nodes hv]
      simp [hid]
    · have hpi : i.val - 1 = pos.val := by scalar_tac
      have hrng : (⟨(toks.val[pos.val]).range.start, (toks.val[i.val - 1]).range.«end»⟩ : text.TextRange) =
          (toks.val[pos.val]).range := by
        simp only [hpi]
      rw [hrng] at hv
      rw [hv]
      exact match_singleton_means (viewOf s) id _ c _ hc hid

def singletonFn (which : pattern.Singleton) : RuleFn := fun _ s pos _ => pattern.match_singleton s pos which

def constantFn (which : pattern.Singleton) : RuleFn := fun _ s pos _ => pattern.constant_singleton s pos which

theorem singleton_none : singletonFn .None = tokElse .KwNone (sprod .None) noMatchFn := by
  funext src s pos x
  unfold singletonFn pattern.match_singleton pattern.singleton_token tokElse sprod noMatchFn
  simp only [bind_ok]

theorem singleton_true : singletonFn .True = tokElse .KwTrue (sprod .True) noMatchFn := by
  funext src s pos x
  unfold singletonFn pattern.match_singleton pattern.singleton_token tokElse sprod noMatchFn
  simp only [bind_ok]

theorem singleton_false : singletonFn .False = tokElse .KwFalse (sprod .False) noMatchFn := by
  funext src s pos x
  unfold singletonFn pattern.match_singleton pattern.singleton_token tokElse sprod noMatchFn
  simp only [bind_ok]

theorem constant_none : constantFn .None = tokElse .KwNone (constProd .None) noMatchFn := by
  funext src s pos x
  unfold constantFn pattern.constant_singleton pattern.singleton_token pattern.singleton_kind tokElse constProd noMatchFn
  simp only [bind_ok]

theorem constant_true : constantFn .True = tokElse .KwTrue (constProd .True) noMatchFn := by
  funext src s pos x
  unfold constantFn pattern.constant_singleton pattern.singleton_token pattern.singleton_kind tokElse constProd noMatchFn
  simp only [bind_ok]

theorem constant_false : constantFn .False = tokElse .KwFalse (constProd .False) noMatchFn := by
  funext src s pos x
  unfold constantFn pattern.constant_singleton pattern.singleton_token pattern.singleton_kind tokElse constProd noMatchFn
  simp only [bind_ok]

theorem qt_to_act (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (R : Spec.Rule)
    (i : Nat) (pos : Usize) (hp : pos.val < toks.val.length) (k : token.TokenKind)
    (mk : Spec.Span → Spec.Node) (hnl : Spec.isLayoutKind k = false)
    (hact : ∀ q j, (Spec.grammar st).action (specSrc src) (specToks toks) R pos.val q
      (.alt i (.seq [.tok j])) = .node (mk (Spec.extra (specToks toks) pos.val q)))
    (nodes : View) (t : Spec.PTree Spec.Value) (hit : Hit tree.NodeId)
    (h : QT toks mk pos hp k nodes t hit) :
    ActQ st (specSrc src) (specToks toks) R pos.val nodes (.alt i t) hit := by
  obtain ⟨rfl, he, hk, hm⟩ := h
  refine ⟨mk (Spec.extra (specToks toks) pos.val hit.«end».val), ?_, ?_⟩
  · rw [hact]
  · rw [he, extra_tok toks pos.val hp (by rw [hk]; exact hnl)]
    exact hm

theorem kw_none_kind (k' : token.TokenKind) :
    k'.read_discriminant = token.TokenKind.KwNone.read_discriminant ↔ k' = .KwNone := by
  cases k' <;> simp [token.TokenKind.read_discriminant]

theorem kw_true_kind (k' : token.TokenKind) :
    k'.read_discriminant = token.TokenKind.KwTrue.read_discriminant ↔ k' = .KwTrue := by
  cases k' <;> simp [token.TokenKind.read_discriminant]

theorem kw_false_kind (k' : token.TokenKind) :
    k'.read_discriminant = token.TokenKind.KwFalse.read_discriminant ↔ k' = .KwFalse := by
  cases k' <;> simp [token.TokenKind.read_discriminant]

theorem sing_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (R : Spec.Rule) (i : Nat) (pos x : Usize) (which : pattern.Singleton) (k : token.TokenKind)
    (lk : tree.LiteralKind) (c : Spec.Constant) (f : Nat)
    (hkd : ∀ k', k'.read_discriminant = k.read_discriminant ↔ k' = k) (hnl : Spec.isLayoutKind k = false)
    (hl : pattern.singleton_kind which = ok lk) (hc : constantOf lk = some c)
    (hfn : singletonFn which = tokElse k (sprod which) noMatchFn)
    (hr : Room toks) (hp : pos.val < toks.val.length)
    (hact : ∀ q j, (Spec.grammar st).action (specSrc src) (specToks toks) R pos.val q
      (.alt i (.seq [.tok j])) = .node (.matchSingleton c (Spec.extra (specToks toks) pos.val q))) :
    AltSpec st toks src seeds pos (singletonFn which) x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (.seq [.tok k])) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) R pos.val nodes (.alt i t) hit) := by
  rw [hfn]
  exact AltSpec.mono st toks src seeds pos _ x _ f
    (fun nodes t hit h => qt_to_act st toks src R i pos hp k _ hnl hact nodes t hit h)
    (tok_one_alt st toks src seeds pos x k hkd hnl (sprod which) _ f hr hp (sprod_spec toks which lk c hl hc))

end seedbed_python.parser
