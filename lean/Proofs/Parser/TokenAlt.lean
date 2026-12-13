import Proofs.Parser.Lookahead
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

abbrev ProdFn := Slice U8 → Parser → Usize →
  Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser)

def tokElse (k : token.TokenKind) (prod : ProdFn) (rest : RuleFn) : RuleFn := fun src s pos x => do
  let b ← parser.«at» s pos k
  if b then prod src s pos else rest src s pos x

abbrev ProdPost (toks : alloc.vec.Vec token.Token) (mk : Spec.Span → Spec.Node) (pos : Usize)
    (hp : pos.val < toks.val.length) (s : Parser)
    (r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError) (s' : Parser) : Prop :=
  Good toks s' ∧ Grow s s' ∧ s'.memo = s.memo ∧
    ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨
      ∃ id e, r = .Ok (some ⟨id, e⟩) ∧ e.val = pos.val + 1 ∧ id.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') id (mk (specSpan (toks.val[pos.val]).range)))

def ProdSpec (toks : alloc.vec.Vec token.Token) (mk : Spec.Span → Spec.Node) (prod : ProdFn) : Prop :=
  Room toks → ∀ src s pos (hp : pos.val < toks.val.length), Good toks s →
    prod src s pos ⦃ r s' => ProdPost toks mk pos hp s r s' ⦄

theorem extra_tok (toks : alloc.vec.Vec token.Token) (p : Nat) (hp : p < toks.val.length)
    (hnl : Spec.isLayoutKind (toks.val[p]).kind = false) :
    Spec.extra (specToks toks) p (p + 1) = specSpan (toks.val[p]).range := by
  have hq : (specToks toks)[p]? = some (specTok toks.val[p]) := by
    simp [specToks, hp]
  rw [Spec.extra_of_solid hq (by simpa [specTok] using hnl)]
  simp [Spec.startOf, specToks, specTok, specSpan, hp]

def finishProd (kind : tree.NodeKind) : ProdFn := fun _ s pos => do
  let i ← pos + 1#usize
  action.finish s kind pos i

theorem finish_prod (toks : alloc.vec.Vec token.Token) (kind : tree.NodeKind) (mk : Spec.Span → Spec.Node)
    (hmean : ∀ (l : View) (id : tree.NodeId) (range : text.TextRange), id.val = l.nodes.length →
      Means (l.push ⟨kind, range⟩) id (mk (specSpan range))) :
    ProdSpec toks mk (finishProd kind) := by
  intro hr src s pos hp hg
  unfold finishProd
  step as ⟨i, hi⟩
  step with finish_range toks s kind pos i hg hr (by scalar_tac) (by scalar_tac) as ⟨r, s', f1, f2, f3, f4⟩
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
      exact hmean (viewOf s) id _ hid

theorem tok_else_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (k : token.TokenKind)
    (hk : ∀ k', k'.read_discriminant = k.read_discriminant ↔ k' = k)
    (hnl : Spec.isLayoutKind k = false) (prod : ProdFn) (mk : Spec.Span → Spec.Node) (rest : RuleFn)
    (Fr : Nat → Option (Spec.Res Spec.Value)) (f i : Nat)
    (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop) (hr : Room toks)
    (hp : pos.val < toks.val.length)
    (hQ : ∀ nodes hit, hit.«end».val = pos.val + 1 → (toks.val[pos.val]).kind = k →
      Means nodes hit.value (mk (specSpan (toks.val[pos.val]).range)) →
      Q nodes (.alt i (.seq [.tok pos.val])) hit)
    (hprod : ProdSpec toks mk prod)
    (hrest : AltSpec st toks src seeds pos rest x Fr f Q) :
    AltSpec st toks src seeds pos (tokElse k prod rest) x
      (fun n => (cx st (specSrc src) (specToks toks) pos.val n (.seq [.tok k])).bind (chooseNext i (Fr n))) f
      Q := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold tokElse
  step with at_kind_spec s pos k hk as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val k ht hlt hkk
    have hF : ∀ n, (cx st (specSrc src) (specToks toks) pos.val n (.seq [.tok k])).bind (chooseNext i (Fr n)) =
        some (.ok (.alt i (.seq [.tok pos.val])) (pos.val + 1)) := by
      intro n
      simp [cx, Spec.exec, Spec.execSeq, hk', chooseNext]
    step with hprod hr src s pos hp hg as ⟨r, s1, p1, p2, p3, p4⟩
    rcases p4 with ⟨rfl, hbig⟩ | ⟨id, e, rfl, he, hid, hmv⟩
    · exact ⟨p1, p2, trivial, trivial, trivial, hbig⟩
    · have hme : e.val ≤ toks.val.length := by scalar_tac
      have hkt : (toks.val[pos.val]).kind = k := by subst ht; exact hkk
      refine ⟨p1, p2, ⟨by scalar_tac, hme, hid⟩, ⟨by scalar_tac, by scalar_tac, ?_⟩,
        ⟨by rw [p3]; exact MemoCorrect.grow hm p2.2, by rw [p3]; exact hms⟩, .alt i (.seq [.tok pos.val]),
        eventually_const (fun n => by simp only [he, hF n]), hQ _ _ he hkt hmv⟩
      have hpe : e.val - 1 = pos.val := by scalar_tac
      simp only [hpe, hkt, hnl]
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val k ht (fun h => hb (hbb.mpr h))
    step with hrest s hg hml hm hms as ⟨r2, s2, h2⟩
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
    have hF : Eventually (fun n => cx st (specSrc src) (specToks toks) pos.val n (.seq [.tok k])) .fail :=
      eventually_const (fun n => by simp [cx, Spec.exec, Spec.execSeq, hk'])
    exact ⟨b1, b2, b3, b4, b5, agree_next (cx_mono st (specSrc src) (specToks toks) pos.val _) hF b6⟩

end seedbed_python.parser
