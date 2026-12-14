import Proofs.Parser.GlobalStmt
import Proofs.Parser.Group
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem names_cx_yes (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (k : token.TokenKind)
    (p n e : Nat) (ts : List (Spec.PTree Spec.Value)) (hk : Spec.kindAt toks p = some k)
    (hx : ∀ (call : Nat → Spec.Rule → Option (Spec.Res Spec.Value)) (seeds : Spec.Seeds Spec.Rule Spec.Value),
      Spec.exec src toks call seeds (.gather (.tok .Comma) (.tok .Name)) (p + 1) =
      some (.ok (.list (.tok (p + 1) :: ts)) e)) :
    cx st src toks p n (namesAlt k) = some (.ok (.seq [.tok p, .list (.tok (p + 1) :: ts)]) e) := by
  rw [namesAlt, cx_seq, SQ_tok]
  simp only [hk, ↓reduceIte]
  rw [SQ_gen st src toks n _ rfl, hx]
  rfl

theorem names_cx_no (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (k : token.TokenKind)
    (p n : Nat) (hk : Spec.kindAt toks p ≠ some k) :
    cx st src toks p n (namesAlt k) = some .fail := by
  rw [namesAlt, cx_seq, SQ_tok]
  simp only [hk, ↓reduceIte]

theorem names_cx_gather_no (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (k : token.TokenKind)
    (p n : Nat) (hk : Spec.kindAt toks p = some k) (h : Spec.kindAt toks (p + 1) ≠ some .Name) :
    cx st src toks p n (namesAlt k) = some .fail := by
  rw [namesAlt, cx_seq, SQ_tok]
  simp only [hk, ↓reduceIte]
  rw [SQ_gen st src toks n _ rfl]
  simp [Spec.exec, h, kont]

theorem names_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (R : Spec.Rule) (k : token.TokenKind) (mk : tree.IdentifierList → tree.NodeKind)
    (ctor : Nat → Spec.Span → Spec.Node)
    (hk : ∀ k', k'.read_discriminant = k.read_discriminant ↔ k' = k)
    (hact : ∀ p q t (items : List (Spec.PTree Spec.Value)),
      (Spec.grammar st).action (specSrc src) (specToks toks) R p q (.alt 0 (.seq [.tok t, .list items])) =
        .node (ctor items.length (Spec.extra (specToks toks) p q)))
    (hmeans : ∀ (l : View) (id : tree.NodeId) (nl : tree.IdentifierList) (range : text.TextRange)
      (L : List text.TextRange), id.val = l.nodes.length → slice l.ids nl.start.val nl.len.val = some L →
      Means (l.push ⟨mk nl, range⟩) id (ctor L.length (specSpan range)))
    (pos y : Usize) (f : Nat) (hr : Room toks) :
    AltSpec st toks src seeds pos (namesBody k mk) y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (namesAlt k)) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) R pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold namesBody
  step with at_kind_spec s pos k hk as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val k ht hlt hkk
    step as ⟨i1, hi1⟩
    step with gathered_names_spec toks s i1 hg hr as ⟨r1, s1, g1, g2, g3, g4, g5, g6⟩
    step as ⟨cf, hcf⟩
    cases cf with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e =>
        simp only [unbranch] at hcf
        subst hcf
        step*
        obtain ⟨he', hbig⟩ := g4 e rfl
        subst he'
        subst_vars
        exact ⟨g1, g2, trivial, trivial, trivial, hbig⟩
    | Continue val =>
      simp only [unbranch] at hcf
      subst hcf
      cases val with
      | none =>
        simp only []
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        obtain ⟨rfl, hne⟩ := g5 rfl
        refine ⟨g1, g2, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => ?_)⟩
        refine names_cx_gather_no st _ _ k pos.val n hk' ?_
        rw [show pos.val + 1 = i1.val by scalar_tac]
        exact hne
      | some names =>
        simp only []
        obtain ⟨ts, items, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := g6 names rfl
        step with finish_range toks s1 (mk names.list) pos names.«end» g1 hr (by scalar_tac) e2 as
          ⟨r4, s4, f1, f2, f3, f4⟩
        rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
        · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hlen⟩
        · have hs0 : 0 < names.«end».val := by scalar_tac
          have hs1 : names.«end».val - 1 < toks.val.length := hel
          have hs2 : Spec.isLayoutKind (toks.val[names.«end».val - 1]).kind = false := by
            have h4 := e4
            rw [kindAt_specToks] at h4
            simp only [hs1, List.getElem?_eq_getElem, Option.map_some, Option.some.injEq] at h4
            simp only [h4, Spec.isLayoutKind]
          have hgr : Grow s s4 := g2.trans f2
          have hyi : (specToks toks) = specToks toks := rfl
          refine ⟨f1, hgr, ⟨by scalar_tac, e2, by rw [viewOf_nodes hn]; simp [hid]⟩,
            ⟨hs0, hs1, hs2⟩,
            ⟨by rw [f3, g3]; exact MemoCorrect.grow hm hgr.2, by rw [f3, g3]; exact hms⟩,
            .seq [.tok pos.val, .list (.tok (pos.val + 1) :: ts)], ?_,
            ⟨ctor (ts.length + 1) (Spec.extra (specToks toks) pos.val names.«end».val),
              hact pos.val names.«end».val pos.val (.tok (pos.val + 1) :: ts), ?_⟩⟩
          · refine eventually_const (fun n => names_cx_yes st _ _ k pos.val n names.«end».val ts hk' ?_)
            intro call seeds
            rw [show pos.val + 1 = i1.val by scalar_tac]
            exact e9 _ call seeds
          · rw [extra_range toks pos.val names.«end».val hpl hel hs0 hs2, hn]
            have hsl : slice (viewOf s1).ids names.list.start.val names.list.len.val = some items := by
              rw [e5, e6, e7]
              exact slice_append _ _
            rw [← e8]
            exact hmeans (viewOf s1) id names.list _ items hid hsl
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n =>
      names_cx_no st _ _ k pos.val n (kindAt_of_not_at toks s pos.val k ht (fun h => hb (hbb.mpr h))))⟩

end seedbed_python.parser
