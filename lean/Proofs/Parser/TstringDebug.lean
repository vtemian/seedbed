import Proofs.Parser.FstringField
import Proofs.Parser.TstringHelpers
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def DirectInterpolationText (v : View) (id : tree.NodeId) (span : Spec.Span) : Prop :=
  ∃ value range conv fmt outer,
    v.nodes[id.val]? = some ⟨.Expr (.Interpolation value ⟨range, .Str⟩ conv fmt), outer⟩ ∧
    specSpan range = span

def DebugInterpolationChild (v : View) (id child : tree.NodeId) : Prop :=
  ∃ items outer cid,
    v.nodes[id.val]? = some ⟨.Expr (.JoinedStr items), outer⟩ ∧
    slice v.lists items.start.val items.len.val = some [cid, child]

def InterpolationText (v : View) (id : tree.NodeId) (debug : Bool) (span : Spec.Span) : Prop :=
  if debug then ∃ child, DebugInterpolationChild v id child ∧ DirectInterpolationText v child span
  else DirectInterpolationText v id span

theorem DirectInterpolationText.grow {v w : View} {id : tree.NodeId} {span : Spec.Span}
    (h : DirectInterpolationText v id span) (sub : v.Sub w) : DirectInterpolationText w id span := by
  obtain ⟨e, range, cc, fmt, outer, hget, he⟩ := h
  obtain ⟨tail, ht⟩ := sub.1
  refine ⟨e, range, cc, fmt, outer, ?_, he⟩
  rw [← ht, List.getElem?_append_left (Spec.lt_of_getElem?_some hget)]
  exact hget

theorem direct_interpolation_text_push (v : View) (id e : tree.NodeId) (range : text.TextRange)
    (cc : U32) (fmt : Option tree.NodeId) (outer : text.TextRange) (hid : id.val = v.nodes.length) :
    DirectInterpolationText (v.push ⟨.Expr (.Interpolation e ⟨range, .Str⟩ cc fmt), outer⟩) id
      (specSpan range) := by
  refine ⟨e, range, cc, fmt, outer, ?_, rfl⟩
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero]

theorem debug_interpolation_child_push (v : View) (id child cid : tree.NodeId)
    (items : tree.NodeList) (outer : text.TextRange) (hid : id.val = v.nodes.length)
    (hs : slice v.lists items.start.val items.len.val = some [cid, child]) :
    DebugInterpolationChild (v.push ⟨.Expr (.JoinedStr items), outer⟩) id child := by
  refine ⟨items, outer, cid, ?_, hs⟩
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero]

theorem ti_interpolation_means (l : View) (id e : tree.NodeId) (lit : tree.Literal) (conv : U32)
    (fmt : Option tree.NodeId) (range : text.TextRange) (ev : Spec.Node) (fv : Option Spec.Node)
    (hid : id.val = l.nodes.length) (h1 : Means l e ev) (h2 : MeansO l fmt fv) :
    Means (l.push ⟨.Expr (.Interpolation e lit conv fmt), range⟩) id
      (.interpolation ev conv.val fv (specSpan range)) := by
  obtain ⟨k1, hk1⟩ := h1
  have h2' : ∃ k2, fmt.mapM (meaning l k2) = some fv := by
    cases fmt with
    | none => cases fv with
      | none => exact ⟨0, rfl⟩
      | some _ => exact absurd h2 (by simp [MeansO])
    | some i => cases fv with
      | none => exact absurd h2 (by simp [MeansO])
      | some n => obtain ⟨k2, hk2⟩ := h2; exact ⟨k2, by simp [hk2]⟩
  obtain ⟨k2, hk2⟩ := h2'
  have e1 : meaning l (max k1 k2) e = some ev :=
    meaning_le_gen (View.Sub.refl l) k1 _ (Nat.le_max_left _ _) _ _ hk1
  have e2 : fmt.mapM (meaning l (max k1 k2)) = some fv :=
    optionMapM_le (fun a => meaning_le_gen (View.Sub.refl l) k2 _ (Nat.le_max_right _ _) a) fmt fv hk2
  refine ⟨max k1 k2 + 1, ?_⟩
  have e1' := meaning_le (View.Sub.push l ⟨.Expr (.Interpolation e lit conv fmt), range⟩) (max k1 k2) e ev e1
  have e2' := optionMapM_le (fun a => meaning_le (View.Sub.push l ⟨.Expr (.Interpolation e lit conv fmt), range⟩) (max k1 k2) a) fmt fv e2
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero]
  simp only [View.push] at e1' e2'
  rw [e1', e2']
  rfl

theorem debug_pair_means (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (source : Slice U8) (s1 : Parser) (template : string.Template) (id : tree.NodeId)
    (v : Spec.Node) (cv fv : Option Spec.Node) (hg : Good toks s1) (hr : Room toks)
    (hp : template.open.val < toks.val.length) (hc : template.close.val < toks.val.length)
    (hdb : template.field.debug = true)
    (hconv : MeansO (viewOf s1) template.field.conversion cv)
    (hfmt : MeansO (viewOf s1) template.field.format fv)
    (hsc : ∀ c, cv = some c → Spanned c) (hsf : ∀ f, fv = some f → Spanned f)
    (hmf : Means (viewOf s1) id (Spec.Node.interpolation v
      (Spec.conversionCode (specSrc source) cv fv true) fv
      (specSpan ⟨(toks.val[template.open.val]).range.start, (toks.val[template.close.val]).range.«end»⟩))) :
    string.debug_pair source s1 template id ⦃ r s' => Good toks s' ∧ Grow s1 s' ∧
      s'.memo = s1.memo ∧ ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ jid e,
        r = .Ok (some ⟨jid, e⟩) ∧ e.val = template.close.val + 1 ∧ jid.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') jid (Spec.interpolationNode (specSrc source) (specToks toks)
          (specSpan ⟨(toks.val[template.open.val]).range.start, (toks.val[template.close.val]).range.«end»⟩)
          v true cv fv template.close.val) ∧ DebugInterpolationChild (viewOf s') jid id) ⦄ := by
  obtain ⟨field, text, op, close⟩ := template
  obtain ⟨value, debug, conversion, format⟩ := field
  simp only at hdb hconv hfmt hp hc hmf ⊢
  subst hdb
  have hs1 := hg.1
  unfold string.debug_pair
  dsimp only
  step with debug_end_eq h32 toks source s1 close ⟨value, true, conversion, format⟩ cv fv hg.1 hconv hfmt
    hsc hsf hc as ⟨stop, hstop⟩
  step as ⟨t, ht'⟩
  step with pred_or_self stop as ⟨te, hte⟩
  step with after_eq source t.range.start as ⟨ii, hii⟩
  step with add_literal_exact toks s1 ⟨⟨ii, te⟩, tree.LiteralKind.Str⟩ none hg hr as ⟨r1, s2, k1, k2, k3, k4⟩
  rcases k4 with ⟨rfl, hbig⟩ | ⟨cid, rfl, hcid, hcv⟩
  · step as ⟨cf1, hcf1⟩
    cases cf1 with
    | Continue x => simp [unbranch] at hcf1
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e0 =>
        simp only [unbranch, core.result.Result.Err.injEq] at hcf1
        subst hcf1
        step*
        subst_vars
        exact ⟨k1, k2, k3, Or.inl ⟨rfl, hbig⟩⟩
  · step as ⟨cf1, hcf1⟩
    cases cf1 with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e0 => simp [unbranch] at hcf1
    | Continue val1 =>
      simp only [unbranch, core.result.Result.Ok.injEq] at hcf1
      subst hcf1
      step with singleton_seq_content id as ⟨rest, hrest⟩
      step with seq_insert_in_front_content cid (alloc.vec.Vec.deref rest)
        (by simp [alloc.vec.Vec.deref, hrest]; scalar_tac) as ⟨values, hvals⟩
      step with add_list_content toks s2 (alloc.vec.Vec.deref values) k1 hr as
        ⟨r2, s3, l1, l2, l3, l4, l5⟩
      step as ⟨cf2, hcf2⟩
      cases cf2 with
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err e0 =>
          simp only [unbranch] at hcf2
          subst hcf2
          obtain ⟨he0, hbig⟩ := l4 e0 rfl
          subst he0
          step*
          subst_vars
          exact ⟨l1, k2.trans l2, by rw [l3, k3], Or.inl ⟨rfl, hbig⟩⟩
      | Continue nl =>
        simp only [unbranch] at hcf2
        subst hcf2
        obtain ⟨hv3, hs3, hl3⟩ := l5 nl rfl
        step with add_with_range_exact toks s3 (.Expr (.JoinedStr nl))
          ⟨t.range.start, stop⟩ l1 hr as ⟨r3, s4, m1, m2, m3, m4⟩
        rcases m4 with ⟨rfl, hbig⟩ | ⟨jid, rfl, hjid, hv4⟩
        · step as ⟨cf3, hcf3⟩
          cases cf3 with
          | Continue x => simp [unbranch] at hcf3
          | Break residual =>
            cases residual with
            | Ok y => exact nomatch y
            | Err e0 =>
              simp only [unbranch, core.result.Result.Err.injEq] at hcf3
              subst hcf3
              step*
              subst_vars
              exact ⟨m1, (k2.trans l2).trans m2, by rw [m3, l3, k3], Or.inl ⟨rfl, hbig⟩⟩
        · step as ⟨cf3, hcf3⟩
          cases cf3 with
          | Break residual =>
            cases residual with
            | Ok y => exact nomatch y
            | Err e0 => simp [unbranch] at hcf3
          | Continue val3 =>
            simp only [unbranch, core.result.Result.Ok.injEq] at hcf3
            subst hcf3
            step as ⟨e, he⟩
            step as ⟨r4, hr4⟩
            refine ⟨m1, (k2.trans l2).trans m2, by rw [m3, l3, k3],
              Or.inr ⟨jid, e, hr4, by scalar_tac, ?_, ?_⟩⟩
            · rw [viewOf_nodes hv4]
              simp [hjid]
            · have hcm := fstr_constant_means (viewOf s1) cid ⟨⟨ii, te⟩, tree.LiteralKind.Str⟩ none
                .Str hcid (by simp [constantOf])
              rw [← hcv] at hcm
              have hc3 := hcm.grow l2.2
              have hf3 := hmf.grow (k2.2.trans l2.2)
              obtain ⟨K, hK⟩ := MeansAll.cons hc3 (MeansAll.single hf3)
              have hm := hK K (Nat.le_refl _)
              have hitems : (alloc.vec.Vec.deref values).val = [cid, id] := by
                simp [alloc.vec.Vec.deref, hvals, hrest]
              have hs : slice (viewOf s3).lists nl.start.val nl.len.val = some [cid, id] := by
                rw [hv3]
                simp only [hs3, hl3, hitems]
                exact slice_append _ _
              refine ⟨?_, ?_⟩
              swap
              · rw [hv4]
                exact debug_interpolation_child_push _ _ _ _ _ _ hjid hs
              have hj := fstr_joined_means (viewOf s3) jid nl ⟨t.range.start, stop⟩ [cid, id]
                _ K hjid hs hm
              rw [← hv4] at hj
              subst hs1
              have htt : t = s1.tokens.val[op.val] := by rw [ht']
              have heq : Spec.interpolationNode (specSrc source) (specToks s1.tokens)
                  (specSpan ⟨(s1.tokens.val[op.val]).range.start, (s1.tokens.val[close.val]).range.«end»⟩)
                  v true cv fv close.val =
                  .ext "JoinedStr" [.constant .Str (specSpan ⟨ii, te⟩),
                    .interpolation v (Spec.conversionCode (specSrc source) cv fv true) fv
                      (specSpan ⟨(s1.tokens.val[op.val]).range.start,
                        (s1.tokens.val[close.val]).range.«end»⟩)]
                    (specSpan ⟨t.range.start, stop⟩) := by
                simp only [Spec.interpolationNode, ↓reduceIte, specSpan, hii, hte, hstop, htt]
              rw [heq]
              exact hj

end seedbed_python.parser
