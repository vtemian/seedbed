import Proofs.Parser.FstringStart
import Proofs.Parser.Factor
import Proofs.Parser.KvInst
import Proofs.Parser.ListContent
import Proofs.Parser.TupleItems
import Proofs.Parser.StarSingle
import Proofs.Parser.StringValues
import Proofs.Parser.KwLoop
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem add_node_range_exact (toks : alloc.vec.Vec token.Token) (s : Parser) (kind : tree.NodeKind)
    (pos e : Usize) (hg : Good toks s) (hr : Room toks) (hlt : pos.val < e.val)
    (he : e.val ≤ toks.val.length) :
    action.add_node s kind pos e ⦃ r s' => Good toks s' ∧ Grow s s' ∧ s'.memo = s.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id, r = .Ok id ∧
        id.val = s.arena.nodes.val.length ∧ ∃ h1 : pos.val < toks.val.length,
        ∃ h2 : e.val - 1 < toks.val.length,
        viewOf s' = (viewOf s).push ⟨kind, ⟨(toks.val[pos.val]).range.start,
          (toks.val[e.val - 1]).range.«end»⟩⟩) ⦄ := by
  have ht := hg.1
  have hpl : pos.val < s.tokens.val.length := by rw [ht]; scalar_tac
  unfold action.add_node action.node_range
  step with start_offset_exact s pos hpl as ⟨a, ha⟩
  step with end_offset_range s pos e hlt (by rw [ht]; exact he) as ⟨c, hc1, hc⟩
  rw [track_pattern_eq, bind_ok]
  step with tree_push_spec s.arena _ hr.1 as ⟨r, t', hp⟩
  have hq := push_post toks s _ hg r t' hp
  rcases hp with ⟨rfl, rfl, hgt⟩ | ⟨id, rfl, hid, hv⟩
  · exact ⟨hq.1, hq.2.1, Or.inl ⟨rfl, Or.inl hgt⟩⟩
  · refine ⟨hq.1, hq.2.1, Or.inr ⟨id, rfl, hid, by rw [← ht]; exact hpl,
      by rw [← ht]; exact hc1, ?_⟩⟩
    show treeView t' = _
    rw [hv, ha, hc]
    subst ht
    rfl

theorem add_with_range_exact (toks : alloc.vec.Vec token.Token) (s : Parser) (kind : tree.NodeKind)
    (range : text.TextRange) (hg : Good toks s) (hr : Room toks) :
    action.add_with_range s kind range ⦃ r s' => Good toks s' ∧ Grow s s' ∧ s'.memo = s.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id, r = .Ok id ∧
        id.val = s.arena.nodes.val.length ∧ viewOf s' = (viewOf s).push ⟨kind, range⟩) ⦄ := by
  unfold action.add_with_range
  rw [track_pattern_eq, bind_ok]
  step with tree_push_spec s.arena _ hr.1 as ⟨r, t', hp⟩
  have hq := push_post toks s _ hg r t' hp
  rcases hp with ⟨rfl, rfl, hgt⟩ | ⟨id, rfl, hid, hv⟩
  · exact ⟨hq.1, hq.2.1, Or.inl ⟨rfl, Or.inl hgt⟩⟩
  · refine ⟨hq.1, hq.2.1, Or.inr ⟨id, rfl, hid, ?_⟩⟩
    show treeView t' = _
    rw [hv]
    rfl

theorem fstr_constant_means (l : View) (id : tree.NodeId) (lit : tree.Literal) (uni : Option tree.Literal)
    (c : Spec.Constant) (hid : id.val = l.nodes.length) (hk : constantOf lit.kind = some c) :
    Means (l.push ⟨.Expr (.Constant lit uni), lit.range⟩) id (.constant c (specSpan lit.range)) := by
  refine ⟨1, ?_⟩
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hk]
  rfl

theorem fstr_formatted_means (l : View) (id e : tree.NodeId) (conv : U32) (fmt : Option tree.NodeId)
    (range : text.TextRange) (ev : Spec.Node) (fv : Option Spec.Node) (hid : id.val = l.nodes.length)
    (h1 : Means l e ev) (h2 : MeansO l fmt fv) :
    Means (l.push ⟨.Expr (.FormattedValue e conv fmt), range⟩) id (.formatted ev conv.val fv (specSpan range)) := by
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
  have e1' := meaning_le (View.Sub.push l ⟨.Expr (.FormattedValue e conv fmt), range⟩) (max k1 k2) e ev e1
  have e2' := optionMapM_le (fun a => meaning_le (View.Sub.push l ⟨.Expr (.FormattedValue e conv fmt), range⟩) (max k1 k2) a) fmt fv e2
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero]
  simp only [View.push] at e1' e2'
  rw [e1', e2']
  rfl

theorem fstr_joined_means (l : View) (id : tree.NodeId) (nl : tree.NodeList) (range : text.TextRange)
    (ids : List tree.NodeId) (vs : List Spec.Node) (k : Nat)
    (hid : id.val = l.nodes.length) (hs : slice l.lists nl.start.val nl.len.val = some ids)
    (hm : ids.mapM (meaning l k) = some vs) :
    Means (l.push ⟨.Expr (.JoinedStr nl), range⟩) id (.ext "JoinedStr" vs (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hm' : ids.mapM (meaning ⟨l.nodes ++ [⟨.Expr (.JoinedStr nl), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k)
      = some vs :=
    listMapM_le (fun a' => meaning_le (View.Sub.push l ⟨.Expr (.JoinedStr nl), range⟩) k a') ids vs hm
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hs, Option.bind_some, hm']
  rfl

theorem conversion_code_eq (h32 : U32.max < Usize.max) (source : Slice U8) (s : Parser)
    (field : string.Field) (cv fv : Option Spec.Node)
    (hconv : MeansO (viewOf s) field.conversion cv) (hfmt : MeansO (viewOf s) field.format fv)
    (hsc : ∀ c, cv = some c → Spanned c) :
    string.conversion_code source s field ⦃ r =>
      r.val = Spec.conversionCode (specSrc source) cv fv field.debug ⦄ := by
  obtain ⟨value, debug, conversion, format⟩ := field
  simp only at hconv hfmt ⊢
  cases conversion with
  | none =>
    cases cv with
    | some _ => exact absurd hconv (by simp [MeansO])
    | none =>
      unfold string.conversion_code
      dsimp only
      cases format <;> cases fv <;> simp only [MeansO] at hfmt <;> simp only [Spec.conversionCode]
      · split <;> simp [core.num.U32.MAX, U32.rMax]
      · simp [core.num.U32.MAX, U32.rMax]
  | some nm =>
    cases cv with
    | none => exact absurd hconv (by simp [MeansO])
    | some c =>
      simp only [MeansO] at hconv
      unfold string.conversion_code
      dsimp only
      step with node_start_eq h32 s nm c hconv (hsc c rfl) as ⟨i, hi⟩
      step with conversion_at_eq source i as ⟨b, hb⟩
      simp only [Spec.conversionCode, hb, hi]

theorem debug_end_eq (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token) (source : Slice U8)
    (s : Parser) (close : Usize) (field : string.Field) (cv fv : Option Spec.Node) (ht : s.tokens = toks)
    (hconv : MeansO (viewOf s) field.conversion cv) (hfmt : MeansO (viewOf s) field.format fv)
    (hsc : ∀ c, cv = some c → Spanned c) (hsf : ∀ f, fv = some f → Spanned f)
    (hc : close.val < toks.val.length) :
    string.debug_end source s close field ⦃ r =>
      r.val = Spec.debugEnd (specSrc source) (specToks toks) close.val cv fv ⦄ := by
  obtain ⟨value, debug, conversion, format⟩ := field
  simp only at hconv hfmt ⊢
  cases conversion with
  | none =>
    cases cv with
    | some _ => exact absurd hconv (by simp [MeansO])
    | none =>
      cases format with
      | none =>
        cases fv with
        | some _ => exact absurd hfmt (by simp [MeansO])
        | none =>
          unfold string.debug_end
          dsimp only
          have hcs : close.val < s.tokens.val.length := by rw [ht]; exact hc
          step as ⟨t, ht'⟩
          simp only [Spec.debugEnd, Spec.tokSpan, specToks, List.getElem?_map, specTok,
            List.getElem?_eq_getElem hc, Option.map_some]
          subst ht
          simp only [ht']
      | some fm =>
        cases fv with
        | none => exact absurd hfmt (by simp [MeansO])
        | some f =>
          simp only [MeansO] at hfmt
          unfold string.debug_end
          dsimp only
          step with node_start_eq h32 s fm f hfmt (hsf f rfl) as ⟨i, hi⟩
          step with after_eq source i as ⟨r, hr⟩
          simp only [Spec.debugEnd, hr, hi]
  | some nm =>
    cases cv with
    | none => exact absurd hconv (by simp [MeansO])
    | some c =>
      simp only [MeansO] at hconv
      unfold string.debug_end
      dsimp only
      step with node_start_eq h32 s nm c hconv (hsc c rfl) as ⟨i, hi⟩
      simp only [Spec.debugEnd, hi]

theorem pred_or_self (stop : Usize) :
    (if stop > 0#usize then stop - 1#usize else ok stop) ⦃ r => r.val = stop.val - 1 ⦄ := by
  split
  · step*
  · simp only [WP.spec_ok]
    scalar_tac

theorem spec_close_eq (toks : alloc.vec.Vec token.Token) (pos e close : Usize) (he : e.val = close.val + 1)
    (hc : close.val < toks.val.length) (hp : pos.val < toks.val.length) :
    specSpan ⟨(toks.val[pos.val]).range.start, (toks.val[e.val - 1]'(by scalar_tac)).range.«end»⟩ =
      specSpan ⟨(toks.val[pos.val]).range.start, (toks.val[close.val]).range.«end»⟩ := by
  have : e.val - 1 = close.val := by scalar_tac
  simp only [this]

theorem build_field_means (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (source : Slice U8) (s : Parser) (pos close : Usize) (field : string.Field) (v : Spec.Node)
    (cv fv : Option Spec.Node) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val < toks.val.length) (hc : close.val < toks.val.length) (hpc : pos.val ≤ close.val)
    (hv : Means (viewOf s) field.value v) (hconv : MeansO (viewOf s) field.conversion cv)
    (hfmt : MeansO (viewOf s) field.format fv)
    (hsc : ∀ c, cv = some c → Spanned c) (hsf : ∀ f, fv = some f → Spanned f) :
    string.build_field source s pos close field ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      s'.memo = s.memo ∧ ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id e,
        r = .Ok (some ⟨id, e⟩) ∧ e.val = close.val + 1 ∧ id.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') id (Spec.fieldNode (specSrc source) (specToks toks)
          (specSpan ⟨(toks.val[pos.val]).range.start, (toks.val[close.val]).range.«end»⟩)
          v field.debug cv fv close.val)) ⦄ := by
  unfold string.build_field
  step with conversion_code_eq h32 source s field cv fv hconv hfmt hsc as ⟨cc, hcc⟩
  step as ⟨e, he⟩
  step with add_node_range_exact toks s (.Expr (.FormattedValue field.value cc field.format)) pos e hg hr
    (by scalar_tac) (by scalar_tac) as ⟨r, s1, h1, h2, h3, h4⟩
  rcases h4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hp1, hc1, hv1⟩
  · step as ⟨cf, hcf⟩
    cases cf with
    | Continue x => simp [unbranch] at hcf
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e0 =>
        simp only [unbranch, core.result.Result.Err.injEq] at hcf
        subst hcf
        step*
        subst_vars
        exact ⟨h1, h2, h3, Or.inl ⟨rfl, hbig⟩⟩
  · step as ⟨cf, hcf⟩
    cases cf with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e0 => simp [unbranch] at hcf
    | Continue val =>
      simp only [unbranch, core.result.Result.Ok.injEq] at hcf
      subst hcf
      have hsub : (viewOf s).Sub (viewOf s1) := by rw [hv1]; exact View.Sub.push _ _
      have hmf : Means (viewOf s1) id (Spec.Node.formatted v
          (Spec.conversionCode (specSrc source) cv fv field.debug) fv
          (specSpan ⟨(toks.val[pos.val]).range.start, (toks.val[close.val]).range.«end»⟩)) := by
        have := fstr_formatted_means (viewOf s) id field.value cc field.format
          ⟨(toks.val[pos.val]).range.start, (toks.val[e.val - 1]).range.«end»⟩ v fv hid hv hfmt
        rw [← hv1] at this
        rw [spec_close_eq toks pos e close (by scalar_tac) hc hp] at this
        rw [hcc] at this
        exact this
      by_cases hdb : field.debug = true
      · simp only [hdb, ↓reduceIte]
        have hg1 := h1
        have hts : pos.val < s1.tokens.val.length := by rw [h1.1]; exact hp
        have hcs : close.val < s1.tokens.val.length := by rw [h1.1]; exact hc
        step with debug_end_eq h32 toks source s1 close field cv fv h1.1 (hconv.grow hsub) (hfmt.grow hsub)
          hsc hsf hc as ⟨stop, hstop⟩
        step as ⟨t, ht'⟩
        step with pred_or_self stop as ⟨te, hte⟩
        step with after_eq source t.range.start as ⟨ii, hii⟩
        step with add_literal_exact toks s1 ⟨⟨ii, te⟩, tree.LiteralKind.Str⟩ none h1 hr as ⟨r1, s2, k1, k2, k3, k4⟩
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
              exact ⟨k1, h2.trans k2, by rw [k3, h3], Or.inl ⟨rfl, hbig⟩⟩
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
                exact ⟨l1, (h2.trans k2).trans l2, by rw [l3, k3, h3], Or.inl ⟨rfl, hbig⟩⟩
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
                    exact ⟨m1, ((h2.trans k2).trans l2).trans m2, by rw [m3, l3, k3, h3], Or.inl ⟨rfl, hbig⟩⟩
              · step as ⟨cf3, hcf3⟩
                cases cf3 with
                | Break residual =>
                  cases residual with
                  | Ok y => exact nomatch y
                  | Err e0 => simp [unbranch] at hcf3
                | Continue val3 =>
                  simp only [unbranch, core.result.Result.Ok.injEq] at hcf3
                  subst hcf3
                  step as ⟨r4, hr4⟩
                  refine ⟨m1, ((h2.trans k2).trans l2).trans m2, by rw [m3, l3, k3, h3],
                    Or.inr ⟨jid, e, hr4, by scalar_tac, ?_, ?_⟩⟩
                  · rw [viewOf_nodes hv4]
                    simp [hjid]
                  · have hcm := fstr_constant_means (viewOf s1) cid ⟨⟨ii, te⟩, tree.LiteralKind.Str⟩ none
                      .Str hcid (by simp [constantOf])
                    rw [← hcv] at hcm
                    have hc3 := hcm.grow l2.2
                    have hmf' := hmf
                    rw [hdb] at hmf'
                    have hf3 := (hmf'.grow k2.2).grow l2.2
                    obtain ⟨K, hK⟩ := MeansAll.cons hc3 (MeansAll.single hf3)
                    have hm := hK K (Nat.le_refl _)
                    have hitems : (alloc.vec.Vec.deref values).val = [cid, id] := by
                      simp [alloc.vec.Vec.deref, hvals, hrest]
                    have hs : slice (viewOf s3).lists nl.start.val nl.len.val = some [cid, id] := by
                      rw [hv3]
                      simp only [hs3, hl3, hitems]
                      exact slice_append _ _
                    have hj := fstr_joined_means (viewOf s3) jid nl ⟨t.range.start, stop⟩ [cid, id]
                      _ K hjid hs hm
                    rw [← hv4] at hj
                    have h11 := h1.1
                    subst h11
                    have htt : t = s1.tokens.val[pos.val] := by rw [ht']
                    have heq : Spec.fieldNode (specSrc source) (specToks s1.tokens)
                        (specSpan ⟨(s1.tokens.val[pos.val]).range.start, (s1.tokens.val[close.val]).range.«end»⟩)
                        v true cv fv close.val =
                        .ext "JoinedStr" [.constant .Str (specSpan ⟨ii, te⟩),
                          .formatted v (Spec.conversionCode (specSrc source) cv fv true) fv
                            (specSpan ⟨(s1.tokens.val[pos.val]).range.start,
                              (s1.tokens.val[close.val]).range.«end»⟩)]
                          (specSpan ⟨t.range.start, stop⟩) := by
                      simp only [Spec.fieldNode, ↓reduceIte, specSpan, hii, hte, hstop, htt]
                    rw [heq]
                    exact hj
      · simp only [hdb, Bool.false_eq_true, ↓reduceIte]
        have hdb' : field.debug = false := by simpa using hdb
        step as ⟨r1, hr1⟩
        refine ⟨h1, h2, h3, Or.inr ⟨id, e, hr1, by scalar_tac, ?_, ?_⟩⟩
        · have := hmf.lt
          simpa [viewOf, treeView] using this
        · simp only [Spec.fieldNode, Bool.false_eq_true, ↓reduceIte]
          rw [hdb'] at hmf
          exact hmf

end seedbed_python.parser
