import Proofs.Parser.StarNamedSolid
import Proofs.Parser.SubjectExprEq
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem tuple_items_solid (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hS : RuleSpec st toks src .star_named_expression expression.parse_star_named_expression x)
    (hL : ListSpec st toks src .star_named_expressions expression.parse_star_named_expressions x)
    (hSol : StarSolid toks src st x)
    (seeds : Seeds) (s : Parser) (q : Usize) (he : EndsEof toks)
    (hfit : SeedsFit .star_named_expression seeds q.val) (hg : Good toks s) (hq : q.val < toks.val.length)
    (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    expression.tuple_items src s q x ⦃ r _ => SolidEndL toks r ⦄ := by
  unfold expression.tuple_items
  step with hS seeds s q he hfit hg hq hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      subst_vars
      simp only [SolidEndL]
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      subst_vars
      simp only [SolidEndL]
    | some first =>
      simp only []
      obtain ⟨g31, g32, g33⟩ := g3
      step with at_kind_spec s1 first.«end» .Comma
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
      split
      · rename_i hbb1
        obtain ⟨hlt1, hk1⟩ := hb1.mp hbb1
        have hnext := next_lt_at he g1.1 hlt1 hk1 (by simp)
        have hlt1' : first.«end».val < toks.val.length := by rw [← g1.1]; exact hlt1
        have hkt : (toks.val[first.«end».val]).kind = .Comma := by
          have := g1.1
          subst this
          exact hk1
        step as ⟨i, hi⟩
        have hi' : i.val = first.«end».val + 1 := hi
        step with WP.spec_and
          (hL seeds s1 i he (SeedsFit.later hfit (by scalar_tac)) g1 (by rw [hi']; exact hnext)
            (by rw [g2.1]; exact hml) g5 g7)
          (hSol seeds s1 i he (SeedsFit.later hfit (by scalar_tac)) g1 (by rw [hi']; exact hnext)
            (by rw [g2.1]; exact hml) g5 g7) as ⟨r2, s2, h2, hsol⟩
        obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h2
        step as ⟨cf1, hcf1⟩
        cases cf1 with
        | Break residual =>
          cases residual with
          | Ok y => exact nomatch y
          | Err e =>
            simp only [unbranch] at hcf1
            subst hcf1
            step*
            subst_vars
            simp only [SolidEndL]
        | Continue val1 =>
          simp only [unbranch] at hcf1
          subst hcf1
          cases val1 with
          | none =>
            simp only []
            step with singleton_seq_content first.value as ⟨v, hv⟩
            step*
            obtain rfl := ‹_ = core.result.Result.Ok (some _)›
            refine ⟨by scalar_tac, by scalar_tac, ?_⟩
            have e0 : i.val - 1 = first.«end».val := by scalar_tac
            simp only [e0, hkt, Spec.isLayoutKind]
          | some rest =>
            simp only []
            obtain ⟨d1, d2, d3, d4⟩ := c3
            have hcap : (alloc.vec.Vec.deref rest.value).length + 1 ≤ Usize.max := by
              have : rest.value.val.length ≤ toks.val.length := by
                rcases d3 with h | h <;> scalar_tac
              have := hr.2
              simp only [vec_deref_length]
              scalar_tac
            step with seq_insert_in_front_content first.value (alloc.vec.Vec.deref rest.value) hcap as ⟨v, hv⟩
            step*
            obtain rfl := ‹_ = core.result.Result.Ok (some _)›
            exact hsol
      · step*
        subst_vars
        simp only [SolidEndL]

theorem subject_tail_spec (toks : alloc.vec.Vec token.Token) (hr : Room toks) (s1 : Parser)
    (body : alloc.vec.Vec tree.NodeId) (pos e : Usize) (hg : Good toks s1)
    (hpl : pos.val < toks.val.length) (hlt : pos.val < e.val) (hel : e.val - 1 < toks.val.length)
    (vs : List Spec.Node) (hmv : MeansAll (viewOf s1) body.val vs) :
    subjectTail s1 body pos e ⦃ r s' => Good toks s' ∧ Grow s1 s' ∧ s'.memo = s1.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id, r = .Ok (some ⟨id, e⟩) ∧
        id.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') id (.tuple vs .Load (specSpan ⟨(toks.val[pos.val]'hpl).range.start,
          (toks.val[e.val - 1]'hel).range.«end»⟩))) ⦄ := by
  unfold subjectTail
  step with add_list_content toks s1 (alloc.vec.Vec.deref body) hg hr as ⟨r2, s2, g1, g2, g3, g4, g5⟩
  step as ⟨cf2, hcf2⟩
  cases cf2 with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e' =>
      simp only [unbranch] at hcf2
      subst hcf2
      step*
      obtain ⟨he, hbig⟩ := g4 e' rfl
      subst he
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      exact ⟨g1, g2, g3, Or.inl ⟨by simp [resErr], hbig⟩⟩
  | Continue val2 =>
    simp only [unbranch] at hcf2
    subst hcf2
    simp only []
    obtain ⟨e2, st2, ln2⟩ := g5 val2 rfl
    have hele : e.val ≤ toks.val.length := by scalar_tac
    step with finish_range toks s2 (.Expr (.Tuple val2 .Load)) pos e g1 hr hlt hele
      as ⟨r4, s4, f1, f2, f3, f4⟩
    have hgrow : (viewOf s1).Sub (viewOf s2) := by
      rw [e2]
      exact ⟨List.prefix_refl _, by simp, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩
    rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hh1, hh2, hv⟩
    · exact ⟨f1, g2.trans f2, by rw [f3, g3], Or.inl ⟨rfl, hlen⟩⟩
    · refine ⟨f1, g2.trans f2, by rw [f3, g3], Or.inr ⟨id, rfl, ?_, ?_⟩⟩
      · rw [viewOf_nodes hv]
        simp [hid]
      · rw [hv]
        obtain ⟨K, hK⟩ := hmv.grow hgrow
        refine tuple_node_means (viewOf s2) id val2 _ body.val vs K (by simpa [viewOf, treeView] using hid)
          ?_ (hK K (Nat.le_refl _))
        rw [e2]
        simp only [st2, ln2, vec_deref_length]
        have := slice_append (viewOf s1).lists body.val
        simpa [e2, st2, ln2, alloc.vec.Vec.deref] using this

end seedbed_python.parser
