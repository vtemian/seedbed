import Proofs.Parser.StarExpressions
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def starTupleAlt : Spec.Peg Spec.Rule :=
  .seq [.ref .star_expression, .plus (preAlt .Comma .star_expression), .opt (.tok .Comma)]

def tupleFn : RuleFn := fun src s pos x => expression.star_expressions_tuple src s pos x

theorem star_tuple_alt (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat)
    (hact : ∀ q a items o, Spec.pythonGrammar.action (specSrc src) (specToks toks) .star_expressions pos.val q
      (.alt 0 (.seq [.val (.node a), .list items, .opt o])) =
        .node (.tuple (a :: Spec.seconds items) .Load (Spec.extra (specToks toks) pos.val q)))
    (hfit : SeedsFit .star_expression seeds pos.val) (he : EndsEof toks) (hr : Room toks)
    (hp : pos.val < toks.val.length) (hf : f ≤ y.val / 2)
    (hT : RuleSpec toks src .star_expression expression.parse_star_expression y) :
    AltSpec toks src seeds pos tupleFn y
      (fun n => cx (specSrc src) (specToks toks) pos.val n starTupleAlt) f
      (fun nodes t hit => ActQ (specSrc src) (specToks toks) .star_expressions pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  unfold tupleFn
  unfold expression.star_expressions_tuple
  step with hT seeds s pos he hfit hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have hAA := agree_of_agrees (agrees_fuel_le _ _ .star_expression _ _ hf _ g6) (Q := fun _ _ => True)
    (fun _ _ _ => trivial)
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
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      cases e <;> exact exit_ref _ _ _ _ _ _ hAA (by simp [resErr])
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, exit_ref _ _ _ _ _ _ hAA (by simp)⟩
    | some first =>
      simp only []
      obtain ⟨av, hsa, hmv⟩ := g6
      have hev := ev_run hsa
      obtain ⟨g31, g32, g33⟩ := g3
      step with at_kind_spec s1 first.«end» .Comma
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb, hbb⟩
      split
      swap
      · rename_i hb
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        have hk := kindAt_of_not_at toks s1 first.«end».val .Comma g1.1 (fun h => hb (hbb.mpr h))
        refine ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, ?_⟩
        exact lift_ref_ev _ _ _ _ _ _ _ _ hev (plusR_fail src toks .Comma .star_expression _ _ _ first.«end».val
          (iterAns_fail (StepF src toks .Comma .star_expression)
            (eventually_const (fun n => preAlt_no (specSrc src) (specToks toks) _ n .Comma .star_expression hk))))
      step with first_item_content as ⟨q0, hq0, hq0i⟩
      obtain ⟨items0, e0⟩ := q0
      simp only [] at hq0 hq0i
      subst hq0
      step with repeat_separated_step toks src seeds hr .CommaStarExpression
        (tokThen .Comma expression.parse_star_expression) .Comma .star_expression y f first.«end»
        (fun src s pos x => by unfold parser.separated_item tokThen; simp [parser.separator])
        (fun e he' => tok_then_alt toks src seeds .Comma .star_expression
          expression.parse_star_expression e y f
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp) he hf
          (SeedsFit.later hfit (by scalar_tac)) hT) s1 ⟨items0, first.«end»⟩ [] (Nat.le_refl _)
        (by unfold SeqOk; simp only [hq0i]; exact ⟨g32, by simp⟩) g4 g1 (by rw [g2.1]; exact hml) g5 g7 as
        ⟨r2, s2, b1, b2, b3⟩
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
          refine ⟨b1, g2.trans b2, trivial, trivial, trivial, ?_⟩
          cases e with
          | InvalidSyntax o =>
            exact lift_ref _ _ _ _ _ _ _ _ _ hev (plusR_error src toks .Comma .star_expression _ _ _ b3)
          | TooDeep o =>
            exact lift_ref _ _ _ _ _ _ _ _ _ hev (plusR_none src toks .Comma .star_expression _ _ _ _ b3)
          | TooLarge => exact b3
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        obtain ⟨c1, c2, c3, c4, c5, ids, acc', c6, c9, c7, c8⟩ := b3
        simp only [] at c1 c2 c3 c6 c8
        simp only []
        split
        · rename_i heq
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
          have hids : ids = [] := by
            by_contra hne'
            have := c9 hne'
            scalar_tac
          have hacc : acc' = [] := (Collects.nil_iff c7).mp hids
          subst hacc
          refine ⟨b1, g2.trans b2, trivial, trivial, ⟨c4, c5⟩, ?_⟩
          exact lift_ref_ev _ _ _ _ _ _ _ _ hev (plusR_fail src toks .Comma .star_expression _ _ _ _
            (by simpa using c8))
        · rename_i hne
          have hids : ids ≠ [] := by
            intro h
            have hacc : acc' = [] := (Collects.nil_iff c7).mp h
            subst hacc
            have := iterAns_nil_end src toks .Comma .star_expression _ _ (by simpa using c8)
            scalar_tac
          obtain ⟨a', rest, hacc⟩ : ∃ a' rest, acc' = a' :: rest := by
            cases acc' with
            | nil => exact absurd ((Collects.nil_iff c7).mpr rfl) hids
            | cons a rest => exact ⟨a, rest, rfl⟩
          subst hacc
          have hlt2 := c9 hids
          have hse0 : SolidEnd toks val1.«end».val := c3
          step with optional_comma s2 val1.«end» as ⟨e2, he2⟩
          obtain ⟨o1, o2, o3, o4⟩ := optional_comma_post toks s2 he b1.1 val1.«end» e2 hse0 c1.1 he2
          step with add_list_content toks s2 (alloc.vec.Vec.deref val1.items) b1 hr as ⟨r3, s3, d1, d2, dm, de, dc⟩
          step as ⟨cf2, hcf2⟩
          cases cf2 with
          | Break residual =>
            cases residual with
            | Ok y => exact nomatch y
            | Err e =>
              simp only [unbranch] at hcf2
              subst hcf2
              step*
              subst_vars
              obtain ⟨rfl, hbig⟩ := de _ rfl
              exact ⟨d1, g2.trans (b2.trans d2), trivial, trivial, trivial, hbig⟩
          | Continue nl =>
            simp only [unbranch] at hcf2
            subst hcf2
            simp only []
            obtain ⟨hv3, hs3, hl3⟩ := dc nl rfl
            have hlt3 : pos.val < e2.val := by scalar_tac
            step with finish_range toks s3 (.Expr (.Tuple nl .Load)) pos e2 d1 hr hlt3 o2 as
              ⟨r4, s4, f1, f2, f3, f4⟩
            rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
            · exact ⟨f1, g2.trans (b2.trans (d2.trans f2)), trivial, trivial, trivial, hlen⟩
            · obtain ⟨hs0, hs1, hs2⟩ := o1
              have hsub : (viewOf s2).Sub (viewOf s4) := d2.2.trans f2.2
              have hL : (alloc.vec.Vec.deref val1.items).val = first.value :: ids := by
                simp [alloc.vec.Vec.deref, c6, hq0i]
              obtain ⟨K, hK⟩ := Collects.mapM_cons (hmv.grow (b2.2.trans d2.2)) (c7.grow d2.2)
              obtain ⟨o, hoe⟩ := opt_comma_ev (specSrc src) (specToks toks)
                [.val (.node av), .list (a' :: rest)] val1.«end».val e2.val
                (by rcases o4 with h | ⟨h1, h2⟩
                    · exact Or.inl h
                    · exact Or.inr ⟨h1, by rw [h2]⟩)
              refine ⟨f1, g2.trans (b2.trans (d2.trans f2)), ⟨by scalar_tac, o2, by
                rw [viewOf_nodes hn]; simp [hid]⟩, ⟨hs0, hs1, hs2⟩,
                ⟨by rw [f3, dm]; exact MemoCorrect.grow c4 hsub, by rw [f3, dm]; exact c5⟩,
                .seq [.val (.node av), .list (a' :: rest), .opt o],
                lift_ref_ev _ _ _ _ _ _ _ _ hev (plusR_ok src toks .Comma .star_expression _ _ _ _ _ _
                  c8 hoe),
                ⟨.tuple (av :: Spec.seconds (a' :: rest)) .Load
                  (Spec.extra (specToks toks) pos.val e2.val), hact _ _ _ _, ?_⟩⟩
              rw [extra_range toks pos.val e2.val hpl hel hs0 hs2, hn]
              refine tuple_means (viewOf s3) id nl (first.value :: ids) _ _ K hid ?_ hK
              have hlists : (viewOf s3).lists = (viewOf s2).lists ++ ↑val1.items.deref := by rw [hv3]
              rw [hlists, hs3, hl3, hL]
              exact slice_append _ _

end seedbed_python.parser
