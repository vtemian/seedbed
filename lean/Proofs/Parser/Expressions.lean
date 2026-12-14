import Proofs.Parser.StarExpressionsStep
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def exprTupleAlt : Spec.Peg Spec.Rule :=
  .seq [.ref .expression, .plus (preAlt .Comma .expression), .opt (.tok .Comma)]

def exprTupleFn : RuleFn := fun src s pos x => expression.expressions_tuple src s pos x

theorem expr_tuple_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat)
    (hact : ∀ q a items o, (Spec.grammar st).action (specSrc src) (specToks toks) .expressions pos.val q
      (.alt 0 (.seq [.val (.node a), .list items, .opt o])) =
        .node (.tuple (a :: Spec.seconds items) .Load (Spec.extra (specToks toks) pos.val q)))
    (hfit : SeedsFit .expression seeds pos.val) (he : EndsEof toks) (hr : Room toks)
    (hp : pos.val < toks.val.length) (hf : f ≤ y.val / 2)
    (hT : RuleSpec st toks src .expression expression.parse_expression y) :
    AltSpec st toks src seeds pos exprTupleFn y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n exprTupleAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .expressions pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  unfold exprTupleFn
  unfold expression.expressions_tuple
  step with hT seeds s pos he hfit hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have hAA := agree_of_agrees (agrees_fuel_le st _ _ .expression _ _ hf _ g6) (Q := fun _ _ => True)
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
      cases e <;> exact exit_ref st _ _ _ _ _ _ hAA (by simp [resErr])
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, exit_ref st _ _ _ _ _ _ hAA (by simp)⟩
    | some first =>
      simp only []
      obtain ⟨av, hsa, hmv⟩ := g6
      have hev := ev_run hsa
      obtain ⟨g31, g32, g33⟩ := g3
      step with first_item_content as ⟨q0, hq0, hq0i⟩
      obtain ⟨items0, e0⟩ := q0
      simp only [] at hq0 hq0i
      subst hq0
      step with repeat_separated_step st toks src seeds hr .CommaExpression
        (tokThen .Comma expression.parse_expression) .Comma .expression y f first.«end»
        (fun src s pos x => by unfold parser.separated_item tokThen; simp [parser.separator])
        (fun e he' => tok_then_alt st toks src seeds .Comma .expression
          expression.parse_expression e y f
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
            exact lift_ref st _ _ _ _ _ _ _ _ _ hev (plusR_error st src toks .Comma .expression _ _ _ b3)
          | TooDeep o =>
            exact lift_ref st _ _ _ _ _ _ _ _ _ hev (plusR_none st src toks .Comma .expression _ _ _ _ b3)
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
          exact lift_ref_ev st _ _ _ _ _ _ _ _ hev (plusR_fail st src toks .Comma .expression _ _ _ _
            (by simpa using c8))
        · rename_i hne
          have hids : ids ≠ [] := by
            intro h
            have hacc : acc' = [] := (Collects.nil_iff c7).mp h
            subst hacc
            have := iterAns_nil_end st src toks .Comma .expression _ _ (by simpa using c8)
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
              obtain ⟨o, hoe⟩ := opt_comma_ev st (specSrc src) (specToks toks)
                [.val (.node av), .list (a' :: rest)] val1.«end».val e2.val
                (by rcases o4 with h | ⟨h1, h2⟩
                    · exact Or.inl h
                    · exact Or.inr ⟨h1, by rw [h2]⟩)
              refine ⟨f1, g2.trans (b2.trans (d2.trans f2)), ⟨by scalar_tac, o2, by
                rw [viewOf_nodes hn]; simp [hid]⟩, ⟨hs0, hs1, hs2⟩,
                ⟨by rw [f3, dm]; exact MemoCorrect.grow c4 hsub, by rw [f3, dm]; exact c5⟩,
                .seq [.val (.node av), .list (a' :: rest), .opt o],
                lift_ref_ev st _ _ _ _ _ _ _ _ hev (plusR_ok st src toks .Comma .expression _ _ _ _ _ _
                  c8 hoe),
                ⟨.tuple (av :: Spec.seconds (a' :: rest)) .Load
                  (Spec.extra (specToks toks) pos.val e2.val), hact _ _ _ _, ?_⟩⟩
              rw [extra_range toks pos.val e2.val hpl hel hs0 hs2, hn]
              refine tuple_means (viewOf s3) id nl (first.value :: ids) _ _ K hid ?_ hK
              have hlists : (viewOf s3).lists = (viewOf s2).lists ++ ↑val1.items.deref := by rw [hv3]
              rw [hlists, hs3, hl3, hL]
              exact slice_append _ _



def exprSingleAlt : Spec.Peg Spec.Rule := .seq [.ref .expression, .tok .Comma]

def exprSingleFn : RuleFn := fun src s pos x => expression.expressions_single src s pos x

theorem expr_single_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat)
    (hact : ∀ q a j, (Spec.grammar st).action (specSrc src) (specToks toks) .expressions pos.val q
      (.alt 1 (.seq [.val (.node a), .tok j])) =
        .node (.tuple [a] .Load (Spec.extra (specToks toks) pos.val q)))
    (hfit : SeedsFit .expression seeds pos.val) (he : EndsEof toks) (hr : Room toks)
    (hp : pos.val < toks.val.length) (hf : f ≤ y.val / 2)
    (hT : RuleSpec st toks src .expression expression.parse_expression y) :
    AltSpec st toks src seeds pos exprSingleFn y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n exprSingleAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .expressions pos.val nodes (.alt 1 t) hit) := by
  intro s hg hml hm hms
  unfold exprSingleFn
  unfold expression.expressions_single
  step with hT seeds s pos he hfit hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have hAA := agree_of_agrees (agrees_fuel_le st _ _ .expression _ _ hf _ g6) (Q := fun _ _ => True)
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
      cases e <;> exact exit_ref st _ _ _ _ _ _ hAA (by simp [resErr])
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, exit_ref st _ _ _ _ _ _ hAA (by simp)⟩
    | some first =>
      simp only []
      obtain ⟨av, hsa, hmv⟩ := g6
      have hev := ev_run hsa
      obtain ⟨g31, g32, g33⟩ := g3
      have ht1 := g1.1
      step with at_kind_spec s1 first.«end» .Comma
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb, hbb⟩
      split
      · rename_i hb
        obtain ⟨hlt, hkk⟩ := hbb.mp hb
        have hk' := kindAt_of_at toks s1 first.«end».val .Comma ht1 hlt hkk
        have hnx := next_lt_at he ht1 hlt hkk (by simp)
        step with singleton_seq_content first.value as ⟨v, hv⟩
        step with add_list_content toks s1 (alloc.vec.Vec.deref v) g1 hr as ⟨r3, s3, d1, d2, dm, de, dc⟩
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
            exact ⟨d1, g2.trans d2, trivial, trivial, trivial, hbig⟩
        | Continue nl =>
          simp only [unbranch] at hcf2
          subst hcf2
          simp only []
          obtain ⟨hv3, hs3, hl3⟩ := dc nl rfl
          step as ⟨i, hi⟩
          have hlt3 : pos.val < i.val := by scalar_tac
          step with finish_range toks s3 (.Expr (.Tuple nl .Load)) pos i d1 hr hlt3 (by scalar_tac) as
            ⟨r4, s4, f1, f2, f3, f4⟩
          rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
          · exact ⟨f1, g2.trans (d2.trans f2), trivial, trivial, trivial, hlen⟩
          · have hsub : (viewOf s1).Sub (viewOf s4) := d2.2.trans f2.2
            have hL : (alloc.vec.Vec.deref v).val = [first.value] := by simp [alloc.vec.Vec.deref, hv]
            have hidx : i.val - 1 = first.«end».val := by scalar_tac
            obtain ⟨K, hK⟩ := hmv.grow d2.2
            have hs2 : Spec.isLayoutKind (toks.val[i.val - 1]).kind = false := by
              have ht1' := ht1
              subst ht1'
              simp only [hidx, hkk, Spec.isLayoutKind]
            refine ⟨f1, g2.trans (d2.trans f2), ⟨by scalar_tac, by scalar_tac, by
              rw [viewOf_nodes hn]; simp [hid]⟩, ⟨by scalar_tac, by scalar_tac, hs2⟩,
              ⟨by rw [f3, dm]; exact MemoCorrect.grow g5 hsub, by rw [f3, dm]; exact g7⟩,
              .seq [.val (.node av), .tok first.«end».val],
              lift_ref_tok_ev st _ _ _ _ _ _ _ _ _ hev hk' (eventually_const (fun n => by rw [SQ_nil]; simp [hi])),
              ⟨.tuple [av] .Load (Spec.extra (specToks toks) pos.val i.val), hact _ _ _, ?_⟩⟩
            rw [extra_range toks pos.val i.val hpl hel (by scalar_tac) hs2, hn]
            refine tuple_means (viewOf s3) id nl [first.value] _ _ K hid ?_ ?_
            · have hlists : (viewOf s3).lists = (viewOf s1).lists ++ ↑(alloc.vec.Vec.deref v) := by rw [hv3]
              rw [hlists, hs3, hl3, hL]
              exact slice_append _ _
            · simp only [List.mapM_cons, List.mapM_nil, hK]
              rfl
      · rename_i hb
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lift_ref_no st _ _ _ _ _ _ _ _ _ hev
          (kindAt_of_not_at toks s1 first.«end».val .Comma ht1 (fun h => hb (hbb.mpr h)))⟩

def expressionsBody : RuleFn :=
  orElse exprTupleFn (orElse exprSingleFn expression.parse_expression)

theorem parse_expressions_eq : expression.parse_expressions = viaDescend expressionsBody := by
  funext src s pos x
  unfold expression.parse_expressions viaDescend expressionsBody orElse exprTupleFn exprSingleFn
  rfl

theorem expressions_body (st : Spec.Stubs) : (Spec.grammar st).body .expressions =
    .choice ([exprTupleAlt, exprSingleAlt] ++ [passAlt .expression]) := rfl

theorem expressions_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .expressions = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem expressions_actions (st : Spec.Stubs) (toks : List Spec.Tok) (p : Nat) :
    (∀ q a items o, (Spec.grammar st).action src toks .expressions p q
      (.alt 0 (.seq [.val (.node a), .list items, .opt o])) =
        .node (.tuple (a :: Spec.seconds items) .Load (Spec.extra toks p q))) ∧
    (∀ q a j, (Spec.grammar st).action src toks .expressions p q
      (.alt 1 (.seq [.val (.node a), .tok j])) = .node (.tuple [a] .Load (Spec.extra toks p q))) ∧
    (∀ q v, (Spec.grammar st).action src toks .expressions p q (.alt 2 (.seq [.val (.node v)])) = .node v) := by
  refine ⟨fun q a items o => ?_, fun q a j => ?_, fun q v => ?_⟩
  · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.expressionsAction, Spec.starExpressionsAction]
  · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.expressionsAction, Spec.starExpressionsAction]
  · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.expressionsAction, Spec.starExpressionsAction,
      Spec.passOn]

theorem expressions_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hS : RuleSpec st toks src .expression expression.parse_expression x) :
    RawSpec st toks src .expressions expressionsBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold expressionsBody
  refine raw_of_alt st toks src seeds .expressions _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec st toks src seeds pos x exprTupleFn _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val exprTupleAlt)
      (expr_tuple_alt st toks src seeds pos x _ (fun q a items o => (expressions_actions st _ pos.val).1 q a items o)
        (SeedsFit.lower hfit (by simp [rank])) he hr hp (by scalar_tac) hS)
      (orElse_spec st toks src seeds pos x exprSingleFn _ _ _ ((x.val + 1) / 2 - 1) 1 _
        (cx_mono st (specSrc src) (specToks toks) pos.val exprSingleAlt)
        (expr_single_alt st toks src seeds pos x _ (fun q a j => (expressions_actions st _ pos.val).2.1 q a j)
          (SeedsFit.lower hfit (by simp [rank])) he hr hp (by scalar_tac) hS)
        (last_spec st toks src seeds pos x _ _ _ 2 _ (pass_alt st toks src seeds .expressions
          .expression 2 _ pos x _ (fun q v => (expressions_actions st _ pos.val).2.2 q v)
          (SeedsFit.lower hfit (by simp [rank])) he hp (by scalar_tac) hS))))
  rw [chain_run st _ _ .expressions pos.val [exprTupleAlt, exprSingleAlt] (passAlt .expression)
    (expressions_not_leftRec st) (expressions_body st) n]
  rfl

theorem parse_expressions_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .expression expression.parse_expression c) :
    RuleSpec st toks src .expressions expression.parse_expressions b := by
  rw [parse_expressions_eq]
  exact desc_rule_step st toks src .expressions expressionsBody b
    (fun c hc => expressions_raw_step st toks src hr c (hS c hc))

end seedbed_python.parser
