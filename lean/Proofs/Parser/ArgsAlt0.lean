import Proofs.Parser.ArgsGather
import Proofs.Parser.Optional
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

abbrev argsAlt0 : Spec.Peg Spec.Rule := .seq [.gather (.tok .Comma) elemA, .opt (preAlt .Comma .kwargs)]

abbrev argsAlt1 : Spec.Peg Spec.Rule := .seq [.ref .kwargs]

theorem args_body (st : Spec.Stubs) : (Spec.grammar st).body .args =
    .choice ([argsAlt0] ++ [argsAlt1]) := rfl

theorem args_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .args = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem args_action (st : Spec.Stubs) (toks : List Spec.Tok) (p q : Nat) :
    (∀ items, (Spec.grammar st).action src toks .args p q (.alt 0 (.seq [.list items, .opt none])) =
      .args (Spec.argumentNodes items) []) ∧
    (∀ items c ss ks, (Spec.grammar st).action src toks .args p q
      (.alt 0 (.seq [.list items, .opt (some (.seq [.tok c, .val (.args ss ks)]))])) =
      .args (Spec.argumentNodes items ++ ss) ks) ∧
    (∀ v, (Spec.grammar st).action src toks .args p q (.alt 1 (.seq [.val v])) = v) := by
  refine ⟨fun items => ?_, fun items c ss ks => ?_, fun v => ?_⟩ <;>
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.argsAction]

theorem collectsA_length {vw : View} {ids : List tree.NodeId} {acc : List (Spec.PTree Spec.Value)}
    (h : CollectsA vw ids acc) : ids.length = acc.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

theorem args_alt0 (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (he : EndsEof toks)
    (hp : pos.val < toks.val.length) (hfT : SeedsFit .starred_expression seeds pos.val)
    (hfA : SeedsFit .assignment_expression seeds pos.val) (hfE : SeedsFit .expression seeds pos.val)
    (hfK : SeedsFit .kwargs seeds pos.val)
    (hT : RuleSpec st toks src .starred_expression argument.parse_starred_expression y)
    (hA : RuleSpec st toks src .assignment_expression expression.parse_assignment_expression y)
    (hE : RuleSpec st toks src .expression expression.parse_expression y)
    (hK : SpecG st toks src .kwargs argument.parse_kwargs y) :
    AltSpecG st toks src seeds pos argument.positional_arguments y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n argsAlt0) f
      (fun nodes t hit => ActQG st (specSrc src) (specToks toks) .args pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  unfold argument.positional_arguments
  have hItem : AltSpec st toks src seeds pos argument.argument_item y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n elemA) f SepQA := by
    rw [argument_item_eq]
    exact elem_alt st toks src seeds pos y f hf he hp hfT hfA hfE hT hA hE
  step with hItem s hg hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h1
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y' => exact nomatch y'
    | Err e =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      subst_vars
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      have h := gatherA_err st src toks [.opt (preAlt .Comma .kwargs)] [] pos.val f (Q := fun _ _ => True) g6
      cases e with
      | InvalidSyntax o => exact h
      | TooDeep o => exact h
      | TooLarge => exact h
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      subst_vars
      exact ⟨g1, g2, trivial, trivial, g5, gatherA_none st src toks [.opt (preAlt .Comma .kwargs)] [] pos.val f
        (Q := fun _ _ => True) g6⟩
    | some first =>
      simp only []
      obtain ⟨t0, hev, av, hn0, hmv⟩ := g6
      obtain ⟨g31, g32, g33⟩ := g3
      have hadv := arg_elem_adv st toks src pos.val first.«end».val _ hp.le hev
      obtain ⟨g41, g42, g43⟩ := g4
      step with first_item_content as ⟨q0, hq0, hq0i⟩
      obtain ⟨items0, e0⟩ := q0
      simp only [] at hq0 hq0i
      subst hq0
      step with args_gather_step st toks src seeds hr y f hf first.«end» he
        (SeedsFit.later hfT hadv) (SeedsFit.later hfA hadv) (SeedsFit.later hfE hadv) hT hA hE s1 first t0
        items0 hq0i (Nat.le_refl _) g32 ⟨g41, g42, g43⟩ g1 (by rw [g2.1]; exact hml) g5.1 g5.2
        as ⟨r2, s2, b1, b2, b3⟩
      step as ⟨cf1, hcf1⟩
      cases cf1 with
      | Break residual =>
        cases residual with
        | Ok y' => exact nomatch y'
        | Err e =>
          simp only [unbranch] at hcf1
          subst hcf1
          step*
          subst_vars
          refine ⟨b1, g2.trans b2, trivial, trivial, trivial, ?_⟩
          cases e with
          | InvalidSyntax o =>
            exact gatherRA_error st src toks pos.val first.«end».val _ [.opt (preAlt .Comma .kwargs)] [] hev b3
          | TooDeep o =>
            exact gatherRA_none st src toks pos.val first.«end».val f _ [.opt (preAlt .Comma .kwargs)] [] hev b3
          | TooLarge => exact b3
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        obtain ⟨c1, c2, c3, c4, c5, ids, acc', c6, c9, c7, c8⟩ := b3
        simp only []
        have hlen := iterAns_len _ _ _ _ _ _ c8
        have hcl := collectsA_length c7
        simp only [List.length_cons, List.length_nil] at hlen
        have hmall : MeansAll (viewOf s2) val1.items.val (av :: Spec.argumentNodes acc') := by
          rw [c6]
          exact meansAllA_cons (hmv.grow b2.2) c7
        have hnodes : Spec.argumentNodes (t0 :: acc') = av :: Spec.argumentNodes acc' := by
          simp [Spec.argumentNodes, hn0]
        step with trailing_alt st toks src seeds val1.«end» y f hf he
          (SeedsFit.later hfK (by scalar_tac)) hK s2 b1 (by rw [b2.1, g2.1]; exact hml) c4 c5
          as ⟨r3, s3, dd⟩
        obtain ⟨d1, d2, d3, d4, d5, d6⟩ := dd
        step as ⟨cf2, hcf2⟩
        cases cf2 with
        | Break residual =>
          cases residual with
          | Ok y' => exact nomatch y'
          | Err e =>
            simp only [unbranch] at hcf2
            subst hcf2
            step*
            subst_vars
            refine ⟨d1, g2.trans (b2.trans d2), trivial, trivial, trivial, ?_⟩
            cases e with
            | InvalidSyntax o =>
              exact gatherRA_ok st src toks pos.val first.«end».val _ _ _ _ _ hev c8
                (opt_error st _ _ .Comma .kwargs _ _ d6)
            | TooDeep o =>
              exact gather_then_noneA st src toks pos.val first.«end».val f _ _ _ _ [] hev c8
                (opt_none st _ _ .Comma .kwargs _ _ f d6)
            | TooLarge => exact d6
        | Continue val2 =>
          simp only [unbranch] at hcf2
          subst hcf2
          cases val2 with
          | none =>
            simp only []
            step*
            obtain rfl := ‹_ = core.result.Result.Ok (some _)›
            have hmall3 := hmall.grow d2.2
            have hlt := hmall.lt
            have hbig : val1.items.val.length + pos.val ≤ val1.«end».val + 1 := by
              rw [c6]
              simp only [List.length_cons]
              scalar_tac
            refine ⟨d1, g2.trans (b2.trans d2), ⟨by scalar_tac, c1.1, ⟨⟨?_, ?_⟩, ?_⟩⟩, c3, d5, ?_⟩
            · intro id hid
              exact Nat.lt_of_lt_of_le (hlt id hid) d2.2.1.length_le
            · intro id hid
              simp at hid
            · simpa using hbig
            · refine ⟨.seq ([] ++ [.list (t0 :: acc')] ++ [.opt none]),
                gatherRA_ok st src toks pos.val first.«end».val _ _ _ _ _ hev c8
                  (opt_fail st _ _ .Comma .kwargs ([] ++ [.list (t0 :: acc')]) _ d6), ?_⟩
              refine ⟨.args (av :: Spec.argumentNodes acc') [], ?_, ?_⟩
              · rw [← hnodes]
                exact (args_action st _ _ _).1 _
              · exact ⟨av :: Spec.argumentNodes acc', [], rfl, hmall3, MeansAll.nil _⟩
          | some hit2 =>
            rcases hit2 with ⟨⟨starred, keywords⟩, fend⟩
            simp only []
            obtain ⟨hq1, hq2, hq3⟩ := d3
            obtain ⟨⟨hb1, hb2⟩, hbl⟩ := hq3
            obtain ⟨t', hev2, v, rfl, xs, ks, rfl, hxs, hks⟩ := d6
            have hmall3 := hmall.grow d2.2
            have hlt := hmall.lt
            have hbig : val1.items.val.length + pos.val ≤ val1.«end».val := by
              rw [c6]
              simp only [List.length_cons]
              scalar_tac
            simp only [] at hbl hq1 hq2
            have hr2 := hr.2
            have hcap : val1.items.val.length + (alloc.vec.Vec.deref starred).length ≤ Usize.max := by
              simp only [vec_deref_length]
              scalar_tac
            step with seq_extend_content val1.items (alloc.vec.Vec.deref starred) hcap as ⟨v1, hv1⟩
            step*
            obtain rfl := ‹_ = core.result.Result.Ok (some _)›
            have hv1' : v1.val = val1.items.val ++ starred.val := by
              simpa [alloc.vec.Vec.deref] using hv1
            refine ⟨d1, g2.trans (b2.trans d2), ⟨by scalar_tac, hq2, ⟨⟨?_, ?_⟩, ?_⟩⟩, d4, d5, ?_⟩
            · intro id hid
              rw [hv1'] at hid
              rcases List.mem_append.mp hid with hid | hid
              · exact Nat.lt_of_lt_of_le (hlt id hid) d2.2.1.length_le
              · exact hb1 id hid
            · intro id hid
              exact hb2 id hid
            · simp only [hv1', List.length_append]
              scalar_tac
            · refine ⟨.seq ([] ++ [.list (t0 :: acc')] ++
                [.opt (some (.seq [.tok val1.«end».val, .val (.args xs ks)]))]),
                gatherRA_ok st src toks pos.val first.«end».val _ _ _ _ _ hev c8
                  (opt_hit st _ _ .Comma .kwargs ([] ++ [.list (t0 :: acc')]) val1.«end».val fend _ hev2), ?_⟩
              refine ⟨.args (av :: Spec.argumentNodes acc' ++ xs) ks, ?_, ?_⟩
              · rw [← hnodes]
                exact (args_action st _ _ _).2.1 _ _ _ _
              · refine ⟨av :: Spec.argumentNodes acc' ++ xs, ks, rfl, ?_, hks⟩
                rw [hv1']
                exact MeansAll.append hmall3 hxs

end seedbed_python.parser
