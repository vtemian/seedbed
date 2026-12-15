import Proofs.Parser.PatternOr
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem gather_err_agree (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (k : token.TokenKind) (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p f : Nat)
    {Q Q2 : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop} {e : error.ParseError}
    (h : Agree (fun n => Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] p N) f Q2 L (.Err e)) :
    Agree (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok k) (.ref N) :: rest) acc p) f Q L
      (.Err e) := by
  have e1 : (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok k) (.ref N) :: rest) acc p) =
      fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] p N).bind
        (gatherK st src toks k N n rest acc) := funext (fun n => sq_gather st src toks k N n rest acc p)
  rw [e1]
  cases e with
  | InvalidSyntax _ => exact eventually_bind h (eventually_const (fun n => rfl))
  | TooDeep _ => simp only [Agree] at h ⊢; simp [h]
  | TooLarge => exact h

theorem gather_none_agree (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (k : token.TokenKind) (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p f : Nat)
    {Q Q2 : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    (h : Agree (fun n => Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] p N) f Q2 L (.Ok none)) :
    Agree (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok k) (.ref N) :: rest) acc p) f Q L
      (.Ok none) := by
  have e1 : (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok k) (.ref N) :: rest) acc p) =
      fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] p N).bind
        (gatherK st src toks k N n rest acc) := funext (fun n => sq_gather st src toks k N n rest acc p)
  rw [e1]
  exact eventually_bind h (eventually_const (fun n => rfl))

theorem or_pattern_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2)
    (hfit : SeedsFit .or_pattern seeds pos.val) (he : EndsEof toks) (hr : Room toks)
    (hp : pos.val < toks.val.length)
    (hS : RuleSpec st toks src .closed_pattern pattern.parse_closed_pattern y) :
    AltSpec st toks src seeds pos orPatternBody y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n orPatAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .or_pattern pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  unfold orPatternBody
  step with hS seeds s pos he (SeedsFit.lower hfit (by decide)) hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have hAA := agree_of_agrees (agrees_fuel_le st _ _ .closed_pattern _ _ hf _ g6) (Q := fun _ _ => True)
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
      exact gather_err_agree st src toks .Vbar .closed_pattern _ _ _ _ hAA
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      subst_vars
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, gather_none_agree st src toks .Vbar .closed_pattern _ _ _ _ hAA⟩
    | some first =>
      simp only []
      obtain ⟨av, hsa, hmv⟩ := g6
      have hev := ev_run hsa
      have hadv : pos.val < first.«end».val := by
        have hpl : pos.val ≤ (specToks toks).length := by
          simp only [specToks, List.length_map]
          exact Nat.le_of_lt hp
        exact specAns_adv st _ _ .closed_pattern pos.val _ _ (by decide) hpl hsa
      obtain ⟨g31, g32, g33⟩ := g3
      step with first_item_content as ⟨q0, hq0, hq0i⟩
      obtain ⟨items0, e0⟩ := q0
      simp only [] at hq0 hq0i
      subst hq0
      step with gather_step st toks src seeds hr .VbarClosedPattern (tokThen .Vbar pattern.parse_closed_pattern)
        .Vbar .closed_pattern y f first.«end»
        (fun src s pos x => by unfold parser.separated_item tokThen; simp [parser.separator])
        (fun e he' => tok_then_alt st toks src seeds .Vbar .closed_pattern pattern.parse_closed_pattern e y f
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp) he hf
          (SeedsFit.later hfit (by scalar_tac)) hS) s1 first (.val (.node av)) items0 hq0i (Nat.le_refl _)
        g32 g4 g1 (by rw [g2.1]; exact hml) g5 g7 as ⟨r2, s2, b1, b2, b3⟩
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
          | InvalidSyntax o => exact gatherR_error st src _ .Vbar .closed_pattern _ _ _ _ _ hev b3
          | TooDeep o => exact gatherR_none st src _ .Vbar .closed_pattern _ _ f _ _ _ hev b3
          | TooLarge => exact b3
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        obtain ⟨c1, c2, c3, c4, c5, ids, acc', c6, c9, c7, c8⟩ := b3
        simp only []
        split
        · rename_i heq
          step*
          have hids : ids = [] := by
            by_contra hne'
            have := c9 hne'
            rw [heq] at this
            exact Nat.lt_irrefl _ this
          have hacc : acc' = [] := (Collects.nil_iff c7).mp hids
          subst hacc
          have hend : val1.«end».val = first.«end».val := by rw [heq]
          rw [hend] at c8
          have hlen : s1.arena.nodes.val.length ≤ s2.arena.nodes.val.length := by
            have := b2.2.1.length_le
            simpa [viewOf, treeView] using this
          refine ⟨b1, g2.trans b2, ⟨g31, g32, Nat.lt_of_lt_of_le g33 hlen⟩, g4, ⟨c4, c5⟩,
            .seq [.list [.val (.node av)]],
            gatherR_ok st src toks .Vbar .closed_pattern _ _ _ _ _ _ _ hev c8
              (eventually_const (fun n => by simp [SQ_nil])),
            av, or_pattern_single st _ _ _ _ av (by simp [Spec.nodesOf]), hmv.grow b2.2⟩
        · rename_i hne
          have hids : ids ≠ [] := by
            intro h
            subst h
            have hacc : acc' = [] := (Collects.nil_iff c7).mp rfl
            subst hacc
            have := giter_single_end _ _ _ _ _ c8
            exact hne (by
              apply UScalar.eq_of_val_eq
              scalar_tac)
          have hmulti : ∃ v rest, Spec.seconds acc' = v :: rest := by
            cases c7 with
            | nil => exact absurd rfl hids
            | cons hm' ht' => exact ⟨_, _, rfl⟩
          obtain ⟨vv, rest, hsec⟩ := hmulti
          have hnodes : Spec.nodesOf (.val (.node av) :: acc'.map gUnwrap) = av :: vv :: rest := by
            simp only [Spec.nodesOf, collects_nodesOf c7, hsec]
          have e : val1.items.val.length = 1 + ids.length := by rw [c6]; simp [Nat.add_comm]
          have hlt2 := c9 hids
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
            have hlt3 : pos.val < val1.«end».val := by scalar_tac
            step with finish_range toks s3 (.Pattern (.MatchOr nl)) pos val1.«end» d1 hr hlt3 c1.1 as
              ⟨r4, s4, f1, f2, f3, f4⟩
            rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
            · exact ⟨f1, g2.trans (b2.trans (d2.trans f2)), trivial, trivial, trivial, hlen⟩
            · obtain ⟨hs0, hs1, hs2⟩ := c3
              have hsub : (viewOf s2).Sub (viewOf s4) := d2.2.trans f2.2
              have hL : (alloc.vec.Vec.deref val1.items).val = first.value :: ids := by
                simp [alloc.vec.Vec.deref, c6]
              obtain ⟨K, hK⟩ := Collects.mapM_cons (hmv.grow (b2.2.trans d2.2)) (c7.grow d2.2)
              refine ⟨f1, g2.trans (b2.trans (d2.trans f2)), ⟨by scalar_tac, c1.1, by
                rw [viewOf_nodes hn]; simp [hid]⟩, ⟨hs0, hs1, hs2⟩,
                ⟨by rw [f3, dm]; exact MemoCorrect.grow c4 hsub, by rw [f3, dm]; exact c5⟩,
                .seq [.list (.val (.node av) :: acc'.map gUnwrap)],
                gatherR_ok st src toks .Vbar .closed_pattern _ _ _ _ _ _ _ hev c8
                  (eventually_const (fun n => by simp [SQ_nil])),
                .matchOr (av :: vv :: rest) (Spec.extra (specToks toks) pos.val val1.«end».val),
                or_pattern_multi st _ _ _ _ av vv rest hnodes, ?_⟩
              rw [extra_range toks pos.val val1.«end».val hpl hel hs0 hs2, hn]
              have hK' := hK
              rw [hsec] at hK'
              refine match_or_means (viewOf s3) id nl (first.value :: ids) _ _ K hid ?_ hK'
              have hlists : (viewOf s3).lists = (viewOf s2).lists ++ ↑val1.items.deref := by rw [hv3]
              rw [hlists, hs3, hl3, hL]
              exact slice_append _ _

theorem or_pattern_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hS : RuleSpec st toks src .closed_pattern pattern.parse_closed_pattern x) :
    RawSpec st toks src .or_pattern orPatternBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .or_pattern _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (or_pattern_alt st toks src seeds pos x _ (by scalar_tac) hfit he hr hp hS))
  rw [chain_run st _ _ .or_pattern pos.val [] orPatAlt (or_pattern_not_leftRec st) (or_pattern_body st) n]
  rfl

theorem parse_or_pattern_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .closed_pattern pattern.parse_closed_pattern c) :
    RuleSpec st toks src .or_pattern pattern.parse_or_pattern b := by
  rw [parse_or_pattern_eq]
  exact desc_rule_step st toks src .or_pattern orPatternBody b
    (fun c hc => or_pattern_raw_step st toks src hr c (hS c hc))

end seedbed_python.parser
