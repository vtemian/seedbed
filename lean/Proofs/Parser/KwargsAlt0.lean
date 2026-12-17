import Proofs.Parser.KwargsAlts
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem sq_after_comma_ev (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (e : Nat) (x : Spec.Res Spec.Value)
    (hk : Spec.kindAt (specToks toks) e = some .Comma)
    (h : Eventually (fun n => SQ (specSrc src) (specToks toks) n rest (acc ++ [.tok e]) (e + 1)) x) :
    Eventually (fun n => SQ (specSrc src) (specToks toks) n (.tok .Comma :: rest) acc e) x := by
  obtain ⟨n0, hn⟩ := h
  exact ⟨n0, fun n hn' => by beta_reduce; rw [SQ_tok]; simp only [hk, ↓reduceIte]; exact hn n hn'⟩

theorem sq_after_comma_none (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (e f : Nat)
    (hk : Spec.kindAt (specToks toks) e = some .Comma)
    (h : SQ (specSrc src) (specToks toks) f rest (acc ++ [.tok e]) (e + 1) = none) :
    SQ (specSrc src) (specToks toks) f (.tok .Comma :: rest) acc e = none := by
  rw [SQ_tok]
  simp only [hk, ↓reduceIte]
  exact h

theorem sq_no_comma_ev (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (e : Nat)
    (hk : Spec.kindAt (specToks toks) e ≠ some .Comma) :
    Eventually (fun n => SQ (specSrc src) (specToks toks) n (.tok .Comma :: rest) acc e) .fail := by
  refine eventually_const (fun n => ?_)
  rw [SQ_tok]
  simp only [hk, ↓reduceIte]

theorem keyword_item_starred (src : Slice U8) (s : Parser) (pos x : Usize) :
    argument.keyword_item src s pos x .OrStarred = argument.parse_kwarg_or_starred src s pos x := by
  unfold argument.keyword_item
  rfl

theorem keyword_item_double (src : Slice U8) (s : Parser) (pos x : Usize) :
    argument.keyword_item src s pos x .OrDoubleStarred = argument.parse_kwarg_or_double_starred src s pos x := by
  unfold argument.keyword_item
  rfl

abbrev kwargsChoice (src : Slice U8) (toks : alloc.vec.Vec token.Token) (p n : Nat) :=
  (cx (specSrc src) (specToks toks) p n kwargsAlt0).bind (chooseNext 0
    ((cx (specSrc src) (specToks toks) p n kwargsAlt1).bind (chooseNext 1
      ((cx (specSrc src) (specToks toks) p n kwargsAlt2).bind (chooseNext 2 (some .fail))))))

theorem kwargs_first_only {toks : alloc.vec.Vec token.Token} {src : Slice U8}
    {seeds : Seeds} {f : Nat} {pos : Usize} {s s1 s2 : Parser} {first : Hit argument.KeywordGather}
    (h : KGPost toks src seeds .kwarg_or_starred f pos s1 (.Ok (some first)))
    (hg : Good toks s2) (hg1 : Grow s s1) (hg2 : Grow s1 s2)
    (hm : MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s2) s2.memo.val)
    (hms : MemoSolid toks s2.memo.val)
    (hfail : Eventually (fun n => cx (specSrc src) (specToks toks) pos.val n kwargsAlt0) .fail) :
    AltPostG toks src seeds pos (kwargsChoice src toks pos.val) f
      (ActQG (specSrc src) (specToks toks) .kwargs pos.val) s
      (.Ok (some ⟨(first.value.starred, first.value.keywords), first.«end»⟩)) s2 := by
  obtain ⟨p1, p2, _, p4, _, _, pl, L, hA, _, hK, hbd⟩ := h
  have hl := hg2.2.1.length_le
  refine ⟨hg, hg1.trans hg2, ⟨Nat.le_of_lt p1, p2, ⟨?_, ?_⟩, pl⟩, p4, ⟨hm, hms⟩, ?_⟩
  · intro id hid
    exact Nat.lt_of_lt_of_le (hbd id (List.mem_append_left _ hid)) hl
  · intro id hid
    exact Nat.lt_of_lt_of_le (hbd id (List.mem_append_right _ hid)) hl
  · refine agreeG_next (cx_mono _ _ _ kwargsAlt0) hfail (agreeG_first ?_ (by simp))
    refine ⟨.seq [.list L], hA [] [] _ (eventually_const (fun n => rfl)), _,
      (kwargs_action (specToks toks) pos.val first.«end».val).2.1 L, ?_⟩
    have hks := hK.grow hg2.2
    exact ⟨_, _, rfl, hks.1, hks.2⟩

theorem kwargs_alts (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (pos : Usize)
    (he : EndsEof toks) (hfit : SeedsFit .kwargs seeds pos.val) (hp : pos.val < toks.val.length)
    (hS1 : RuleSpec toks src .kwarg_or_starred argument.parse_kwarg_or_starred y)
    (hS2 : RuleSpec toks src .kwarg_or_double_starred argument.parse_kwarg_or_double_starred y) :
    AltSpecG toks src seeds pos argument.starred_then_double_starred y
      (kwargsChoice src toks pos.val) f (ActQG (specSrc src) (specToks toks) .kwargs pos.val) := by
  intro s hgd hml hm hms
  unfold argument.starred_then_double_starred
  step with kw_gather_step toks src seeds hr .OrStarred argument.parse_kwarg_or_starred .kwarg_or_starred y f
    hf pos he (SeedsFit.lower hfit (by decide)) hp rfl keyword_item_starred hS1
    (fun m p q v h => kwarg_or_starred_shape _ _ m p q v h) s hgd hml hm hms as ⟨r1, s1, g1, g2, g3⟩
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
      refine agreeG_first ?_ (by simp [resErr])
      cases e with
      | InvalidSyntax o => exact g3 [.tok .Comma, kwG2] []
      | TooDeep o => exact g3 [.tok .Comma, kwG2] []
      | TooLarge => exact g3
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      obtain ⟨m1, m2, m3⟩ := g3
      step with kw_only_alt toks src seeds hr .OrDoubleStarred argument.parse_kwarg_or_double_starred
        .kwarg_or_double_starred y f hf pos he (SeedsFit.lower hfit (by decide)) hp rfl
        keyword_item_double hS2
        (fun m p q v h => by
          obtain ⟨h1, h2⟩ := kwarg_or_double_starred_shape _ _ m p q v h
          exact Or.inr ⟨h1, h2⟩) 2
        (fun q a => (kwargs_action (specToks toks) pos.val q).2.2 a)
        s1 g1 (by rw [g2.1]; exact hml) m1 m2 as ⟨r2, s2, h1⟩
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
      exact ⟨a1, g2.trans a2, a3, a4, a5,
        agreeG_next (cx_mono _ _ _ kwargsAlt0) (m3 [.tok .Comma, kwG2] [])
          (agreeG_next (cx_mono _ _ _ kwargsAlt1) (m3 [] []) (agreeG_last a6))⟩
    | some first =>
      simp only []
      have hfirst := g3
      obtain ⟨p1, p2, p3, p4, p5, p6, pl, L, hA, hB, hK, hbd⟩ := g3
      unfold argument.double_starred_after
      step with at_kind_spec s1 first.«end» .Comma (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
        as ⟨bb, hbb⟩
      split
      · rename_i hb
        obtain ⟨hlt, hkk⟩ := hbb.mp hb
        have hk' := kindAt_of_at toks s1 first.«end».val .Comma g1.1 hlt hkk
        step as ⟨i1, hi1⟩
        have hi1l : i1.val < toks.val.length := by
          rw [hi1]
          exact next_lt_at he g1.1 hlt hkk (by simp)
        have hi1v : i1.val = first.«end».val + 1 := hi1
        step with kw_gather_step toks src seeds hr .OrDoubleStarred argument.parse_kwarg_or_double_starred
          .kwarg_or_double_starred y f hf i1 he (SeedsFit.later hfit (by scalar_tac)) hi1l rfl
          keyword_item_double hS2
          (fun m p q v h => by
            obtain ⟨h1, h2⟩ := kwarg_or_double_starred_shape _ _ m p q v h
            exact Or.inr ⟨h1, h2⟩)
          s1 g1 (by rw [g2.1]; exact hml) p5 p6 as ⟨r2, s2, b1, b2, b3⟩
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
            refine agreeG_first ?_ (by simp [resErr])
            cases e with
            | InvalidSyntax o =>
              refine hA [.tok .Comma, kwG2] [] .error (sq_after_comma_ev src toks _ _ _ _ hk' ?_)
              have e := b3 [] ([] ++ [.list L] ++ [.tok first.«end».val])
              rw [hi1v] at e
              exact e
            | TooDeep o =>
              refine hB [.tok .Comma, kwG2] [] (sq_after_comma_none src toks _ _ _ f hk' ?_)
              have e := b3 [] ([] ++ [.list L] ++ [.tok first.«end».val])
              rw [hi1v] at e
              exact e
            | TooLarge => exact b3
        | Continue val1 =>
          simp only [unbranch] at hcf1
          subst hcf1
          cases val1 with
          | none =>
            simp only []
            step*
            obtain rfl := ‹_ = core.result.Result.Ok (some _)›
            obtain ⟨m1, m2, m3⟩ := b3
            refine kwargs_first_only hfirst b1 g2 b2 m1 m2 ?_
            refine hA [.tok .Comma, kwG2] [] .fail (sq_after_comma_ev src toks _ _ _ _ hk' ?_)
            have e := m3 [] ([] ++ [.list L] ++ [.tok first.«end».val])
            rw [hi1v] at e
            exact e
          | some second =>
            simp only []
            obtain ⟨q1, q2, q3, q4, q5, q6, ql, L2, hA2, hB2, hK2, hbd2⟩ := b3
            have hr2 := hr.2
            have hcap1 : first.value.starred.val.length +
                (alloc.vec.Vec.deref second.value.starred).length ≤ Usize.max := by
              simp only [vec_deref_length]
              scalar_tac
            have hcap2 : first.value.keywords.val.length +
                (alloc.vec.Vec.deref second.value.keywords).length ≤ Usize.max := by
              simp only [vec_deref_length]
              scalar_tac
            step with seq_extend_content first.value.starred (alloc.vec.Vec.deref second.value.starred) hcap1
              as ⟨v1, hv1⟩
            step with seq_extend_content first.value.keywords (alloc.vec.Vec.deref second.value.keywords) hcap2
              as ⟨v2, hv2⟩
            step*
            obtain rfl := ‹_ = core.result.Result.Ok (some _)›
            have hv1' : v1.val = first.value.starred.val ++ second.value.starred.val := by
              simpa [alloc.vec.Vec.deref] using hv1
            have hv2' : v2.val = first.value.keywords.val ++ second.value.keywords.val := by
              simpa [alloc.vec.Vec.deref] using hv2
            have hl : (viewOf s1).nodes.length ≤ (viewOf s2).nodes.length := b2.2.1.length_le
            refine ⟨b1, g2.trans b2, ⟨by scalar_tac, q2, ⟨?_, ?_⟩, ?_⟩, q4, ⟨q5, q6⟩, ?_⟩
            · intro id hid
              rw [hv1'] at hid
              rcases List.mem_append.mp hid with hid | hid
              · exact Nat.lt_of_lt_of_le (hbd id (List.mem_append_left _ hid)) hl
              · exact hbd2 id (List.mem_append_left _ hid)
            · intro id hid
              rw [hv2'] at hid
              rcases List.mem_append.mp hid with hid | hid
              · exact Nat.lt_of_lt_of_le (hbd id (List.mem_append_right _ hid)) hl
              · exact hbd2 id (List.mem_append_right _ hid)
            · simp only [hv1', hv2', List.length_append]
              scalar_tac
            · have e2 := hA2 [] ([] ++ [.list L] ++ [.tok first.«end».val])
                (.ok (.seq ([] ++ [.list L] ++ [.tok first.«end».val] ++ [.list L2])) second.«end».val)
                (eventually_const (fun n => rfl))
              rw [hi1v] at e2
              refine agreeG_first ?_ (by simp)
              refine ⟨.seq [.list L, .tok first.«end».val, .list L2],
                hA [.tok .Comma, kwG2] [] _ (sq_after_comma_ev src toks _ _ _ _ hk' e2), ?_⟩
              refine ⟨_, (kwargs_action (specToks toks) pos.val second.«end».val).1 L _ L2, ?_⟩
              have hks := KSplit.append (hK.grow b2.2) hK2
              exact ⟨_, _, rfl, by rw [hv1']; exact hks.1, by rw [hv2']; exact hks.2⟩
      · rename_i hb
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (some _)›
        refine kwargs_first_only hfirst g1 g2 (Grow.refl _) p5 p6 ?_
        refine hA [.tok .Comma, kwG2] [] .fail ?_
        have hk2 : Spec.kindAt (specToks toks) first.«end».val ≠ some .Comma :=
          kindAt_of_not_at toks s1 first.«end».val .Comma g1.1 (fun h => hb (hbb.mpr h))
        exact sq_no_comma_ev src toks _ _ _ hk2

end seedbed_python.parser
