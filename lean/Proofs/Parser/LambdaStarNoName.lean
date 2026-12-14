import Proofs.Parser.LambdaStarName
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def starWithoutName : PairFnT StarEtc := fun source state pos budget => do
  let b ← parser.«at» state pos token.TokenKind.Star
  if b
  then
    let i ← pos + 1#usize
    let b1 ← parser.«at» state i token.TokenKind.Comma
    if b1
    then
      let i1 ← pos + 2#usize
      let (r, state1) ←
        lambda.repeat_param_maybe_default source state budget
          { items := (alloc.vec.Vec.new NameDefaultPair), «end» := i1 }
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        if val.«end» = i1
        then
          let r1 ← no_match StarEtc
          ok (r1, state1)
        else
          let (r1, state2) ← lambda.optional_kwds source state1 val.«end» budget
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let (o, i2) := val1
            let se ← action.star_etc none val.items o
            let r2 ← matched se i2
            ok (r2, state2)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                (Option (Hit StarEtc)) (core.convert.FromSame error.ParseError) residual
            ok (r2, state2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option (Hit StarEtc)) (core.convert.FromSame error.ParseError) residual
        ok (r1, state1)
    else
      let r ← no_match StarEtc
      ok (r, state)
  else
    let r ← no_match StarEtc
    ok (r, state)

theorem star_without_name_eq (src : Slice U8) (s : Parser) (pos b : Usize) :
    lambda.star_without_name src s pos b = starWithoutName src s pos b := by
  unfold lambda.star_without_name starWithoutName
  rfl

def starCommaAlt : Spec.Peg Spec.Rule :=
  .seq [.tok .Star, .tok .Comma, .plus (.ref .lambda_param_maybe_default), .opt (.ref .lambda_kwds)]

theorem star_comma_eq (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (pos : Nat)
    (h1 : Spec.kindAt (specToks toks) pos = some .Star)
    (h2 : Spec.kindAt (specToks toks) (pos + 1) = some .Comma) :
    (fun n => cx st (specSrc src) (specToks toks) pos n starCommaAlt) = fun n =>
      SQ st (specSrc src) (specToks toks) n
        [.plus (.ref .lambda_param_maybe_default), .opt (.ref .lambda_kwds)]
        ([.tok pos] ++ [.tok (pos + 1)]) (pos + 1 + 1) := by
  funext n
  show SQ st _ _ n _ [] pos = _
  rw [SQ_tok]
  simp only [h1, ↓reduceIte]
  rw [SQ_tok]
  simp only [h2, ↓reduceIte]
  rfl

theorem star_no_comma (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (pos : Nat)
    (h1 : Spec.kindAt (specToks toks) pos = some .Star)
    (h2 : Spec.kindAt (specToks toks) (pos + 1) ≠ some .Comma) :
    Eventually (fun n => cx st (specSrc src) (specToks toks) pos n starCommaAlt) .fail := by
  refine eventually_const (fun n => ?_)
  show SQ st _ _ n _ [] pos = _
  rw [SQ_tok]
  simp only [h1, ↓reduceIte]
  rw [SQ_tok]
  simp [h2]

theorem star_no_star (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (pos : Nat)
    (h1 : Spec.kindAt (specToks toks) pos ≠ some .Star) :
    Eventually (fun n => cx st (specSrc src) (specToks toks) pos n starCommaAlt) .fail := by
  refine eventually_const (fun n => ?_)
  show SQ st _ _ n _ [] pos = _
  rw [SQ_tok]
  simp [h1]

theorem star_comma_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2)
    (he : EndsEof toks)
    (hfit : SeedsFit .lambda_star_etc seeds pos.val)
    (hact : ∀ q e1 e2 b k, (Spec.grammar st).action (specSrc src) (specToks toks) .lambda_star_etc pos.val q
      (.alt 1 (.seq [.tok e1, .tok e2, .list b, k])) =
        .starEtc none (Spec.pairsOf b) (Spec.optNode k))
    (hM : SpecG st toks src .lambda_param_maybe_default lambda.parse_lambda_param_maybe_default y)
    (hK : RuleSpec st toks src .lambda_kwds lambda.parse_lambda_kwds y) :
    AltSpecG st toks src seeds pos starWithoutName y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n starCommaAlt) f
      (fun nodes t hit => ActQG st (specSrc src) (specToks toks) .lambda_star_etc pos.val nodes
        (.alt 1 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold starWithoutName
  step with at_kind_spec s pos .Star (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .Star ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i, hi⟩
    have hi' : i.val = pos.val + 1 := hi
    step with at_kind_spec s i .Comma (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      as ⟨bb1, hbb1⟩
    split
    · rename_i hb1
      obtain ⟨hlt1, hkk1⟩ := hbb1.mp hb1
      have hk2 := kindAt_of_at toks s i.val .Comma ht hlt1 hkk1
      rw [hi'] at hk2
      have hnext2 : pos.val + 1 + 1 < toks.val.length := by
        have := next_lt_at he ht hlt1 hkk1 (by simp)
        rw [hi'] at this
        exact this
      step as ⟨i1, hi1⟩
      have hi1' : i1.val = pos.val + 1 + 1 := by scalar_tac
      rw [star_comma_eq st src toks pos.val hk' hk2]
      unfold lambda.repeat_param_maybe_default
      step with repeat_md_loop_step st toks src seeds hr he y f i1 hf
        (fun e he' => fit_ge hfit (by simp [rank]) (by scalar_tac)) hM
        (toks.val.length - i1.val + 1) s ⟨alloc.vec.Vec.new NameDefaultPair, i1⟩ []
        (by simp only []; scalar_tac) (Nat.le_refl _) (by rw [hi1']; exact hnext2)
        (by unfold NdSeqL; simp [alloc.vec.Vec.new]; scalar_tac) hg hml hm hms
        as ⟨r1, s1, d1, d2, d3⟩
      step as ⟨cf, hcf⟩
      cases cf with
      | Break residual =>
        cases residual with
        | Ok y' => exact nomatch y'
        | Err err =>
          simp only [unbranch] at hcf
          subst hcf
          step*
          obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
          refine ⟨d1, d2, trivial, trivial, trivial, ?_⟩
          cases err with
          | InvalidSyntax o =>
            have d3' : IterAns (StepN st src toks .lambda_param_maybe_default) toks.val.length [] i1.val
                .error := d3
            rw [hi1'] at d3'
            exact ev_plus_err st src toks _ _ _ _ d3'
          | TooDeep o =>
            have d3' : IterNone (StepN st src toks .lambda_param_maybe_default) f [] i1.val := d3
            rw [hi1'] at d3'
            exact none_plus_here st src toks _ _ _ _ _ d3'
          | TooLarge => exact d3
      | Continue q1 =>
        simp only [unbranch] at hcf
        subst hcf
        obtain ⟨e1, e2, e3, e4, e5, idsB, accB, e6, e7, e8, e9, e10⟩ := d3
        simp only [] at e1 e2 e3 e6 e8 e9 e10
        have hnewB : (alloc.vec.Vec.new NameDefaultPair).val = [] := rfl
        rw [hnewB, List.nil_append] at e6
        simp only [List.nil_append] at e10
        rw [hi1'] at e10 e2 e3
        by_cases hend : q1.«end» = i1
        · simp only [hend, ↓reduceIte]
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit StarEtc))›
          have hacc : accB = [] := by
            by_contra hne
            have := e9 hne
            rw [hend] at this
            exact absurd this (by scalar_tac)
          subst hacc
          exact ⟨d1, d2, trivial, trivial, ⟨e4, e5⟩, ev_plus_empty st src toks _ _ _ _ _ (by simpa [hend, hi1'] using e10)⟩
        · simp only [hend, ↓reduceIte]
          obtain ⟨b', rest, hacc⟩ : ∃ b' rest, accB = b' :: rest := by
            cases accB with
            | nil => exact absurd (by have := e8 rfl; scalar_tac) hend
            | cons a rest => exact ⟨a, rest, rfl⟩
          subst hacc
          have hsolQ : SolidEnd toks q1.«end».val := by
            rcases e3 with h | h
            · exact absurd (by scalar_tac) hend
            · exact h
          have hq1lt : q1.«end».val < toks.val.length := solidEnd_lt he hsolQ
          step with optional_kwds_spec st toks src seeds y f hf he q1.«end» hq1lt
            (fit_ge hfit (by simp [rank]) (by scalar_tac)) hK s1 d1 (by rw [d2.1]; exact hml) e4 e5
            as ⟨r3, s3, k1, k2, k3⟩
          step as ⟨cf2, hcf2⟩
          cases cf2 with
          | Break residual =>
            cases residual with
            | Ok y' => exact nomatch y'
            | Err err =>
              simp only [unbranch] at hcf2
              subst hcf2
              step*
              obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
              refine ⟨k1, d2.trans k2, trivial, trivial, trivial, ?_⟩
              cases err with
              | InvalidSyntax o => exact ev_plus_ok st src toks _ _ _ _ _ _ _ _ e10 (k3 _)
              | TooDeep o => exact none_plus_after st src toks _ _ _ _ _ _ _ _ e10 (k3 _)
              | TooLarge => exact k3
          | Continue val2 =>
            simp only [unbranch] at hcf2
            subst hcf2
            obtain ⟨ko, ee⟩ := val2
            obtain ⟨m1, m2, m3, m4, m5, m6, T, hrel, hev⟩ := k3
            have hse : ∀ o, action.star_etc none q1.items o = ok ⟨none, q1.items, o⟩ := fun _ => rfl
            simp only [hse, bind_ok]
            step as ⟨r4, hr4⟩
            subst hr4
            have hlenv : (viewOf s3).nodes.length = s3.arena.nodes.val.length := by simp [viewOf, treeView]
            have hmB : MeansPairs (viewOf s3) idsB (Spec.pairsOf (b' :: rest)) := e7.means.grow k2.2
            have hsolE : SolidEnd toks ee.val := by
              rcases m3 with h | h
              · rw [h]; exact hsolQ
              · exact h
            refine ⟨k1, d2.trans k2, ⟨?_, m2, ?_⟩, hsolE, ⟨m4, m5⟩,
              .seq ([.tok pos.val] ++ [.tok (pos.val + 1)] ++ [.list (b' :: rest)] ++ [T]), ?_,
              .starEtc none (Spec.pairsOf (b' :: rest)) (Spec.optNode T), hact _ _ _ _ _,
              none, Spec.pairsOf (b' :: rest), Spec.optNode T, rfl, trivial, ?_, hrel.optNode⟩
            · have := e2; scalar_tac
            · refine ⟨⟨⟨fun k hk => by simp at hk, fun pr hpr => ?_⟩, fun k hk => by simpa [hlenv] using m6 k hk⟩, ?_⟩
              · have hpr' : pr ∈ idsB := by simpa [e6] using hpr
                simpa [hlenv] using hmB.bound pr hpr'
              · have := e1.1
                unfold starSz
                simp only []
                scalar_tac
            · exact ev_plus_ok st src toks _ _ _ _ _ _ _ _ e10 (hev _)
            · show MeansPairs _ q1.items.val _
              rw [e6]; exact hmB
    · rename_i hb1
      have hk2 := kindAt_of_not_at toks s i.val .Comma ht (fun h => hb1 (hbb1.mpr h))
      rw [hi'] at hk2
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit StarEtc))›
      exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, star_no_comma st src toks pos.val hk' hk2⟩
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val .Star ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit StarEtc))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, star_no_star st src toks pos.val hk'⟩

end seedbed_python.parser
