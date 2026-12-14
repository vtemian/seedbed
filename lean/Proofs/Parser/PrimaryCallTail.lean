import Proofs.Parser.PrimaryCall
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem call_tail_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (he : EndsEof toks) (hr : Room toks)
    (hAr : ArgsSpec st toks src .arguments expression.parse_arguments x) :
    TailSpec st toks src seeds pos x [.tok .Lpar, .opt (.ref .arguments), .tok .Rpar] callTail f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .primary pos.val nodes (.alt 2 t) hit) := by
  intro hfq s left lv hg hml hm hms hmv hpq hqle hqlt hn0 hsol
  have ht := hg.1
  unfold callTail
  step with at_kind_spec s left.«end» .Lpar
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s left.«end».val .Lpar ht hlt hk
    step as ⟨i, hi⟩
    have hip : i.val < toks.val.length := by
      have := next_lt_at he ht hlt hk (by simp)
      scalar_tac
    step with hAr seeds s i he (hfq .arguments i.val (by scalar_tac)) hg hip hml hm hms as ⟨r1, s2, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
    rw [hi] at g6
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
        refine lift_tok st _ _ .Lpar _ _ _ _ hk' ?_
        simp only [sq_opt_ref]
        cases e with
        | InvalidSyntax o =>
          exact eventually_bind (ev_run g6) (eventually_const (fun n => rfl))
        | TooDeep o =>
          have h0 := run_none_of_parseRule (parseRule_none_le st _ _ hf g6)
          show (Spec.run _ _ _ f [] _ _).bind _ = none
          rw [h0]
          rfl
        | TooLarge => exact g6
    | Continue val1 =>
      simp only [unbranch] at hcf
      subst hcf
      cases val1 with
      | none =>
        dsimp only
        have hev := ev_run g6
        have key := (call_rest_spec st toks src seeds pos f hr s s2 (fun n => SQ st (specSrc src) (specToks toks) n [.tok .Lpar, .opt (.ref .arguments), .tok .Rpar] [.val (.node lv)] left.«end».val) left lv none i
          (alloc.vec.Vec.new tree.NodeId) (alloc.vec.Vec.new tree.NodeId) [] [] [] [] g1 g2 g5 g7 (hmv.grow g2.2)
          (by simp [alloc.vec.Vec.deref, alloc.vec.Vec.new]) (by simp [alloc.vec.Vec.deref, alloc.vec.Vec.new])
          (MeansAll.nil _) (MeansAll.nil _) (by scalar_tac)
          (fun q => action_call_none st _ _ _ _ _ _) (by
          intro X hX
          refine lift_tok_ev st _ _ .Lpar _ _ _ hk' ?_
          exact opt_ref_none_ev st _ _ _ _ _ _ hev (by rw [← hi]; exact hX)))
        step with key as ⟨r', s', hh⟩
        exact hh
      | some hit =>
        rcases hit with ⟨⟨v, v1⟩, e⟩
        dsimp only
        obtain ⟨xs, ks, hsa, hma, hmk⟩ := g6
        have hev := ev_run hsa
        obtain ⟨g31, g32, g33, g34⟩ := g3
        have key := (call_rest_spec st toks src seeds pos f hr s s2 (fun n => SQ st (specSrc src) (specToks toks) n [.tok .Lpar, .opt (.ref .arguments), .tok .Rpar] [.val (.node lv)] left.«end».val) left lv
          (some (.val (.args xs ks))) e v v1 v.val v1.val xs ks g1 g2 g5 g7 (hmv.grow g2.2)
          (by simp [alloc.vec.Vec.deref]) (by simp [alloc.vec.Vec.deref]) hma hmk (by scalar_tac)
          (fun q => action_call_args st _ _ _ _ _ _ _ _) (by
          intro X hX
          refine lift_tok_ev st _ _ .Lpar _ _ _ hk' ?_
          exact opt_ref_some_ev st _ _ _ _ _ _ _ _ hev hX))
        step with key as ⟨r', s', hh⟩
        exact hh
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    have hn1 : Spec.kindAt (specToks toks) left.«end».val ≠ some .Lpar :=
      kindAt_of_not_at toks s _ _ ht (fun h => hb (hbb.mpr h))
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp only [SQ_tok, hn1, ↓reduceIte])⟩

end seedbed_python.parser
