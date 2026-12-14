import Proofs.Parser.TPrimaryCall
import Proofs.Parser.PrimaryCall
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem call_tailP_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (he : EndsEof toks) (hr : Room toks)
    (hAr : ArgsSpec st toks src .arguments expression.parse_arguments x)
    (hL : LookaheadSpec st toks src x) :
    TailSpec st toks src seeds pos x
      [.tok .Lpar, .opt (.ref .arguments), .tok .Rpar, .ahead (.ref .t_lookahead)] callTailP f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .t_primary pos.val nodes (.alt 3 t) hit) := by
  intro hfq s left lv hg hml hm hms hmv hpq hqle hqlt hn0 hsol
  have ht := hg.1
  unfold callTailP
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
        rw [← hi]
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
        have key := callRestP_spec st toks src seeds pos x f hf he hr hL hfq s s2 left lv none i
          (alloc.vec.Vec.new tree.NodeId) (alloc.vec.Vec.new tree.NodeId) [] [] [] [] g1 g2
          (by rw [g2.1]; exact hml) g5 g7 (hmv.grow g2.2)
          (by simp [alloc.vec.Vec.deref, alloc.vec.Vec.new]) (by simp [alloc.vec.Vec.deref, alloc.vec.Vec.new])
          (MeansAll.nil _) (MeansAll.nil _) (by scalar_tac)
          (fun q => tp_call_none_action st _ _ _ _ _ _ _)
        step with key as ⟨r', s', hh⟩
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hh
        refine ⟨a1, a2, a3, a4, a5, ?_⟩
        refine lift_tok st _ _ .Lpar _ _ _ _ hk' ?_
        rw [← hi]
        simp only [sq_opt_ref]
        exact agree_bind (mono_run st _ _ i.val .arguments) hev a6
      | some hit =>
        rcases hit with ⟨⟨v, v1⟩, e⟩
        dsimp only
        obtain ⟨xs, ks, hsa, hma, hmk⟩ := g6
        have hev := ev_run hsa
        obtain ⟨g31, g32, g33, g34⟩ := g3
        have key := callRestP_spec st toks src seeds pos x f hf he hr hL hfq s s2 left lv
          (some (.val (.args xs ks))) e v v1 v.val v1.val xs ks g1 g2
          (by rw [g2.1]; exact hml) g5 g7 (hmv.grow g2.2)
          (by simp [alloc.vec.Vec.deref]) (by simp [alloc.vec.Vec.deref]) hma hmk (by scalar_tac)
          (fun q => tp_call_some_action st _ _ _ _ _ _ _ _ _)
        step with key as ⟨r', s', hh⟩
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hh
        refine ⟨a1, a2, a3, a4, a5, ?_⟩
        refine lift_tok st _ _ .Lpar _ _ _ _ hk' ?_
        rw [← hi]
        simp only [sq_opt_ref]
        exact agree_bind (mono_run st _ _ i.val .arguments) hev a6
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    have hn1 : Spec.kindAt (specToks toks) left.«end».val ≠ some .Lpar :=
      kindAt_of_not_at toks s _ _ ht (fun h => hb (hbb.mpr h))
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp only [SQ_tok, hn1, ↓reduceIte])⟩

end seedbed_python.parser
